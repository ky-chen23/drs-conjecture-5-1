import DrsConjecture.SmallEndpointMesh

namespace DrsConjecture

theorem endpointCap_cast (p : SmallNumerics.EndpointParameters) (u : ℚ) :
    (SmallNumerics.endpointCap p u : ℝ) =
      endpointCapReal (p.c:ℝ) (p.limit:ℝ) (p.tau:ℝ) (u:ℝ) := by
  unfold SmallNumerics.endpointCap endpointCapReal endpointCapArea endpointCapPrimitive
  push_cast
  congr 1; ring

theorem endpointDensity_cast (p : SmallNumerics.EndpointParameters) (a b : ℚ) :
    (SmallNumerics.endpointDensity p a b : ℝ) =
      endpointDensityReal (p.c:ℝ) (p.limit:ℝ) (p.tau:ℝ) (a:ℝ) (b:ℝ) := by
  unfold SmallNumerics.endpointDensity endpointDensityReal
  dsimp only
  by_cases ha : a = 0
  · simp [ha]
  · have haR : (a:ℝ) ≠ 0 := by exact_mod_cast ha
    rw [if_neg ha, if_neg haR]
    push_cast
    rw [endpointCap_cast]
    push_cast
    rfl

namespace SmallNumerics

/-- The arithmetic checker processes exactly this finite prefix of the mesh. -/
def endpointActiveCells (p : EndpointInput) : List EndpointMeshCell → List EndpointMeshCell
  | [] => []
  | cell :: rest => if p.timeEnd ≤ cell.lo then [] else cell :: endpointActiveCells p rest

def endpointMeshSB (cells : List EndpointMeshCell) : ℚ :=
  (cells.map (fun c => (c.hi-c.lo)*c.density)).sum

def endpointMeshSD (p : EndpointInput) (cells : List EndpointMeshCell) : ℚ :=
  (cells.map (fun c => (c.hi-c.lo)*c.density/endpointWeight p c)).sum

/-- Rounded accumulation dominates the exact mesh sums. This connects the
run trace to the rectangle bounds, independently of all generated data. -/
theorem endpointRunValid_sums {p : EndpointInput} {cells : List EndpointMeshCell}
    {st out : EndpointState} (h : EndpointRunValid p cells st out) :
    st.sb+endpointMeshSB (endpointActiveCells p cells) ≤ out.sb ∧
      st.sd+endpointMeshSD p (endpointActiveCells p cells) ≤ out.sd := by
  induction h with
  | nil st => simp [endpointActiveCells, endpointMeshSB, endpointMeshSD]
  | done cell rest st h => simp [endpointActiveCells, h, endpointMeshSB, endpointMeshSD]
  | step cell rest st out ha hp tail ih =>
    simp only [endpointActiveCells, if_neg ha, endpointMeshSB, endpointMeshSD,
      List.map_cons, List.sum_cons]
    have hb := le_upper (st.sb+(cell.hi-cell.lo)*cell.density)
    have hd := le_upper (st.sd+(cell.hi-cell.lo)*cell.density/endpointWeight p cell)
    dsimp only [endpointNext, endpointMeshSB, endpointMeshSD] at ih
    constructor <;> linarith only [ih.1, ih.2, hb, hd]

theorem endpointRunValid_weights {p : EndpointInput} {cells : List EndpointMeshCell}
    {st out : EndpointState} (h : EndpointRunValid p cells st out) :
    ∀ cell ∈ endpointActiveCells p cells, 0 < endpointWeight p cell := by
  induction h with
  | nil st => simp [endpointActiveCells]
  | done cell rest st h => simp [endpointActiveCells, h]
  | step cell rest st out ha hp tail ih =>
    intro c hc
    simp only [endpointActiveCells, if_neg ha, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hp
    · exact ih c hc

theorem endpointRunValid_run {p : EndpointInput} {cells : List EndpointMeshCell}
    {st out : EndpointState} (h : EndpointRunValid p cells st out) :
    endpointRun p cells st = some out := by
  induction h with
  | nil st => rfl
  | done cell rest st h => simp [endpointRun, h]
  | step cell rest st out ha hp tail ih => simpa [endpointRun, ha, hp] using ih

theorem endpointBudgetValues_mesh_sums (p : EndpointInput) (v : EndpointValues)
    (hv : endpointBudgetValues p = some v) :
    ∃ st, endpointRun p (endpointMeshCells p.params p.mesh) {} = some st ∧
      endpointMeshSB (endpointActiveCells p (endpointMeshCells p.params p.mesh)) ≤ st.sb ∧
      endpointMeshSD p (endpointActiveCells p (endpointMeshCells p.params p.mesh)) ≤ st.sd ∧
      (∀ c ∈ endpointActiveCells p (endpointMeshCells p.params p.mesh), 0 < endpointWeight p c) ∧
      v = endpointValues p (endpointGlobalDensity (endpointMeshCells p.params p.mesh)) st := by
  obtain ⟨st, hr, hg, ht, heq⟩ := endpointBudgetValues_trace p v hv
  have hs := endpointRunValid_sums hr
  have hweights := endpointRunValid_weights hr
  have hrun := endpointRunValid_run hr
  exact ⟨st, hrun, by simpa using hs.1, by simpa using hs.2, hweights, heq⟩

def endpointPoint (mesh : List ℚ) (i : ℕ) : ℚ := mesh[i]?.getD 0

def endpointCellAt (params : EndpointParameters) (mesh : List ℚ) (i : ℕ) : EndpointMeshCell :=
  ⟨endpointPoint mesh i, endpointPoint mesh (i+1),
    upper (endpointDensity params (endpointPoint mesh i) (endpointPoint mesh (i+1)))⟩

/-- Structural checks only: the reflected list is exactly the prefix used
by the arithmetic checker and spans its declared time interval. -/
def checkEndpointPrefix (p : EndpointInput) (n : ℕ) : Bool :=
  decide (endpointPoint p.mesh 0 = 0 ∧ endpointPoint p.mesh n = p.timeEnd) &&
    (List.range n).all (fun i => decide (0 ≤ endpointPoint p.mesh i ∧
      endpointPoint p.mesh i ≤ endpointPoint p.mesh (i+1) ∧ 0 ≤ (endpointCellAt p.params p.mesh i).density)) &&
    decide ((List.range n).map (endpointCellAt p.params p.mesh) =
      endpointActiveCells p (endpointMeshCells p.params p.mesh))

structure EndpointPrefixFacts (p : EndpointInput) (n : ℕ) : Prop where
  first : endpointPoint p.mesh 0 = 0
  last : endpointPoint p.mesh n = p.timeEnd
  bounds : ∀ i < n, 0 ≤ endpointPoint p.mesh i ∧
    endpointPoint p.mesh i ≤ endpointPoint p.mesh (i+1) ∧ 0 ≤ (endpointCellAt p.params p.mesh i).density
  cells : (List.range n).map (endpointCellAt p.params p.mesh) =
    endpointActiveCells p (endpointMeshCells p.params p.mesh)

theorem checkEndpointPrefix_sound (p : EndpointInput) (n : ℕ)
    (h : checkEndpointPrefix p n = true) : EndpointPrefixFacts p n := by
  simp only [checkEndpointPrefix, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1.1.1, h.1.1.2, fun i hi => h.1.2 i hi, h.2⟩

def checkEndpointGlobal (params : EndpointParameters) (mesh : List ℚ) (n : ℕ) : Bool :=
  let cells := endpointMeshCells params mesh
  let global := endpointGlobalDensity cells
  decide (endpointPoint mesh 0 = 0 ∧ endpointPoint mesh n = mesh.getLastD 0 ∧ 0 < endpointPoint mesh n) &&
    (List.range n).all (fun i => decide (0 ≤ endpointPoint mesh i ∧
      endpointPoint mesh i ≤ endpointPoint mesh (i+1) ∧ 0 ≤ (endpointCellAt params mesh i).density ∧
      (endpointCellAt params mesh i).density ≤ global)) &&
    decide ((List.range n).map (endpointCellAt params mesh) = cells)

structure EndpointGlobalFacts (params : EndpointParameters) (mesh : List ℚ) (n : ℕ) : Prop where
  first : endpointPoint mesh 0 = 0
  last : endpointPoint mesh n = mesh.getLastD 0
  end_pos : 0 < endpointPoint mesh n
  bounds : ∀ i < n, 0 ≤ endpointPoint mesh i ∧ endpointPoint mesh i ≤ endpointPoint mesh (i+1) ∧
    0 ≤ (endpointCellAt params mesh i).density ∧
    (endpointCellAt params mesh i).density ≤ endpointGlobalDensity (endpointMeshCells params mesh)
  cells : (List.range n).map (endpointCellAt params mesh) = endpointMeshCells params mesh

theorem checkEndpointGlobal_sound (params : EndpointParameters) (mesh : List ℚ) (n : ℕ)
    (h : checkEndpointGlobal params mesh n = true) : EndpointGlobalFacts params mesh n := by
  simp only [checkEndpointGlobal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, fun i hi => h.1.2 i hi, h.2⟩

end SmallNumerics
end DrsConjecture
