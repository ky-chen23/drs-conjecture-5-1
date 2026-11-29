import DrsConjecture.SmallNumerics

/-! Exact rational endpoint envelope, including the integral mesh and the
unbounded-time correction. This is the arithmetic part of the endpoint proof. -/

namespace DrsConjecture.SmallNumerics

structure EndpointParameters where
  r : ℚ
  limit : ℚ
  deriving DecidableEq

def EndpointParameters.c (p : EndpointParameters) : ℚ := 3 * p.r / (1 + p.r)
def EndpointParameters.tau (p : EndpointParameters) : ℚ := 3 * p.r / 2

def endpointCap (p : EndpointParameters) (u : ℚ) : ℚ :=
  let x := min u p.limit
  let z := min p.tau (max 0 (u - p.limit))
  let area := x ^ 2 / 2 + p.limit * x + z ^ 2 / 2 + 2 * p.limit * z -
    2 * (z ^ 3 / 3 + p.limit * z ^ 2) / p.tau +
    (z ^ 4 / 4 + 2 * p.limit * z ^ 3 / 3) / p.tau ^ 2
  min (p.c ^ 2 * area) (p.c ^ 2 * u * (u + p.limit) / 2)

def endpointDensity (p : EndpointParameters) (a b : ℚ) : ℚ :=
  let bound := p.c ^ 2 * (b + 2 * p.limit) / 2
  if a = 0 then bound else min bound (endpointCap p (b + p.limit) / a)

structure EndpointMeshCell where
  lo : ℚ
  hi : ℚ
  density : ℚ
  deriving DecidableEq

def endpointMeshCells (p : EndpointParameters) : List ℚ → List EndpointMeshCell
  | a :: b :: rest => ⟨a, b, upper (endpointDensity p a b)⟩ :: endpointMeshCells p (b :: rest)
  | _ => []

def endpointGlobalDensity (cells : List EndpointMeshCell) : ℚ :=
  cells.foldl (fun d cell => max d cell.density) 0

structure EndpointInput where
  params : EndpointParameters
  mesh : List ℚ
  left : ℚ
  right : Option ℚ
  deriving DecidableEq

def EndpointInput.meshEnd (p : EndpointInput) : ℚ := p.mesh.getLastD 0
def EndpointInput.timeEnd (p : EndpointInput) : ℚ := p.right.getD p.meshEnd

def EndpointInput.theta (p : EndpointInput) : ℚ :=
  if 2 + 2 * p.left < p.params.tau then p.params.c / 2 else p.params.c / (2 + p.left)

def EndpointInput.slope (p : EndpointInput) : ℚ :=
  2 - p.params.limit - 2 * p.params.r / (2 - p.theta)

def EndpointInput.denom (p : EndpointInput) : ℚ :=
  2 + 2 * p.left - min p.params.tau p.left

def endpointWeight (p : EndpointInput) (cell : EndpointMeshCell) : ℚ :=
  2 - 2 * p.params.limit + p.slope * (if 0 ≤ p.slope then cell.lo
    else min (cell.hi + p.params.limit) p.timeEnd)

structure EndpointState where
  sb : ℚ := 0
  sd : ℚ := 0
  deriving DecidableEq

def endpointNext (p : EndpointInput) (st : EndpointState) (cell : EndpointMeshCell) : EndpointState :=
  ⟨upper (st.sb + (cell.hi - cell.lo) * cell.density),
    upper (st.sd + (cell.hi - cell.lo) * cell.density / endpointWeight p cell)⟩

def endpointRun (p : EndpointInput) : List EndpointMeshCell → EndpointState → Option EndpointState
  | [], st => some st
  | cell :: rest, st =>
    if p.timeEnd ≤ cell.lo then some st
    else if 0 < endpointWeight p cell then endpointRun p rest (endpointNext p st cell)
    else none

inductive EndpointRunValid (p : EndpointInput) : List EndpointMeshCell → EndpointState → EndpointState → Prop
  | nil (st) : EndpointRunValid p [] st st
  | done (cell rest st) (h : p.timeEnd ≤ cell.lo) : EndpointRunValid p (cell :: rest) st st
  | step (cell rest st out) (ha : ¬ p.timeEnd ≤ cell.lo) (hp : 0 < endpointWeight p cell)
      (tail : EndpointRunValid p rest (endpointNext p st cell) out) :
      EndpointRunValid p (cell :: rest) st out

theorem endpointRun_sound (p : EndpointInput) (cells : List EndpointMeshCell) (st out : EndpointState)
    (h : endpointRun p cells st = some out) : EndpointRunValid p cells st out := by
  induction cells generalizing st with
  | nil => cases h; exact .nil _
  | cons cell rest ih =>
    simp only [endpointRun] at h
    split at h
    · cases h; exact .done _ _ _ ‹_›
    · split at h
      · exact .step _ _ _ _ ‹_› ‹_› (ih _ h)
      · contradiction

structure EndpointValues where
  rootArg : ℚ
  denom : ℚ
  terminal : ℚ
  sd : ℚ
  deriving DecidableEq

def endpointValues (p : EndpointInput) (global : ℚ) (st : EndpointState) : EndpointValues := Id.run do
  let sd := if p.right.isNone then st.sd + endpointCap p.params p.timeEnd / (p.slope * p.timeEnd)
    else st.sd
  let rootArg := if p.right.isNone then global * p.left else st.sb
  let capPerT := match p.right with
    | none => global
    | some right => min global (p.params.c ^ 2 * (right + p.params.limit) / 2)
  let terminal := 5 / 8 * capPerT * (2 + p.left) / p.denom ^ 2
  let kap := kappa p.left p.params.r
  let terminal := if 0 < kap then
    min terminal (endpointCap p.params p.timeEnd / (4 * kap * p.denom ^ 2)) else terminal
  return ⟨rootArg, p.denom, terminal, sd⟩

def endpointFinal (v : EndpointValues) : ℚ :=
  upper (upperSqrt v.rootArg / v.denom + v.terminal + v.sd / 4)

noncomputable def endpointRealFinal (v : EndpointValues) : ℝ :=
  Real.sqrt (v.rootArg : ℝ) / (v.denom : ℝ) + (v.terminal : ℝ) + (v.sd : ℝ) / 4

theorem endpointFinal_real_bound (v : EndpointValues) (hd : 0 < v.denom) :
    endpointRealFinal v ≤ (endpointFinal v : ℝ) := by
  have hs := real_sqrt_le_upperSqrt v.rootArg
  have hd' : (0 : ℝ) ≤ (v.denom : ℝ) := by exact_mod_cast hd.le
  have hdiv := div_le_div_of_nonneg_right hs hd'
  have hr := real_le_upper (upperSqrt v.rootArg / v.denom + v.terminal + v.sd / 4)
  unfold endpointFinal endpointRealFinal
  push_cast at hr ⊢
  linarith

def endpointBudgetValues (p : EndpointInput) : Option EndpointValues :=
  let cells := endpointMeshCells p.params p.mesh
  let global := endpointGlobalDensity cells
  if endpointDensity p.params p.meshEnd (p.meshEnd + p.params.limit) > global then none else
    match endpointRun p cells {} with
    | none => none
    | some st =>
      if p.right.isNone ∧ ¬ 0 < p.slope then none else
      let v := endpointValues p global st
      if 0 ≤ v.rootArg ∧ 0 < v.denom then some v else none

def checkEndpointLe (p : EndpointInput) (bound : ℚ) : Bool :=
  match endpointBudgetValues p with
  | none => false
  | some v => decide (endpointFinal v ≤ bound)

theorem endpointBudgetValues_sound (p : EndpointInput) (v : EndpointValues)
    (h : endpointBudgetValues p = some v) : 0 ≤ v.rootArg ∧ 0 < v.denom := by
  unfold endpointBudgetValues at h
  dsimp only at h
  split at h
  · contradiction
  · cases hr : endpointRun p (endpointMeshCells p.params p.mesh) {} with
    | none => simp [hr] at h
    | some st =>
      simp only [hr] at h
      split at h
      · contradiction
      · split at h
        · cases h; assumption
        · contradiction

theorem endpointBudgetValues_trace (p : EndpointInput) (v : EndpointValues)
    (h : endpointBudgetValues p = some v) :
    ∃ st,
      EndpointRunValid p (endpointMeshCells p.params p.mesh) {} st ∧
      endpointDensity p.params p.meshEnd (p.meshEnd + p.params.limit) ≤
        endpointGlobalDensity (endpointMeshCells p.params p.mesh) ∧
      (p.right.isNone = true → 0 < p.slope) ∧
      v = endpointValues p (endpointGlobalDensity (endpointMeshCells p.params p.mesh)) st := by
  unfold endpointBudgetValues at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hglobal
    cases hr : endpointRun p (endpointMeshCells p.params p.mesh) {} with
    | none => simp [hr] at h
    | some st =>
      simp only [hr] at h
      split at h
      · contradiction
      · rename_i htail
        split at h
        · cases h
          refine ⟨st, endpointRun_sound p _ _ _ hr, le_of_not_gt hglobal, ?_, rfl⟩
          intro hn
          by_contra hb
          exact htail ⟨hn, hb⟩
        · contradiction

theorem checkEndpointLe_real_sound (p : EndpointInput) (bound : ℚ)
    (h : checkEndpointLe p bound = true) :
    ∃ v, endpointBudgetValues p = some v ∧ endpointRealFinal v ≤ (bound : ℝ) := by
  unfold checkEndpointLe at h
  split at h
  · contradiction
  · rename_i v hv
    have hb : endpointFinal v ≤ bound := of_decide_eq_true h
    have hbr : (endpointFinal v : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hb
    exact ⟨v, hv, (endpointFinal_real_bound v (endpointBudgetValues_sound p v hv).2).trans hbr⟩

end DrsConjecture.SmallNumerics
