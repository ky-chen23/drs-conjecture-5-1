import DrsConjecture.SmallEndpointReplay

namespace DrsConjecture
open SmallNumerics

private theorem endpoint_list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem endpointCellAt_density_real_bound (params : EndpointParameters) (mesh : List ℚ) (i : ℕ) :
    endpointDensityReal (params.c:ℝ) (params.limit:ℝ) (params.tau:ℝ)
      (endpointPoint mesh i:ℝ) (endpointPoint mesh (i+1):ℝ) ≤
        ((endpointCellAt params mesh i).density:ℝ) := by
  rw [← endpointDensity_cast]
  exact real_le_upper _

theorem endpoint_prefix_real_sums {p : EndpointInput} {n : ℕ} {out : EndpointState}
    (g : EndpointPrefixFacts p n)
    (hr : EndpointRunValid p (endpointMeshCells p.params p.mesh) {} out) :
    (∑ i ∈ Finset.range n, ((endpointPoint p.mesh (i+1):ℝ)-(endpointPoint p.mesh i:ℝ))*
      ((endpointCellAt p.params p.mesh i).density:ℝ)) ≤ (out.sb:ℝ) ∧
    (∑ i ∈ Finset.range n, ((endpointPoint p.mesh (i+1):ℝ)-(endpointPoint p.mesh i:ℝ))*
      ((endpointCellAt p.params p.mesh i).density:ℝ)/(endpointWeight p (endpointCellAt p.params p.mesh i):ℝ)) ≤
      (out.sd:ℝ) := by
  have hs := endpointRunValid_sums hr
  rw [← g.cells] at hs
  simp only [endpointMeshSB, endpointMeshSD, List.map_map, Function.comp_def,
    endpoint_list_range_sum, zero_add] at hs
  constructor
  · have hb : ((∑ i ∈ Finset.range n, ((endpointCellAt p.params p.mesh i).hi-
        (endpointCellAt p.params p.mesh i).lo)*(endpointCellAt p.params p.mesh i).density):ℝ) ≤
        (out.sb:ℝ) := by exact_mod_cast hs.1
    push_cast at hb
    exact hb
  · have hd : ((∑ i ∈ Finset.range n, ((endpointCellAt p.params p.mesh i).hi-
        (endpointCellAt p.params p.mesh i).lo)*(endpointCellAt p.params p.mesh i).density/
        endpointWeight p (endpointCellAt p.params p.mesh i)):ℝ) ≤ (out.sd:ℝ) := by exact_mod_cast hs.2
    push_cast at hd
    exact hd

theorem endpoint_prefix_weight_pos {p : EndpointInput} {n : ℕ} {out : EndpointState}
    (g : EndpointPrefixFacts p n)
    (hr : EndpointRunValid p (endpointMeshCells p.params p.mesh) {} out) (i : ℕ) (hi : i < n) :
    (0:ℝ) < (endpointWeight p (endpointCellAt p.params p.mesh i):ℝ) := by
  have h := endpointRunValid_weights hr (endpointCellAt p.params p.mesh i)
    (by rw [← g.cells]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  exact_mod_cast h

theorem endpoint_finite_mesh_SB {p : EndpointInput} {n : ℕ} {out : EndpointState}
    (g : EndpointPrefixFacts p n)
    (hr : EndpointRunValid p (endpointMeshCells p.params p.mesh) {} out)
    (K : ℕ) (l : ℝ) (hl : 0 < l) (hlδ : l ≤ (p.params.limit:ℝ))
    (hτ : (0:ℝ) < (p.params.tau:ℝ)) (hT : (K:ℝ)*l ≤ (p.timeEnd:ℝ)) :
    l*(∑ j ∈ Finset.range K, endpointDiscreteCap (p.params.c:ℝ) (p.params.tau:ℝ) l (j+1)/
      (((j+1:ℕ):ℝ)*l)) ≤ (out.sb:ℝ) := by
  apply (endpoint_cap_mesh_bound K n l (p.params.c:ℝ) (p.params.limit:ℝ) (p.params.tau:ℝ)
    (fun i => (endpointPoint p.mesh i:ℝ)) (fun i => ((endpointCellAt p.params p.mesh i).density:ℝ))
    hl hlδ hτ (by simp only []; exact_mod_cast g.first) (by dsimp only; rw [g.last]; exact hT)
    (fun i hi => by simp only []; exact_mod_cast (g.bounds i hi).2.1)
    (fun i hi => by simp only []; exact_mod_cast (g.bounds i hi).1)
    (fun i hi => by simp only []; exact_mod_cast (g.bounds i hi).2.2)
    (fun i _ => endpointCellAt_density_real_bound p.params p.mesh i)).trans
  exact (endpoint_prefix_real_sums g hr).1

theorem endpoint_finite_mesh_SD {p : EndpointInput} {n : ℕ} {out : EndpointState}
    (g : EndpointPrefixFacts p n)
    (hr : EndpointRunValid p (endpointMeshCells p.params p.mesh) {} out)
    (K : ℕ) (l : ℝ) (P : ℕ → ℝ) (hl : 0 < l) (hlδ : l ≤ (p.params.limit:ℝ))
    (hτ : (0:ℝ) < (p.params.tau:ℝ)) (hT : (K:ℝ)*l ≤ (p.timeEnd:ℝ))
    (hP : ∀ j < K, ∀ i < n,
      0 < smallOverlap (endpointPoint p.mesh i:ℝ) (endpointPoint p.mesh (i+1):ℝ)
        ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) →
      (endpointWeight p (endpointCellAt p.params p.mesh i):ℝ) ≤ P j) :
    l*(∑ j ∈ Finset.range K, endpointDiscreteCap (p.params.c:ℝ) (p.params.tau:ℝ) l (j+1)/
      ((((j+1:ℕ):ℝ)*l)*P j)) ≤ (out.sd:ℝ) := by
  apply (endpoint_cap_weighted_mesh_bound K n l (p.params.c:ℝ) (p.params.limit:ℝ) (p.params.tau:ℝ)
    (fun i => (endpointPoint p.mesh i:ℝ)) (fun i => ((endpointCellAt p.params p.mesh i).density:ℝ))
    (fun i => (endpointWeight p (endpointCellAt p.params p.mesh i):ℝ)) P
    hl hlδ hτ (by simp only []; exact_mod_cast g.first) (by dsimp only; rw [g.last]; exact hT)
    (fun i hi => by simp only []; exact_mod_cast (g.bounds i hi).2.1)
    (fun i hi => by simp only []; exact_mod_cast (g.bounds i hi).1)
    (fun i hi => by simp only []; exact_mod_cast (g.bounds i hi).2.2)
    (endpoint_prefix_weight_pos g hr)
    (fun i _ => endpointCellAt_density_real_bound p.params p.mesh i) hP).trans
  exact (endpoint_prefix_real_sums g hr).2

theorem endpoint_global_cap_checked {params : EndpointParameters} {mesh : List ℚ} {M : ℕ}
    (g : EndpointGlobalFacts params mesh M) (l : ℝ) (hl : 0 < l)
    (hlδ : l ≤ (params.limit:ℝ)) (hτ : (0:ℝ) < (params.tau:ℝ))
    (hsat : ∀ u, (mesh.getLastD 0:ℝ) ≤ u →
      endpointCapReal (params.c:ℝ) (params.limit:ℝ) (params.tau:ℝ) u ≤
        endpointCapReal (params.c:ℝ) (params.limit:ℝ) (params.tau:ℝ) (mesh.getLastD 0:ℝ))
    (htail : endpointDensity params (mesh.getLastD 0) (mesh.getLastD 0+params.limit) ≤
      endpointGlobalDensity (endpointMeshCells params mesh)) (n : ℕ) (hn : 0 < n) :
    endpointDiscreteCap (params.c:ℝ) (params.tau:ℝ) l n/((n:ℝ)*l) ≤
      (endpointGlobalDensity (endpointMeshCells params mesh):ℝ) := by
  apply endpoint_global_cap_ratio M (fun i => (endpointPoint mesh i:ℝ)) hl hlδ hτ
    (by simp only []; exact_mod_cast g.first) (by simp only []; exact_mod_cast g.end_pos)
    (fun i hi => by simp only []; exact_mod_cast (g.bounds i hi).1) _ _ _ n hn
  · intro i hi
    exact (endpointCellAt_density_real_bound params mesh i).trans
      (by exact_mod_cast (g.bounds i hi).2.2.2)
  · simpa only [g.last] using hsat
  · dsimp only
    rw [g.last, ← Rat.cast_add, ← endpointDensity_cast]
    exact_mod_cast htail

theorem endpoint_unbounded_mesh_SD {p : EndpointInput} {n : ℕ} {out : EndpointState}
    (g : EndpointPrefixFacts p n)
    (hr : EndpointRunValid p (endpointMeshCells p.params p.mesh) {} out)
    (K : ℕ) (l : ℝ) (P : ℕ → ℝ) (A slope : ℝ)
    (hl : 0 < l) (hlδ : l ≤ (p.params.limit:ℝ)) (hτ : (0:ℝ) < (p.params.tau:ℝ))
    (hE : (0:ℝ) < (p.timeEnd:ℝ)) (hA : 0 ≤ A) (hslope : 0 < slope)
    (hP : ∀ j < K, ∀ i < n,
      0 < smallOverlap (endpointPoint p.mesh i:ℝ) (endpointPoint p.mesh (i+1):ℝ)
        ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) →
      (endpointWeight p (endpointCellAt p.params p.mesh i):ℝ) ≤ P j)
    (hcap : ∀ j < K, endpointDiscreteCap (p.params.c:ℝ) (p.params.tau:ℝ) l (j+1) ≤ A)
    (htailP : ∀ j < K, 0 < smallTailMass (p.timeEnd:ℝ) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) →
      slope*(((j+1:ℕ):ℝ)*l) ≤ P j) :
    l*(∑ j ∈ Finset.range K, endpointDiscreteCap (p.params.c:ℝ) (p.params.tau:ℝ) l (j+1)/
      ((((j+1:ℕ):ℝ)*l)*P j)) ≤ (out.sd:ℝ)+A/(slope*(p.timeEnd:ℝ)) := by
  let V (j : ℕ) := endpointDiscreteCap (p.params.c:ℝ) (p.params.tau:ℝ) l (j+1)/
    ((((j+1:ℕ):ℝ)*l)*P j)
  have hmesh := endpoint_mesh_split K n l (fun i => (endpointPoint p.mesh i:ℝ))
    (fun i => ((endpointCellAt p.params p.mesh i).density:ℝ)/
      (endpointWeight p (endpointCellAt p.params p.mesh i):ℝ)) V hl.le
    (by simp only []; exact_mod_cast g.first)
    (fun i hi => by simp only []; exact_mod_cast (g.bounds i hi).2.1)
    (fun i hi => div_nonneg (by exact_mod_cast (g.bounds i hi).2.2)
      (endpoint_prefix_weight_pos g hr i hi).le) (by
      intro j hj i hi ho
      have hd := (endpoint_discrete_density_overlap hl hlδ hτ
        (by simp only []; exact_mod_cast (g.bounds i hi).1) j ho).trans
          (endpointCellAt_density_real_bound p.params p.mesh i)
      have hw := endpoint_prefix_weight_pos g hr i hi
      have hdiss := hP j hj i hi ho
      have hp := hw.trans_le hdiss
      dsimp only [V]
      rw [← div_div]
      exact (div_le_div_of_nonneg_right hd hp.le).trans
        (div_le_div_of_nonneg_left (by exact_mod_cast (g.bounds i hi).2.2) hw hdiss))
  have htail := endpoint_tail_sum K hE hl (div_nonneg hA hslope.le) V (by
    intro j hj ho
    have hu : 0 < ((j+1:ℕ):ℝ)*l := mul_pos (by positivity) hl
    have hdiss := htailP j hj ho
    have hp := (mul_pos hslope hu).trans_le hdiss
    dsimp only [V]
    calc
      _ ≤ A/((((j+1:ℕ):ℝ)*l)*P j) := div_le_div_of_nonneg_right (hcap j hj) (mul_pos hu hp).le
      _ ≤ A/((((j+1:ℕ):ℝ)*l)*(slope*(((j+1:ℕ):ℝ)*l))) :=
        div_le_div_of_nonneg_left hA (mul_pos hu (mul_pos hslope hu))
          (mul_le_mul_of_nonneg_left hdiss hu.le)
      _ = (A/slope)/(((j+1:ℕ):ℝ)*l)^2 := by ring)
  have hs := (endpoint_prefix_real_sums g hr).2
  dsimp only at hmesh
  rw [g.last] at hmesh
  have hsum : (∑ i ∈ Finset.range n,
      ((endpointPoint p.mesh (i+1):ℝ)-(endpointPoint p.mesh i:ℝ))*
        (((endpointCellAt p.params p.mesh i).density:ℝ)/(endpointWeight p (endpointCellAt p.params p.mesh i):ℝ))) ≤
          (out.sd:ℝ) := by convert hs using 1; apply Finset.sum_congr rfl; intros; ring
  calc
    _ ≤ (out.sd:ℝ)+(A/slope)/(p.timeEnd:ℝ) := by
      exact hmesh.trans (add_le_add hsum htail)
    _ = _ := by ring

end DrsConjecture
