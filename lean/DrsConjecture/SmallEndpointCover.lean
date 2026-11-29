import DrsConjecture.Certs.SmallNumerics.EndpointAll

namespace DrsConjecture.SmallNumerics

open Certs

/-- The selected cell carries the exact trace used by its own numerical leaf,
the prefix geometry at the same endpoint, and the real horizon bounds. -/
private theorem endpoint_orbit_cell_of_cover (mesh : List ℚ) (times : List RationalTimeInterval)
    (hmesh : mesh.getLastD 0 = 1024)
    (hglobal : checkEndpointGlobal ⟨11/6,1/64⟩ mesh 1455 = true)
    (hcover : checkTimeCover 0 times = true)
    (hbounds : times.all (fun tc => decide (0 ≤ tc.1 ∧ (tc.2 = none → 128 ≤ tc.1))) = true)
    (hchecks : ∀ tc ∈ times,
      let p : EndpointInput := ⟨⟨11/6,1/64⟩,mesh,tc.1,tc.2⟩
      checkEndpointLe p small_endpoint_bound = true ∧ ∃ n, checkEndpointPrefix p n = true)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ p : EndpointInput, p.params = ⟨11/6,1/64⟩ ∧
      p.meshEnd = 1024 ∧ EndpointGlobalFacts p.params p.mesh 1455 ∧
      (∃ n, EndpointPrefixFacts p n) ∧ 0 ≤ p.left ∧
      (p.right = none → 128 ≤ p.left) ∧ (p.left:ℝ) ≤ T ∧
      (∀ right, p.right = some right → T ≤ (right:ℝ)) ∧
      ∃ v, endpointBudgetValues p = some v ∧ endpointRealFinal v ≤ 3799923/4000000 := by
  obtain ⟨tc,htc,hleft,hright⟩ := checkTimeCover_sound 0 times
    hcover T (by simpa using hT)
  let p : EndpointInput := ⟨⟨11/6,1/64⟩,mesh,tc.1,tc.2⟩
  have ht : 0 ≤ tc.1 ∧ (tc.2 = none → 128 ≤ tc.1) :=
    of_decide_eq_true ((List.all_eq_true (p := fun t : ℚ × Option ℚ =>
      decide (0 ≤ t.1 ∧ (t.2 = none → 128 ≤ t.1)))).mp hbounds tc htc)
  obtain ⟨hval,n,hn⟩ := hchecks tc htc
  refine ⟨p,rfl,hmesh,checkEndpointGlobal_sound _ _ _ hglobal,
    ⟨n,checkEndpointPrefix_sound p n hn⟩,ht.1,ht.2,hleft,hright,?_⟩
  obtain ⟨v,hv,hb⟩ := checkEndpointLe_real_sound p small_endpoint_bound hval
  exact ⟨v,hv,by simpa only [small_endpoint_bound, Rat.cast_div, Rat.cast_ofNat] using hb⟩


theorem endpoint_orbit_cell (T : ℝ) (hT : 0 ≤ T) :
    ∃ p : EndpointInput, p.params = ⟨11/6,1/64⟩ ∧
      p.meshEnd = 1024 ∧ EndpointGlobalFacts p.params p.mesh 1455 ∧
      (∃ n, EndpointPrefixFacts p n) ∧ 0 ≤ p.left ∧
      (p.right = none → 128 ≤ p.left) ∧ (p.left:ℝ) ≤ T ∧
      (∀ right, p.right = some right → T ≤ (right:ℝ)) ∧
      ∃ v, endpointBudgetValues p = some v ∧ endpointRealFinal v ≤ 3799923/4000000 :=
  endpoint_orbit_cell_of_cover small_endpoint_mesh small_endpoint_times small_endpoint_mesh_last
    small_endpoint_global_checked small_endpoint_time_cover small_endpoint_time_bounds
    small_endpoint_checks T hT

end DrsConjecture.SmallNumerics
