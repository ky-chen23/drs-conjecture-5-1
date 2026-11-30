import DrsConjecture.SmallEndpointBounds
import DrsConjecture.SmallEndpointWeight
import DrsConjecture.SmallEndpointRate

namespace DrsConjecture
open SmallNumerics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem endpoint_rate_of_checked_cell (C : CanonicalDrs H) (K : ℕ)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hK : 0 < K) (hlδ : C.lam ≤ 1/64)
    (p : EndpointInput) (v : EndpointValues) (M n : ℕ)
    (hparams : p.params = ⟨11/6,1/64⟩) (hend1024 : p.meshEnd = 1024)
    (gall : EndpointGlobalFacts p.params p.mesh M) (g : EndpointPrefixFacts p n)
    (hL : 0 ≤ (p.left:ℝ)) (hLT : (p.left:ℝ) ≤ (K:ℝ)*C.lam)
    (hRT : ∀ right, p.right = some right → (K:ℝ)*C.lam ≤ (right:ℝ))
    (hlefttail : p.right = none → 128 ≤ (p.left:ℝ))
    (hv : endpointBudgetValues p = some v) (hval : endpointRealFinal v ≤ 3799923/4000000) :
    4*(1+(K:ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  let l := C.lam
  let T := (K:ℝ)*l
  let w := endpointOrbitWeights l K
  let global := endpointGlobalDensity (endpointMeshCells p.params p.mesh)
  let capE := (endpointCap p.params p.timeEnd:ℝ)
  let P (j : ℕ) := smallP l (11/6) (w.θ j) j
  have hl : 0 < l := C.hlam
  have hT : 0 < T := mul_pos (by exact_mod_cast hK) C.hlam
  have hpc : (p.params.c:ℝ) = 33/17 := by rw [hparams]; norm_num [EndpointParameters.c]
  have hpτ : (p.params.tau:ℝ) = 11/4 := by rw [hparams]; norm_num [EndpointParameters.tau]
  have hpδ : (p.params.limit:ℝ) = 1/64 := by rw [hparams]; norm_num
  have hlδ' : l ≤ (p.params.limit:ℝ) := by rw [hpδ]; exact hlδ
  have hτ : (0:ℝ) < (p.params.tau:ℝ) := by rw [hpτ]; norm_num
  obtain ⟨st, htrace, hglobaltail, hslope, hvdef⟩ := endpointBudgetValues_trace p v hv
  have htend (h : (p.slope:ℝ) < 0) : T ≤ (p.timeEnd:ℝ) := by
    cases hh : p.right with
    | some right => simpa [EndpointInput.timeEnd,hh] using hRT right hh
    | none => have hp := hslope (by simp [hh]); exact (not_lt_of_ge (by exact_mod_cast hp.le) h).elim
  have hpmesh (j : ℕ) (hj : j < K) (i : ℕ) (hi : i < n)
      (ho : 0 < smallOverlap (endpointPoint p.mesh i:ℝ) (endpointPoint p.mesh (i+1):ℝ)
        ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l)) :
      (endpointWeight p (endpointCellAt p.params p.mesh i):ℝ) ≤ P j := by
    exact endpoint_weight_lower_overlap p l K j _ hparams C.hlam hlδ hj hL hLT ho htend
  have hp (j : ℕ) (hj : j < K) : 0 < P j := by
    by_cases hjend : (j:ℝ)*l < (p.timeEnd:ℝ)
    · have hfirst : (endpointPoint p.mesh 0:ℝ) = 0 := by exact_mod_cast g.first
      obtain ⟨i, hi, ho⟩ := endpoint_mesh_overlap_exists n (fun i => (endpointPoint p.mesh i:ℝ))
        hfirst C.hlam j (by simp only [g.last]; exact hjend)
      exact (endpoint_prefix_weight_pos g htrace i hi).trans_le (hpmesh j hj i hi ho)
    · have hnone : p.right = none := by
        cases hh : p.right with
        | none => rfl
        | some right =>
          have hend := hRT right hh
          have hjR : (j:ℝ) < (K:ℝ) := by exact_mod_cast hj
          have ht := mul_lt_mul_of_pos_right hjR C.hlam
          have he : (p.timeEnd:ℝ) = (right:ℝ) := by simp [EndpointInput.timeEnd,hh]
          rw [he] at hjend
          exact (hjend (ht.trans_le hend)).elim
      have hsp : (0:ℝ) < (p.slope:ℝ) := by exact_mod_cast hslope (by simp [hnone])
      exact (mul_pos hsp (mul_pos (by positivity : (0:ℝ) < ((j+1:ℕ):ℝ)) C.hlam)).trans_le
        (endpoint_tail_weight_lower p l K j hparams C.hlam hlδ hj.le hL hLT)
  have hsat (u : ℝ) (hu : (p.mesh.getLastD 0:ℝ) ≤ u) :
      endpointCapReal (p.params.c:ℝ) (p.params.limit:ℝ) (p.params.tau:ℝ) u ≤
        endpointCapReal (p.params.c:ℝ) (p.params.limit:ℝ) (p.params.tau:ℝ) (p.mesh.getLastD 0:ℝ) := by
    have he : (p.mesh.getLastD 0:ℝ) = 1024 := by exact_mod_cast hend1024
    rw [hpc,hpτ,hpδ,he]
    rw [he] at hu
    exact endpointCapReal_saturated (by norm_num) endpoint_cap_1024_saturation.1
      endpoint_cap_1024_saturation.2 hu
  have hglobal (k : ℕ) (hk : 0 < k) : endpointDiscreteCap (33/17) (11/4) l k/((k:ℝ)*l) ≤ (global:ℝ) := by
    have h := endpoint_global_cap_checked gall l C.hlam hlδ' hτ hsat hglobaltail k hk
    simpa only [hpc,hpτ] using h
  have hG0 : (0:ℝ) ≤ (global:ℝ) := by
    have hA : 0 ≤ endpointDiscreteCap (33/17) (11/4) l K := by
      unfold endpointDiscreteCap
      exact Finset.sum_nonneg (fun i _ => by positivity)
    exact (div_nonneg hA hT.le).trans (hglobal K hK)
  have hcap (k : ℕ) (hk : k ≤ K) : endpointDiscreteCap (33/17) (11/4) l k ≤ capE := by
    dsimp only [capE]
    rw [endpointCap_cast, hpc,hpτ,hpδ]
    cases hh : p.right with
    | some right =>
      have ht := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ (K:ℝ) by exact_mod_cast hk) C.hlam.le
      have hR := hRT right hh
      apply (endpoint_discrete_cap_bound C.hlam.le hlδ (by norm_num : (0:ℝ) < 11/4) k).trans
      apply endpointCapReal_mono (by norm_num) (by norm_num) (by positivity)
      simpa only [EndpointInput.timeEnd,hh,Option.getD_some] using ht.trans hR
    | none =>
      have he : (p.timeEnd:ℝ) = 1024 := by simp [EndpointInput.timeEnd,hh,hend1024]
      rw [he]
      exact endpoint_cap_before_saturated_end C.hlam.le hlδ (by norm_num)
        endpoint_cap_1024_saturation.1 endpoint_cap_1024_saturation.2 k
  have hsd : smallBudgetSD (fun i : Fin K => w.b i) (fun i => w.p i)
      (fun i => w.z i) (fun i => w.h i) ≤ (25/24)*(v.sd:ℝ) := by
    apply (endpoint_orbit_SD l K C.hlam hp).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [hvdef]
    change _ ≤ ((if p.right.isNone then st.sd+endpointCap p.params p.timeEnd/(p.slope*p.timeEnd) else st.sd : ℚ):ℝ)
    cases hh : p.right with
    | some right =>
      have ht : T ≤ (p.timeEnd:ℝ) := by simpa [EndpointInput.timeEnd,hh] using hRT right hh
      have hs := endpoint_finite_mesh_SD g htrace K l P C.hlam hlδ' hτ ht hpmesh
      simpa only [hpc,hpτ,endpointValues,hh,Option.isNone_some,Bool.false_eq_true,↓reduceIte] using hs
    | none =>
      have he : (p.timeEnd:ℝ) = 1024 := by simp [EndpointInput.timeEnd,hh,hend1024]
      have hsp : (0:ℝ) < (p.slope:ℝ) := by exact_mod_cast hslope (by simp [hh])
      have hA : 0 ≤ capE := by
        dsimp only [capE]
        rw [endpointCap_cast,hpc,hpδ,hpτ,he]
        exact endpointCapReal_nonneg (by norm_num) (by norm_num) (by norm_num)
      have hs := endpoint_unbounded_mesh_SD g htrace K l P capE (p.slope:ℝ)
        C.hlam hlδ' hτ (by rw [he]; norm_num) hA hsp hpmesh
        (fun j hj => by simpa only [hpc,hpτ] using hcap (j+1) hj)
        (fun j hj _ => endpoint_tail_weight_lower p l K j hparams C.hlam hlδ hj.le hL hLT)
      simp only [Option.isNone_none,↓reduceIte] 
      push_cast
      simpa only [hpc,hpτ,capE,Nat.cast_add_one] using hs
  have hf : smallBudgetSF (fun i : Fin K => w.b i) (fun i => w.z i) ≤
      (25/24/(v.denom:ℝ))^2*(v.rootArg:ℝ) := by
    have horbit := endpoint_orbit_SF l K C.hlam
    have hdT := endpointOrbitDen_pos hT.le
    have hdL := endpointOrbitDen_pos hL
    have hden : (p.denom:ℝ) = endpointOrbitDen (p.left:ℝ) := by
      unfold EndpointInput.denom endpointOrbitDen
      rw [hparams]
      norm_num [EndpointParameters.tau]
    change smallBudgetSF (fun i : Fin K => w.b i) (fun i => w.z i) ≤
      (25/24/endpointOrbitDen T)^2*(l*(∑ j ∈ Finset.range K,
        endpointDiscreteCap (33/17) (11/4) l (j+1)/(((j+1:ℕ):ℝ)*l))) at horbit
    rw [hvdef]
    change _ ≤ (25/24/(p.denom:ℝ))^2*((if p.right.isNone then global*p.left else st.sb : ℚ):ℝ)
    rw [hden]
    cases hh : p.right with
    | some right =>
      have ht : T ≤ (p.timeEnd:ℝ) := by simpa [EndpointInput.timeEnd,hh] using hRT right hh
      have hs := endpoint_finite_mesh_SB g htrace K l C.hlam hlδ' hτ ht
      simp only [hpc,hpτ] at hs
      have hS0 : 0 ≤ l*(∑ j ∈ Finset.range K, endpointDiscreteCap (33/17) (11/4) l (j+1)/(((j+1:ℕ):ℝ)*l)) := by
        unfold endpointDiscreteCap
        positivity
      have hst := hS0.trans hs
      have hfac := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 25/24) hdL
        (endpoint_den_mono hL hLT).1
      have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (25/24)/endpointOrbitDen T)
        (by positivity : 0 ≤ (25/24)/endpointOrbitDen (p.left:ℝ))).mpr hfac
      apply horbit.trans
      apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
      have hm := mul_le_mul_of_nonneg_right hsq hst
      simpa only [hh,Option.isNone_some,Bool.false_eq_true,↓reduceIte] using hm
    | none =>
      have hs := endpoint_root_sum_global K C.hlam.le hglobal
      have hroot := endpoint_tail_root_mono (hlefttail hh) hLT hG0
      have hLden : 2+2*(p.left:ℝ)-11/4 = endpointOrbitDen (p.left:ℝ) := by
        unfold endpointOrbitDen
        rw [min_eq_left (by linarith [hlefttail hh])]
      have hTden : 2+2*T-11/4 = endpointOrbitDen T := by
        unfold endpointOrbitDen
        rw [min_eq_left (by linarith [hlefttail hh])]
      rw [hLden,hTden] at hroot
      have hsquare := (sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt ((global:ℝ)*T)/endpointOrbitDen T)
        (by positivity : 0 ≤ Real.sqrt ((global:ℝ)*(p.left:ℝ))/endpointOrbitDen (p.left:ℝ))).mpr hroot
      rw [div_pow,div_pow,Real.sq_sqrt (mul_nonneg hG0 hT.le),Real.sq_sqrt (mul_nonneg hG0 hL)] at hsquare
      have hm := mul_le_mul_of_nonneg_left hsquare (sq_nonneg (25/24:ℝ))
      apply horbit.trans
      apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
      simp only [Option.isNone_none,↓reduceIte]
      push_cast
      convert hm using 1 <;> dsimp only [T,l,global] <;> ring
  have hz := endpoint_terminal_value p global st l C.r K hparams C.hlam hlδ hK C.hr hr
    hL hLT hRT (hglobal K hK) (hcap K le_rfl)
  rw [← hvdef] at hz
  exact endpoint_rate_of_enclosures C K hr hK v (endpointBudgetValues_sound p v hv).1
    (endpointBudgetValues_sound p v hv).2 hval hp hf hz hsd

end DrsConjecture
