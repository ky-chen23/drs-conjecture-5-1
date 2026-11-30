import DrsConjecture.SmallTriangularRow

namespace DrsConjecture.SmallNumerics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A successful rational prefix cell proves the rate for each real trajectory
whose relaxation and horizon belong to that cell. -/
theorem prefix_rate (C : CanonicalDrs H) (K : ℕ) (ab : RationalInterval) (bound : ℚ)
    (hr : C.r ≤ 2*Real.sqrt 2-1) (hK0 : 0 < K) (hK : K < 64)
    (hgeom : 0 < ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ (65/64)*ab.1)
    (cell : (triangularPrefixInput (64/35) (208/99) (48/25) K ab).Contains C.lam ((K:ℝ)*C.lam))
    (checked : checkTriangularLe (triangularPrefixInput (64/35) (208/99) (48/25) K ab) bound = true)
    (hbound : bound ≤ 1) :
    4*(1+(K:ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  let p := triangularPrefixInput (64/35) (208/99) (48/25) K ab
  let w := p.orbitWeights C.lam K
  let κ := smallKappa w.T C.r
  have hr' : C.r ≤ 64/35 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have pars : TriangularParameters p := by
    refine ⟨hgeom.1, mul_nonneg (Nat.cast_nonneg K) hgeom.1.le, ?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [p,triangularPrefixInput]
  have hlast : p.last = K := triangularPrefix_last p K hK hgeom.1 hgeom.2.1 hgeom.2.2 rfl
  have hrght : p.right = some ((K:ℚ)*ab.2) := rfl
  have hkpos : 0 < w.T := mul_pos (by exact_mod_cast hK0 : 0 < (K:ℝ)) C.hlam
  have hκ : 0 < κ := by
    have h := smallKappa_lower hkpos.le C.hr.le hr
    change 0 < smallKappa w.T C.r
    by_contra! hnon
    linarith only [h, hkpos, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5*(2+w.T) by positivity) hnon]
  have hkap : (kappa (max p.left p.lo) p.r:ℝ) ≤ κ := by
    rw [kappa_cast]
    push_cast
    have hu : 0 ≤ max (p.left:ℝ) (p.lo:ℝ) := (show 0 ≤ (p.lo:ℝ) by exact_mod_cast pars.lo.le).trans (le_max_right _ _)
    have htime : max (p.left:ℝ) (p.lo:ℝ) ≤ w.T := by
      refine max_le cell.2.2.1 (cell.1.trans ?_)
      change C.lam ≤ (K:ℝ)*C.lam
      simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (K:ℝ) by exact_mod_cast hK0) C.hlam.le
    exact (smallKappa_mono_time hu htime (r := (p.r:ℝ)) (Or.inr (by norm_num [p,triangularPrefixInput]))).trans
      (smallKappa_antitone_parameter hkpos.le C.hr.le (by change C.r ≤ ((64/35:ℚ):ℝ); norm_num; exact hr'))
  have hlocal (i : ℕ) (hi : i < K)
      (hb : 0 < (triangularWeights p (i+1)).beta) (hp : 0 < (triangularWeights p (i+1)).p) :
      PrefixStepBounds p ((K:ℚ)*ab.2) K w.b w.p w.z w.h i := by
    have hstop := triangularWeights_stop_small p (i+1) (by omega) (by omega)
    have h := triangular_orbit_prefix_step p C.lam K i _ pars cell (cell.2.2.2 _ hrght) hi
      (show i+1 ≤ triangularStop p (i+1) from hstop.ge) hb hp
    have hscale : p.lossFactor = 1 := by norm_num [TriangularInput.lossFactor,p,triangularPrefixInput]
    simpa only [hscale, div_one] using h
  obtain ⟨hb,hp,diag,hdiag,hbudget⟩ := prefixCertificate_budget p _ bound K w.b w.p w.z w.h κ
    hK0 hK hlast hrght hlocal hkap checked
  apply small_rate_of_budget C w κ rfl (by change C.r ≤ ((64/35:ℚ):ℝ); norm_num; exact hr')
    (by norm_num [w,p,TriangularInput.orbitWeights,triangularPrefixInput])
    (by norm_num [w,p,TriangularInput.orbitWeights,triangularPrefixInput])
    (by norm_num [w,p,TriangularInput.orbitWeights,triangularPrefixInput]) le_rfl
  exact ⟨hκ,hb,hp,diag,hdiag,hbudget.trans (by exact_mod_cast hbound)⟩

end DrsConjecture.SmallNumerics
