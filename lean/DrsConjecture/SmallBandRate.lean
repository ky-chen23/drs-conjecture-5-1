import DrsConjecture.SmallGroupedDynamics
import DrsConjecture.SmallTriangularRow
import DrsConjecture.SmallBudgetScale
import DrsConjecture.SmallCapDynamics

namespace DrsConjecture.SmallNumerics

theorem triangular_orbit_block (p : TriangularInput) (l : ℝ) (K n stop : ℕ) (right : ℚ)
    (params : TriangularParameters p) (cell : p.Contains l ((K : ℝ)*l))
    (hR : (K : ℝ)*l ≤ (right : ℝ)) (_hn : n < stop) (hstopK : stop ≤ K)
    (hstop : stop ≤ (triangularWeights p (n+1)).stop)
    (hw : (triangularWeights p (n+1)).w = 0)
    (hb : 0 < (triangularWeights p (n+1)).beta)
    (hp : 0 < (triangularWeights p (n+1)).p) :
    let w := p.orbitWeights l K
    PrefixBlockBounds p right K n stop (fun i => w.b i/p.lossFactor) w.p w.z w.h := by
  intro w
  have rowBound (i : ℕ) (hi : i ∈ Finset.Ico n stop) :=
    triangular_orbit_zero_block p l K (n+1) i params cell (by omega)
      (by have := (Finset.mem_Ico.mp hi).1; omega)
      ((Finset.mem_Ico.mp hi).2.trans_le hstop) ((Finset.mem_Ico.mp hi).2.trans_le hstopK) hw hb hp
  have hb0 : (0 : ℝ) < ((n+1 : ℕ) : ℝ) * ((triangularWeights p (n+1)).beta : ℝ) := by
    exact mul_pos (by positivity) (by exact_mod_cast hb)
  have hp0 : (0 : ℝ) < ((n+1 : ℕ) : ℝ) * ((triangularWeights p (n+1)).p : ℝ) := by
    exact mul_pos (by positivity) (by exact_mod_cast hp)
  refine ⟨fun i hi => hb0.trans_le (rowBound i hi).2.1,
    fun i hi => hp0.trans_le (rowBound i hi).2.2, ?_, ?_, fun i hi => (rowBound i hi).1, ?_⟩
  · intro i hi
    push_cast
    simpa only [Nat.cast_add, Nat.cast_one] using (rowBound i hi).2.1
  · intro i hi
    push_cast
    simpa only [Nat.cast_add, Nat.cast_one] using (rowBound i hi).2.2
  · intro i hi
    have hlo : (0 : ℝ) < (p.lo : ℝ) := by exact_mod_cast params.lo
    have hl : 0 < l := hlo.trans_le cell.1
    have hiK : i+1 ≤ K := (Finset.mem_Ico.mp hi).2.trans_le hstopK
    have hindex : (n+1 : ℝ) ≤ (i+1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Finset.mem_Ico.mp hi).1
    have htime : ((i+1 : ℕ) : ℝ)*(p.lo : ℝ) ≤ (right : ℝ) :=
      (mul_le_mul (by exact_mod_cast hiK) cell.1 hlo.le (Nat.cast_nonneg _)).trans hR
    push_cast at htime
    have hR0 : (0 : ℝ) ≤ (right : ℝ) := (mul_nonneg (Nat.cast_nonneg K) hl.le).trans hR
    have hden0 : 0 ≤ (gridRightDen p right (i+1) : ℝ) := by
      simp only [gridRightDen]
      push_cast
      linarith
    have hdenle : (gridRightDen p right (i+1) : ℝ) ≤ (gridRightDen p right (n+1) : ℝ) := by
      simp only [gridRightDen]
      push_cast
      linarith [mul_le_mul_of_nonneg_right hindex hlo.le]
    exact (sq_le_sq₀ hden0 (hden0.trans hdenle)).mpr hdenle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem finite_band_rate (C : CanonicalDrs H) (K : ℕ) (p : TriangularInput) (right bound : ℚ)
    (hcap : C.r ≤ 2*Real.sqrt 2-1) (hK0 : 0 < K)
    (params : TriangularParameters p) (hrho : p.r = 64/35) (hright : p.right = some right)
    (cell : p.Contains C.lam ((K : ℝ)*C.lam))
    (checked : checkTriangularLe p bound = true) (hbound : (bound : ℝ) ≤ p.lossFactor) :
    4*(1+(K : ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  let w := p.orbitWeights C.lam K
  let κ := smallKappa w.T C.r
  have hr : C.r ≤ (p.r : ℝ) := by
    rw [hrho]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hR := cell.2.2.2 right hright
  have hKlast : K ≤ p.last := by
    unfold TriangularInput.last
    rw [hright]
    apply Nat.le_floor
    apply (le_div_iff₀ params.lo).mpr
    have h := (mul_le_mul_of_nonneg_left cell.1 (Nat.cast_nonneg K)).trans hR
    exact_mod_cast h
  have hT : 0 < w.T := mul_pos (by exact_mod_cast hK0 : (0 : ℝ) < K) C.hlam
  have hκ : 0 < κ := by
    have h := smallKappa_lower hT.le C.hr.le hcap
    by_contra! hnon
    linarith only [h, hT, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5*(2+w.T) by positivity) hnon]
  have hkap : (kappa (max p.left p.lo) p.r : ℝ) ≤ κ := by
    rw [kappa_cast]
    push_cast
    have hu : 0 ≤ max (p.left : ℝ) (p.lo : ℝ) :=
      (show 0 ≤ (p.lo : ℝ) by exact_mod_cast params.lo.le).trans (le_max_right _ _)
    have htime : max (p.left : ℝ) (p.lo : ℝ) ≤ w.T := by
      refine max_le cell.2.2.1 (cell.1.trans ?_)
      change C.lam ≤ (K : ℝ)*C.lam
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ K by exact_mod_cast hK0) C.hlam.le
    exact (smallKappa_mono_time hu htime (r := (p.r : ℝ))
      (Or.inr (by rw [hrho]; norm_num))).trans
      (smallKappa_antitone_parameter hT.le C.hr.le hr)
  have hsingle (i : ℕ) (hi : i < K)
      (hb : 0 < (triangularWeights p (i+1)).beta) (hp : 0 < (triangularWeights p (i+1)).p) :=
    triangular_orbit_prefix_step p C.lam K i right params cell hR hi
      (triangularStop_bounds p (i+1) (hi.trans_le hKlast)).1 hb hp
  have hblock (n : ℕ) (hn : n < K)
      (hb : 0 < (triangularWeights p (n+1)).beta) (hp : 0 < (triangularWeights p (n+1)).p)
      (hw : (triangularWeights p (n+1)).w = 0) (stop : ℕ) (hns : n < stop)
      (hsK : stop ≤ K) (hs : stop ≤ (triangularWeights p (n+1)).stop) :=
    triangular_orbit_block p C.lam K n stop right params cell hR hns hsK hs hw hb hp
  obtain ⟨hb,hp,diag,hdiag,hbudget⟩ := finiteBandCertificate_budget p right bound K
    (fun i => w.b i/p.lossFactor) w.p w.z w.h κ hK0 hKlast hright params.tau hsingle hblock hkap checked
  apply small_rate_of_budget C w κ rfl hr (by change 0 ≤ (p.c : ℝ); exact_mod_cast params.c)
    (by change (p.c : ℝ) < 4; exact_mod_cast params.c4)
    (by change 0 < (p.tau : ℝ); exact_mod_cast params.tau) le_rfl
  exact SmallWeights.valid_of_rescaled w hκ p.lossFactor_pos hb hp hdiag (hbudget.trans hbound)

theorem none_band_rate (C : CanonicalDrs H) (K : ℕ) (p : TriangularInput) (bound : ℚ)
    (hcap : C.r ≤ 2*Real.sqrt 2-1) (hK0 : 0 < K)
    (params : TriangularParameters p) (hrho : p.r = 64/35) (hright : p.right = none)
    (hhi : p.hi ≤ 1) (cell : p.Contains C.lam ((K : ℝ)*C.lam))
    (checked : checkTriangularLe p bound = true) (hbound : (bound : ℝ) ≤ p.lossFactor) :
    4*(1+(K : ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  let w := p.orbitWeights C.lam K
  let κ := smallKappa w.T C.r
  let right : ℚ := (⌈(K : ℝ)*C.lam⌉ : ℤ)
  have hR : (K : ℝ)*C.lam ≤ (right : ℝ) := by
    dsimp only [right]
    push_cast
    exact Int.le_ceil _
  have hr : C.r ≤ (p.r : ℝ) := by
    rw [hrho]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlohi : p.lo ≤ p.hi := by exact_mod_cast cell.1.trans cell.2.1
  have hlast : 0 < p.last := by
    unfold TriangularInput.last
    rw [hright]
    apply Nat.le_floor
    apply (le_div_iff₀ params.lo).mpr
    have hlo1 := hlohi.trans hhi
    norm_num
    linarith
  have hT : 0 < w.T := mul_pos (by exact_mod_cast hK0 : (0 : ℝ) < K) C.hlam
  have hκ : 0 < κ := by
    have h := smallKappa_lower hT.le C.hr.le hcap
    by_contra! hnon
    linarith only [h, hT, mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5*(2+w.T) by positivity) hnon]
  have hkap : (kappa (max p.left p.lo) p.r : ℝ) ≤ κ := by
    rw [kappa_cast]
    push_cast
    have hu : 0 ≤ max (p.left : ℝ) (p.lo : ℝ) :=
      (show 0 ≤ (p.lo : ℝ) by exact_mod_cast params.lo.le).trans (le_max_right _ _)
    have htime : max (p.left : ℝ) (p.lo : ℝ) ≤ w.T := by
      refine max_le cell.2.2.1 (cell.1.trans ?_)
      change C.lam ≤ (K : ℝ)*C.lam
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ K by exact_mod_cast hK0) C.hlam.le
    exact (smallKappa_mono_time hu htime (r := (p.r : ℝ))
      (Or.inr (by rw [hrho]; norm_num))).trans
      (smallKappa_antitone_parameter hT.le C.hr.le hr)
  have hsingle (i : ℕ) (hi : i < K) (hil : i < p.last)
      (hb : 0 < (triangularWeights p (i+1)).beta) (hp : 0 < (triangularWeights p (i+1)).p) :=
    triangular_orbit_prefix_step p C.lam K i right params cell hR hi
      (triangularStop_bounds p (i+1) hil).1 hb hp
  have hblock (n : ℕ) (_hn : n < K) (_hnl : n < p.last)
      (hb : 0 < (triangularWeights p (n+1)).beta) (hp : 0 < (triangularWeights p (n+1)).p)
      (hw : (triangularWeights p (n+1)).w = 0) (stop : ℕ) (hns : n < stop)
      (hsK : stop ≤ K) (hs : stop ≤ (triangularWeights p (n+1)).stop) :=
    triangular_orbit_block p C.lam K n stop right params cell hR hns hsK hs hw hb hp
  have htail (ht : triangularTailValid p) (i : ℕ) (hil : p.last ≤ i) (_hi : i < K) :=
    triangular_orbit_tail p C.lam K i params cell ht hhi hil
  obtain ⟨hb,hp,diag,hdiag,hbudget⟩ := noneBandCertificate_budget p right bound K
    (fun i => w.b i/p.lossFactor) w.p w.z w.h κ hright params.lo params.r params.tau hlast
    hsingle hblock htail hkap checked
  apply small_rate_of_budget C w κ rfl hr (by change 0 ≤ (p.c : ℝ); exact_mod_cast params.c)
    (by change (p.c : ℝ) < 4; exact_mod_cast params.c4)
    (by change 0 < (p.tau : ℝ); exact_mod_cast params.tau) le_rfl
  exact SmallWeights.valid_of_rescaled w hκ p.lossFactor_pos hb hp hdiag (hbudget.trans hbound)

theorem band_cell_rate (C : CanonicalDrs H) (K : ℕ) (p : TriangularInput) (bound : ℚ)
    (hcap : C.r ≤ 2*Real.sqrt 2-1) (hK0 : 0 < K)
    (params : TriangularParameters p) (hrho : p.r = 64/35) (hhi : p.hi ≤ 1)
    (cell : p.Contains C.lam ((K : ℝ)*C.lam))
    (checked : checkTriangularLe p bound = true) (hbound : (bound : ℝ) ≤ p.lossFactor) :
    4*(1+(K : ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  cases hr : p.right with
  | none => exact none_band_rate C K p bound hcap hK0 params hrho hr hhi cell checked hbound
  | some right => exact finite_band_rate C K p right bound hcap hK0 params hrho hr cell checked hbound

end DrsConjecture.SmallNumerics
