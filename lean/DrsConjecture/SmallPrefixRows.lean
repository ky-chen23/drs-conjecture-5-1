import DrsConjecture.SmallPrefixPolynomials
import DrsConjecture.TriangularRows
import DrsConjecture.SmallRelaxationSchur
import DrsConjecture.SmallRelaxationBudget

namespace DrsConjecture.SmallPrefixRows

noncomputable section
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

private theorem unit_parameter {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ x : ℝ, (0 ≤ x ∧ x ≤ 1) ∧ b*x = a := by
  by_cases h : b = 0
  · refine ⟨0, by norm_num, ?_⟩; linarith
  have hb : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm h)
  exact ⟨a/b, ⟨div_nonneg ha hb.le, (div_le_one hb).mpr hab⟩, by field_simp⟩

theorem rows_pos {l T t : ℝ} (hl : 0 ≤ l) (hl3 : l ≤ 1/3) (hT : l ≤ T)
    (hcap : T+l ≤ 3) (ht : 0 ≤ t) (htT : t ≤ T-l) :
    0 < gradientRow T l t ∧ 0 < displacementRow T l t ∧ 0 < terminalRow T l := by
  obtain ⟨y, hy, he⟩ := unit_parameter (sub_nonneg.mpr hT) (show T-l ≤ 3-2*l by linarith)
  obtain ⟨z, hz, hez⟩ := unit_parameter ht htT
  have hx : 0 ≤ 3*l ∧ 3*l ≤ 1 := by constructor <;> linarith
  have hB := gradientRow_pos_cube (3*l) y z hx hy hz
  have hD := displacementRow_pos_cube (3*l) y z hx hy hz
  have hQ := terminalRow_pos_cube (3*l) y hx hy
  have heT : l+(T-l) = T := by ring
  simpa only [show 3*l/3=l by ring, he, heT, hez] using And.intro hB (And.intro hD hQ)

def theta (T l : ℝ) (i : ℕ) := n T (i*l)/S T
def edge (T l : ℝ) (i : ℕ) := (i*l+l)*theta T l i
def vB (l : ℝ) (i : ℕ) := b (i*l)
def vD (l : ℝ) (i : ℕ) := (i*l+2*l)*d (i*l)
def vQ (K : ℕ) (T : ℝ) := ((K:ℝ)+1)*q T
def kappa (T : ℝ) := 2*T/(5*(2+T))
def diagB (T l : ℝ) (i : ℕ) :=
  ((i:ℝ)+1)*smallBeta l (64/35) (theta T l i) (theta T l i * H T (i*l)) i
def diagD (T l : ℝ) (i : ℕ) := ((i:ℝ)+1)*smallP l (64/35) (theta T l i) i

private theorem prefix_sum (T l : ℝ) (hl : 0 < l) (hS : 0 < S T) (k : ℕ) :
    (∑ j ∈ Finset.range k, edge T l j*vB l j) =
      (k*l)*(k*l+l)*A T l (k*l)/(l*S T) := by
  apply (eq_div_iff (mul_pos hl hS).ne').mpr
  rw [← A_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold edge vB theta
  field_simp [hS.ne']

private theorem suffix_sum (T l : ℝ) (hl : 0 < l) {i K : ℕ} (hi : i ≤ K) :
    (∑ j ∈ Finset.Ico i K, (vB l j + H T (j*l+l)*vD l j)) =
      (I T l (K*l) - I T l (i*l))/l := by
  apply (eq_div_iff hl.ne').mpr
  rw [Finset.sum_Ico_eq_sub _ hi, sub_mul, ← I_sum, ← I_sum]
  simp only [Finset.sum_mul, vB, vD]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem theta_bounds {T t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ T) (hT : T ≤ 3) :
    0 ≤ n T t ∧ n T t < 2*S T := by
  unfold n S
  constructor
  · linarith
  · nlinarith [sq_nonneg T]

private theorem triangular_budget (K : ℕ) (l : ℝ) (hl : 0 < l) (hl3 : l ≤ 1/3)
    (hK : 1 ≤ K) (hcap : ((K:ℝ)+1)*l ≤ 3) (B D : ℕ → H₀) (Q : H₀) :
    let T := (K:ℝ)*l
    (∑ i ∈ Finset.range K, edge T l i * inner ℝ (B i)
        ((∑ j ∈ Finset.Ico i K, (H T (j*l+l) • D j + B j))+Q)) ≤
      (∑ i ∈ Finset.range K, diagB T l i*‖B i‖^2) +
      (∑ i ∈ Finset.range K, diagD T l i*‖D i‖^2) + kappa T*‖Q‖^2 := by
  intro T
  have htime : l ≤ T := by
    dsimp [T]
    simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (K:ℝ) by exact_mod_cast hK) hl.le
  have hT0 : 0 < T := hl.trans_le htime
  have hT3 : T+l ≤ 3 := by dsimp [T]; linarith only [hcap]
  have hS : 0 < S T := by unfold S; positivity
  have times (i : ℕ) (hi : i < K) : 0 ≤ (i:ℝ)*l ∧ (i:ℝ)*l ≤ T-l := by
    refine ⟨by positivity, ?_⟩
    have h : (i:ℝ)+1 ≤ K := by exact_mod_cast hi
    dsimp only [T]; linarith only [mul_le_mul_of_nonneg_right h hl.le]
  have signs (i : ℕ) (hi : i < K) := rows_pos hl.le hl3 htime hT3 (times i hi).1 (times i hi).2
  have weights (i : ℕ) (hi : i < K) := witness_pos (times i hi).1
    (show (i:ℝ)*l ≤ T by linarith [(times i hi).2]) (show T ≤ 3 by linarith)
  have hn (i : ℕ) (hi : i < K) := theta_bounds (times i hi).1
    (show (i:ℝ)*l ≤ T by linarith [(times i hi).2]) (show T ≤ 3 by linarith)
  have hB (i : ℕ) (hi : i < K) :
      edge T l i*((∑ j ∈ Finset.Ico i K, (vB l j+H T (j*l+l)*vD l j))+vQ K T)
      + (∑ j ∈ Finset.range (i+1), edge T l j*vB l j) ≤ 2*diagB T l i*vB l i := by
    rw [suffix_sum T l hl hi.le, prefix_sum T l hl hS, show (K:ℝ)*l = T from rfl]
    have he : (↑K:ℝ)+1 = (T+l)/l := by dsimp [T]; field_simp
    apply sub_nonneg.mp
    convert mul_nonneg (show 0 ≤ ((i:ℝ)+1)/S T by positivity) (signs i hi).1.le using 1
    unfold gradientRow diagB edge theta smallBeta vB vQ
    rw [he]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    field_simp [hS.ne', hl.ne']
    ring
  have hD (i : ℕ) (hi : i < K) :
      H T (i*l+l)*(∑ j ∈ Finset.range (i+1), edge T l j*vB l j) ≤ 2*diagD T l i*vD l i := by
    rw [prefix_sum T l hl hS]
    have hnpos : 0 < 2*S T-n T (i*l) := sub_pos.mpr (hn i hi).2
    have hfactor : 0 ≤ ((i:ℝ)+1)*(i*l+2*l)/(S T*(2*S T-n T (i*l))) := by positivity
    have hdiv : 2-n T (i*l)/S T = (2*S T-n T (i*l))/S T := by field_simp
    apply sub_nonneg.mp
    convert mul_nonneg hfactor (signs i hi).2.1.le using 1
    unfold displacementRow diagD smallP vD theta
    rw [hdiv, div_div_eq_mul_div]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    field_simp [hS.ne', hl.ne', hnpos.ne']
    ring
  have hQ : (∑ j ∈ Finset.range K, edge T l j*vB l j) ≤ 2*kappa T*vQ K T := by
    rw [prefix_sum T l hl hS]
    change T*(T+l)*A T l T/(l*S T) ≤ _
    have he : (↑K:ℝ)+1 = (T+l)/l := by dsimp [T]; field_simp
    have hfactor : 0 ≤ T*(T+l)/(5*(2+T)*S T*l) := by positivity
    apply sub_nonneg.mp
    convert mul_nonneg hfactor (signs 0 (by omega)).2.2.le using 1
    unfold kappa terminalRow vQ
    rw [he]
    field_simp [hS.ne', hl.ne', show (2+T) ≠ 0 by positivity]
    ring
  apply triangular_cross_le K (edge T l) (fun j => H T (j*l+l)) _ _ (vB l) (vD l) (vQ K T) (kappa T)
  · intro i hi
    exact mul_nonneg (by positivity) (div_nonneg (hn i hi).1 hS.le)
  · intro i hi
    unfold H
    linarith [(times i hi).2]
  · exact fun i hi => (weights i hi).1
  · intro i hi; exact mul_pos (by positivity) (weights i hi).2.1
  · exact mul_pos (by positivity) (weights 0 (by omega)).2.2
  · exact hB
  · exact hD
  · exact hQ

/-- Before the first crossing of 3, the three row inequalities absorb the
cross terms of the weighted energy and the negative terminal anchor. -/
theorem bound (C : CanonicalDrs H₀) (hr : C.r ≤ 2*Real.sqrt 2-1) (hl : C.lam ≤ 1/3)
    (K : ℕ) (hK : 1 ≤ K) (hcap : ((K:ℝ)+1)*C.lam ≤ 3) :
    4*(1+(K:ℝ)*C.lam)*(C.f (C.y K)+C.g (C.y K)) ≤ ‖C.w 0‖^2 := by
  let l := C.lam
  let T := (K:ℝ)*l
  have hpos : 0 < l := C.hlam
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hpos.le
  have hT3 : T ≤ 3 := by dsimp [T, l]; nlinarith only [hcap, C.hlam]
  have hS : 0 < S T := by unfold S; positivity
  have hi (i : ℕ) (h : i ≤ K) : (i:ℝ)*l ≤ T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hpos.le
  have hn (i : ℕ) (h : i ≤ K) := theta_bounds
    (mul_nonneg (Nat.cast_nonneg i) hpos.le) (hi i h) hT3
  have h0 (i : ℕ) (h : i ≤ K) := div_nonneg (hn i h).1 hS.le
  have h2 (i : ℕ) (h : i < K) : theta T l i < 2 := (div_lt_iff₀ hS).mpr (hn i h.le).2
  have hdec (i : ℕ) (_ : i < K) : theta T l (i+1) ≤ theta T l i := by
    apply div_le_div_of_nonneg_right _ hS.le
    unfold n
    push_cast
    linarith
  let C' := C.widenSmooth (hr.trans r_star_lt_64_35.le)
  have energy := small_weighted_energy C' K (theta T l) h0 h2 hdec
  have hw (i : ℕ) : smallAnchorWeight l K i = H T (i*l) := by unfold smallAnchorWeight H T; ring
  have he (i : ℕ) : theta T l i * (((i:ℝ)+1)*l) = edge T l i := by unfold edge; ring
  change (∑ i ∈ Finset.range K, (theta T l i * (((i:ℝ)+1)*l) *
      inner ℝ (smallB C i) (smallAnchor C K i) + diagD T l i*‖smallD C i‖^2 +
      ((i:ℝ)+1)*smallBeta l (64/35) (theta T l i) (theta T l i * smallAnchorWeight l K i) i *
      ‖smallB C i‖^2)) ≤ E_pot C 0-E_pot C K at energy
  simp only [he, hw, ← diagB.eq_def, Finset.sum_add_distrib] at energy
  have hcross := triangular_budget K l hpos hl hK hcap (smallB C) (smallD C) (-smallAnchor C K K)
  dsimp only at hcross
  have hanchor (i : ℕ) (h : i < K) :
      (∑ j ∈ Finset.Ico i K, (H T (j*l+l) • smallD C j + smallB C j)) + -smallAnchor C K K =
        -smallAnchor C K i := by
    rw [small_anchor_backwards C h.le, neg_sub]
    have hw' (j : ℕ) : smallAnchorWeight C.lam K (j+1) = H T (j*l+l) := by
      change smallAnchorWeight l K (j+1) = _
      rw [hw]; push_cast; ring_nf
    simp only [hw', sub_eq_add_neg]
  have hsum := Finset.sum_congr (s₁ := Finset.range K) rfl fun i hi =>
    congrArg (fun v => edge T l i * inner ℝ (smallB C i) v) (hanchor i (Finset.mem_range.mp hi))
  dsimp only at hsum
  rw [hsum] at hcross
  simp only [inner_neg_right, mul_neg, Finset.sum_neg_distrib, norm_neg] at hcross
  have ht := small_terminal_energy C K
  dsimp only at ht
  rw [← small_anchor_terminal] at ht
  have hk : kappa T ≤ smallKappa T C.r := by
    apply (div_le_iff₀ (by positivity : 0 < 5*(2+T))).mpr
    simpa only [mul_comm (smallKappa T C.r)] using smallKappa_lower hT C.hr.le hr
  have init : E_pot C 0 ≤ ‖C.w 0‖^2 := by
    simpa only [V_pot, Nat.cast_zero, zero_mul, zero_div, sub_zero] using (V_pot_zero C).le
  change 4*(1+T)*(C.f (C.y K)+C.g (C.y K)) ≤ _
  change smallKappa T C.r * _ ≤ E_pot C K - 4*(1+T)*(C.f (C.y K)+C.g (C.y K)) at ht
  linarith only [energy, hcross, ht, init,
    mul_le_mul_of_nonneg_right hk (sq_nonneg ‖smallAnchor C K K‖)]

end
end DrsConjecture.SmallPrefixRows
