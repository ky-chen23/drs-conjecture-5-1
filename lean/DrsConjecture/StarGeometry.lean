import DrsConjecture.StarSchur

namespace DrsConjecture.SmallStarAnalytic

noncomputable section

structure Band (k : ℕ) where
  l : ℝ
  hk : 8 ≤ k
  hl : 0 < l
  hl3 : l ≤ 1/3
  start : 3 ≤ ((k:ℝ)+1)*l
  prev : (k:ℝ)*l ≤ 3

namespace Band
variable {k : ℕ} (B : Band k)

def x (_B : Band k) : ℝ := 1/k
def t := (((k:ℝ)+1)*B.l-3)/(3*B.x)
def w (i : Fin k) := position B.x i
def m (_B : Band k) (i : Fin k) : ℝ := k-(i:ℝ)
def C := (k:ℝ)*D B.x B.t/rho
def A := (k:ℝ)*scaledPivot B.x B.t
def g := 1+U B.x/V B.x B.t
def b (i : Fin k) := 2*(B.g-B.w i)/B.w i
def p' (i : Fin k) := p B.x B.t (B.w i)
def v (i : Fin k) := witness (B.w i)

include B in
theorem kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by have := B.hk; omega)
theorem xpos : 0 < B.x := by unfold x; exact one_div_pos.mpr B.kpos
theorem xk : B.x*(k:ℝ) = 1 := by unfold x; field_simp [B.kpos.ne']
theorem mpos (i : Fin k) : 0 < B.m i := sub_pos.mpr (by exact_mod_cast i.isLt)
theorem wx (i : Fin k) : B.w i = B.m i*B.x := by
  unfold w position m
  linarith only [B.xk]
theorem wrange (i : Fin k) : B.x ≤ B.w i ∧ B.w i ≤ 1 := by
  have h : (i:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
  constructor
  · rw [B.wx]; unfold m
    nlinarith only [mul_le_mul_of_nonneg_right h B.xpos.le]
  · unfold w position; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) B.xpos.le]
theorem vpos (i : Fin k) : 0 < B.v i :=
  witness_pos (B.xpos.trans_le (B.wrange i).1) (B.wrange i).2

theorem parameters : (∀ w, B.x ≤ w → w ≤ 1 → 0 < rowAction B.x w B.t) ∧
    0 < delta B.x B.t ∧ 0 < pivot B.x B.t ∧ 0 < offGap B.x B.t ∧
    (k:ℝ)*B.l = V B.x B.t/U B.x :=
  star_parameter_signs B.hk B.hl B.hl3 B.start B.prev
theorem delta_pos : 0 < delta B.x B.t := B.parameters.2.1
theorem pivot_pos : 0 < pivot B.x B.t := B.parameters.2.2.1
theorem U_pos : 0 < U B.x := by unfold U; have := B.xpos; positivity
theorem V_pos : 0 < V B.x B.t := by
  have h : (k:ℝ)*B.l = V B.x B.t/U B.x := B.parameters.2.2.2.2
  rw [eq_div_iff B.U_pos.ne'] at h
  rw [← h]; exact mul_pos (mul_pos B.kpos B.hl) B.U_pos
theorem D_pos : 0 < D B.x B.t := div_pos B.delta_pos B.V_pos
theorem C_pos : 0 < B.C := div_pos (mul_pos B.kpos B.D_pos) (by norm_num [rho])
theorem a_pos : 0 < scaledPivot B.x B.t :=
  div_pos B.pivot_pos (mul_pos (by norm_num [rho]) B.delta_pos)
theorem A_pos : 0 < B.A := mul_pos B.kpos B.a_pos
theorem L_eq : (k:ℝ)*B.l = V B.x B.t/U B.x := B.parameters.2.2.2.2

theorem l_eq : B.l = B.x*(V B.x B.t/U B.x) := by
  rw [← B.L_eq, ← mul_assoc, B.xk, one_mul]

theorem C_eq : B.C = (k:ℝ)/rho-1/B.l := by
  have h := B.L_eq
  rw [eq_div_iff B.U_pos.ne'] at h
  unfold C D delta
  rw [← h]
  field_simp [B.kpos.ne', B.hl.ne', B.U_pos.ne', show rho ≠ 0 by norm_num [rho]]

theorem A_eq : B.A = (2*(k:ℝ)-1)/rho - (k:ℝ)*(k+1)/(4*B.C*rho^2) := by
  unfold A scaledPivot pivot C D
  have hd := B.delta_pos
  have hv := B.V_pos
  generalize delta B.x B.t = d at hd ⊢
  generalize V B.x B.t = v at hv ⊢
  unfold x
  field_simp [B.kpos.ne', hd.ne', hv.ne', show rho ≠ 0 by norm_num [rho]]

theorem b_eq (i : Fin k) : B.b i = 2*((i:ℝ)+1/B.l)/B.m i := by
  have hw := B.xpos.trans_le (B.wrange i).1
  unfold b g
  rw [show U B.x/V B.x B.t = 1/((k:ℝ)*B.l) by rw [B.L_eq]; field_simp]
  rw [B.wx]
  unfold x m
  have hm := B.mpos i
  unfold m at hm
  field_simp [B.kpos.ne', B.hl.ne', hm.ne']
  ring

theorem p_eq (i : Fin k) : B.p' i = 1-((i:ℝ)+1)/(2*B.C*rho) := by
  unfold p' p w position C
  have hd := B.D_pos
  rw [show B.x=1/k from rfl]
  field_simp [B.kpos.ne', show D (1/k) B.t ≠ 0 from hd.ne', show rho ≠ 0 by norm_num [rho]]
  ring

theorem off_neg (i j : Fin k) (hij : i ≠ j) :
    schur B.l B.C B.A B.m B.b B.p' i j < 0 := by
  wlog hij' : i < j generalizing i j
  · rw [schur_symm]
    exact this j i (Ne.symm hij) (lt_of_le_of_ne (le_of_not_gt hij') (Ne.symm hij))
  have hx8 : B.x ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast B.hk)
  have hvU : V B.x B.t ≤ 3*U B.x := by
    have h := B.L_eq
    rw [eq_div_iff B.U_pos.ne'] at h
    rw [← h]
    exact mul_le_mul_of_nonneg_right B.prev B.U_pos.le
  have hVL : (8/3)*U B.x ≤ V B.x B.t := by
    have h := B.L_eq
    rw [eq_div_iff B.U_pos.ne'] at h
    rw [← h]
    apply mul_le_mul_of_nonneg_right _ B.U_pos.le
    linarith only [B.start, B.hl3]
  have hhalf : D B.x B.t ≤ 1/2 := by
    unfold D delta
    apply (div_le_iff₀ B.V_pos).mpr
    unfold rho
    nlinarith only [hvU, B.U_pos]
  have hdlo : 1/8 ≤ D B.x B.t := by
    unfold D delta
    apply (le_div_iff₀ B.V_pos).mpr
    unfold rho
    nlinarith only [hVL, B.U_pos]
  have hp (u : Fin k) : 1-1/(2*D B.x B.t) ≤ B.p' u ∧
      B.p' u ≤ 1-B.x/(2*D B.x B.t) := by
    unfold p' p
    constructor <;> apply sub_le_sub_left <;> apply div_le_div_of_nonneg_right _ (by have := B.D_pos; positivity)
    · linarith [(B.wrange u).1]
    · linarith [(B.wrange u).2]
  have hgap : (1-B.x/(2*D B.x B.t))*(1/(2*D B.x B.t)-1) < scaledPivot B.x B.t := by
    have ho : 0 < offGap B.x B.t := B.parameters.2.2.2.1
    unfold offGap at ho
    apply sub_pos.mp
    have eq : scaledPivot B.x B.t - (1-B.x/(2*D B.x B.t))*(1/(2*D B.x B.t)-1) =
        offGap B.x B.t/(4*rho*(delta B.x B.t)^2) := by
      unfold scaledPivot D offGap
      field_simp [B.V_pos.ne', B.delta_pos.ne', show rho ≠ 0 by norm_num [rho]]
      ring
    rw [eq]
    exact div_pos (B.parameters.2.2.2.1) (mul_pos (by norm_num [rho]) (sq_pos_of_pos B.delta_pos))
  have hentry (s r : Fin k) : 0 ≤ suffixEntry s r := by unfold suffixEntry; split <;> norm_num
  have hh : 0 ≤ ∑ s, 1/(2*B.C*B.m s)*(suffixEntry s i*suffixEntry s j) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (one_div_nonneg.mpr
      (mul_nonneg (mul_nonneg (by norm_num) B.C_pos.le) (B.mpos s).le))
      (mul_nonneg (hentry s i) (hentry s j))
  have h := off_diagonal_neg B.kpos B.hl.le (B.mpos i)
    (show B.m i ≤ k by unfold m; have := Nat.cast_nonneg (α := ℝ) i.val; linarith)
    (Nat.cast_nonneg (α := ℝ) i.val) B.a_pos hh B.D_pos hhalf
    (show B.x ≤ 2*D B.x B.t by linarith) (hp i) (hp j) hgap
  unfold schur
  simp only [if_neg hij, show suffixEntry i j=1 by simp [suffixEntry, hij'.le],
    show suffixEntry j i=0 by simp [suffixEntry, not_le.mpr hij'], mul_one, mul_zero, add_zero]
  rw [B.b_eq, show B.A = (k:ℝ)*scaledPivot B.x B.t from rfl]
  convert h using 1
  field_simp [B.hl.ne']
  ring

end Band
end
end DrsConjecture.SmallStarAnalytic
