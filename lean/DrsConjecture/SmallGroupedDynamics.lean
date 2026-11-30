import DrsConjecture.SmallPrefixDynamics
import DrsConjecture.SmallNumericMonotonicity

namespace DrsConjecture.SmallNumerics

open Finset

theorem prefixZ_eq_of_zero (b z : ℕ → ℝ) (n m : ℕ) (hnm : n ≤ m)
    (hz : ∀ i ∈ Ico n m, z i = 0) : prefixZ b z m = prefixZ b z n := by
  unfold prefixZ
  rw [← sum_range_add_sum_Ico _ hnm]
  have heq : (∑ i ∈ Ico n m, z i^2 / b i) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [hz i hi]
  rw [heq, add_zero]

theorem prefixSB_block (b z : ℕ → ℝ) (n m : ℕ) (hnm : n ≤ m)
    (hz : ∀ i ∈ Ico n m, z i = 0) :
    prefixSB b z m = prefixSB b z n + ∑ i ∈ Ico n m, prefixZ b z n / b i := by
  unfold prefixSB
  rw [← sum_range_add_sum_Ico _ hnm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [prefixZ_eq_of_zero b z n i (mem_Ico.mp hi).1]
  intro j hj
  exact hz j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans (mem_Ico.mp hi).2⟩)

theorem prefixSD_block (b q z h : ℕ → ℝ) (n m : ℕ) (hnm : n ≤ m)
    (hz : ∀ i ∈ Ico n m, z i = 0) :
    prefixSD b q z h m = prefixSD b q z h n +
      ∑ i ∈ Ico n m, h i^2 * prefixZ b z n / q i := by
  unfold prefixSD
  rw [← sum_range_add_sum_Ico _ hnm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [prefixZ_eq_of_zero b z n (i+1) ((mem_Ico.mp hi).1.trans (Nat.le_succ i))]
  intro j hj
  exact hz j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans_le (mem_Ico.mp hi).2⟩)

theorem sum_block_const (n m : ℕ) (a : ℝ) : (∑ _ ∈ Ico n m, a) = ((m-n : ℕ) : ℝ)*a := by
  simp [nsmul_eq_mul]

structure PrefixBlockBounds (p : TriangularInput) (right : ℚ) (K n stop : ℕ)
    (b q z h : ℕ → ℝ) : Prop where
  b_pos : ∀ i ∈ Ico n stop, 0 < b i
  p_pos : ∀ i ∈ Ico n stop, 0 < q i
  b_lower : ∀ i ∈ Ico n stop,
    ((((n+1 : ℕ) : ℚ) * (triangularWeights p (n+1)).beta : ℚ) : ℝ) ≤ b i
  p_lower : ∀ i ∈ Ico n stop,
    ((((n+1 : ℕ) : ℚ) * (triangularWeights p (n+1)).p : ℚ) : ℝ) ≤ q i
  z_zero : ∀ i ∈ Ico n stop, z i = 0
  right_sq : ∀ i ∈ Ico n stop,
    (gridRightDen p right (i+1) : ℝ)^2 ≤ (gridRightDen p right (n+1) : ℝ)^2

/-- Once the taper vanishes, a whole numerical block can be charged to the
same cumulative Z. This is why the logarithmically grouped loop is sound. -/
theorem prefixMajorizes_zero_block_partial (p : TriangularInput) (right : ℚ) (K n stop : ℕ)
    (b q z h : ℕ → ℝ) (st : TriangularState)
    (hs : PrefixMajorizes p right K b q z h n st) (hn : n < stop) (hstopK : stop ≤ K)
    (hr : p.right = some right)
    (hstop : stop ≤ (triangularWeights p (n+1)).stop)
    (hw0 : (triangularWeights p (n+1)).w = 0)
    (hb : 0 < (triangularWeights p (n+1)).beta)
    (hp : 0 < (triangularWeights p (n+1)).p)
    (hzright : 0 ≤ st.zright)
    (hl : PrefixBlockBounds p right K n stop b q z h) :
    PrefixMajorizes p right K b q z h stop
      {triangularNext p st (triangularWeights p (n+1)) with j := stop+1} := by
  let w := triangularWeights p (n+1)
  let out := triangularNext p st w
  change PrefixMajorizes p right K b q z h stop {out with j := stop+1}
  have hw : w.w = 0 := hw0
  have hstopW : stop ≤ w.stop := hstop
  have hwidth : stop-n ≤ w.stop-(n+1)+1 := by omega
  have hwidthR : ((stop-n : ℕ) : ℝ) ≤ ((w.stop-(n+1)+1 : ℕ) : ℝ) := by exact_mod_cast hwidth
  have hdiag : out.diag = st.diag := by change (if w.w = 0 then _ else _) = _; rw [if_pos hw0]
  have hzout : out.z = st.z := by change (if w.w = 0 then _ else _) = _; rw [if_pos hw0]
  have hcapout : out.cap = st.cap := by change (if w.w = 0 then _ else _) = _; rw [if_pos hw0]
  have hrightout : out.zright = st.zright := by
    change (match p.right with
      | none => st.zright
      | some r => if w.w = 0 then st.zright else upper (st.zright +
          gridAdd p w st.j / (gridRightDen p r (st.j-1))^2)) = st.zright
    simp only [hr, hw, if_pos]
  have hz : prefixZ b z stop = prefixZ b z n := prefixZ_eq_of_zero b z n stop hn.le hl.z_zero
  have hdenb : (0 : ℝ) < ((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ) := by
    exact_mod_cast mul_pos (by positivity : (0 : ℚ) < (n+1 : ℕ)) hb
  have hdenp : (0 : ℝ) < ((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ) := by
    exact_mod_cast mul_pos (by positivity : (0 : ℚ) < (n+1 : ℕ)) hp
  have hz0 := prefixZ_nonneg b z n hs.b_pos
  have hstz0 : (0 : ℝ) ≤ (st.z : ℝ) := hz0.trans hs.zbound
  have hsb (i : ℕ) (hi : i ∈ Ico n stop) : prefixZ b z n / b i ≤
      (st.z : ℝ) / ((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ) :=
    (div_le_div_of_nonneg_left hz0 hdenb (hl.b_lower i hi)).trans
      (div_le_div_of_nonneg_right hs.zbound hdenb.le)
  have hsbSum : (∑ i ∈ Ico n stop, prefixZ b z n / b i) ≤
      ((stop-n : ℕ) : ℝ) * ((st.z : ℝ) / ((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ)) := by
    exact (sum_le_sum hsb).trans_eq (sum_block_const n stop _)
  have hsbOut : (st.sb : ℝ) + ((stop-n : ℕ) : ℝ) *
      ((st.z : ℝ) / ((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ)) ≤ (out.sb : ℝ) := by
    have hh := le_upper (st.sb + ((w.stop-st.j+1 : ℕ) : ℚ)*st.z / ((st.j : ℚ)*w.beta))
    change _ ≤ out.sb at hh
    rw [hs.j_eq] at hh
    have hfull : (st.sb : ℝ) + ((w.stop-(n+1)+1 : ℕ) : ℝ) *
        ((st.z : ℝ) / ((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ)) ≤ (out.sb : ℝ) := by
      exact_mod_cast (by simpa only [mul_div_assoc] using hh)
    apply le_trans _ hfull
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hwidthR (div_nonneg hstz0 hdenb.le))
  let ratio : ℝ := min (st.cap : ℝ) ((st.zright : ℝ)*(gridRightDen p right (n+1) : ℝ)^2)
  have hratio (i : ℕ) (hi : i ∈ Ico n stop) : h i^2 * prefixZ b z n ≤ ratio := by
    have hik : i < K := (mem_Ico.mp hi).2.trans_le hstopK
    refine le_min (hs.cap i (mem_Ico.mp hi).1 hik) ?_
    exact (hs.right_bound i (mem_Ico.mp hi).1 hik).trans
      (mul_le_mul_of_nonneg_left (hl.right_sq i hi) (by exact_mod_cast hzright))
  have hsd (i : ℕ) (hi : i ∈ Ico n stop) : h i^2*prefixZ b z n / q i ≤
      ratio / ((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ) :=
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hz0) hdenp (hl.p_lower i hi)).trans
      (div_le_div_of_nonneg_right (hratio i hi) hdenp.le)
  have hsdSum : (∑ i ∈ Ico n stop, h i^2*prefixZ b z n / q i) ≤
      ((stop-n : ℕ) : ℝ) * (ratio / ((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ)) := by
    exact (sum_le_sum hsd).trans_eq (sum_block_const n stop _)
  have hratio0 : 0 ≤ ratio :=
    (mul_nonneg (sq_nonneg (h n)) hz0).trans (hratio n (mem_Ico.mpr ⟨le_rfl, hn⟩))
  have hsdOut : (st.sd : ℝ) + ((stop-n : ℕ) : ℝ) *
      (ratio / ((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ)) ≤ (out.sd : ℝ) := by
    have hh := le_upper (st.sd + ((w.stop-st.j+1 : ℕ) : ℚ)*
      min st.cap (st.zright*(gridRightDen p right st.j)^2) / ((st.j : ℚ)*w.p))
    have hout : out.sd = upper (st.sd + ((w.stop-st.j+1 : ℕ) : ℚ)*
        min st.cap (st.zright*(gridRightDen p right st.j)^2) / ((st.j : ℚ)*w.p)) := by
      change upper (st.sd + ((w.stop-st.j+1 : ℕ) : ℚ)*
        (match p.right with
          | none => out.cap
          | some r => min out.cap (out.zright*(gridRightDen p r st.j)^2)) /
        ((st.j : ℚ)*w.p)) = _
      rw [hr, hcapout, hrightout]
    rw [← hout, hs.j_eq] at hh
    have hfull : (st.sd : ℝ) + ((w.stop-(n+1)+1 : ℕ) : ℝ) *
        (ratio / ((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ)) ≤ (out.sd : ℝ) := by
      dsimp only [ratio]
      exact_mod_cast (by simpa only [mul_div_assoc] using hh)
    apply le_trans _ hfull
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hwidthR (div_nonneg hratio0 hdenp.le))
  refine ⟨?_, hstopK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · simpa only [hdiag] using hs.diag_nonneg
  · intro i hi
    by_cases hin : i < n
    · exact hs.b_pos i hin
    · exact hl.b_pos i (mem_Ico.mpr ⟨by omega, hi⟩)
  · intro i hi
    by_cases hin : i < n
    · exact hs.p_pos i hin
    · exact hl.p_pos i (mem_Ico.mpr ⟨by omega, hi⟩)
  · intro i hi
    rw [hdiag]
    by_cases hin : i < n
    · exact hs.diag i hin
    · rw [hl.z_zero i (mem_Ico.mpr ⟨by omega, hi⟩), zero_div]
      exact_mod_cast hs.diag_nonneg
  · simpa only [hz, hzout] using hs.zbound
  · rw [prefixSB_block b z n stop hn.le hl.z_zero]
    exact (add_le_add hs.sb hsbSum).trans hsbOut
  · rw [prefixSD_block b q z h n stop hn.le hl.z_zero]
    exact (add_le_add hs.sd hsdSum).trans hsdOut
  · intro m hm hmK
    simpa only [hz, hcapout] using hs.cap m (hn.le.trans hm) hmK
  · intro m hm hmK
    simpa only [hz, hrightout] using hs.right_bound m (hn.le.trans hm) hmK

theorem triangularStop_bounds (p : TriangularInput) (j : ℕ) (hj : j ≤ p.last) :
    j ≤ (triangularWeights p j).stop ∧ (triangularWeights p j).stop ≤ p.last := by
  change j ≤ (if ((j-1 : ℕ) : ℚ)*p.lo < p.tau then j else min p.last (max j (65*j/64))) ∧
    (if ((j-1 : ℕ) : ℚ)*p.lo < p.tau then j else min p.last (max j (65*j/64))) ≤ p.last
  split_ifs
  · exact ⟨le_rfl, hj⟩
  · exact ⟨le_min hj (le_max_left _ _), min_le_left _ _⟩

theorem triangularWeights_zero_of_group (p : TriangularInput) (j : ℕ) (htau : 0 < p.tau)
    (hgroup : j < (triangularWeights p j).stop) : (triangularWeights p j).w = 0 := by
  have ht : p.tau ≤ ((j-1 : ℕ) : ℚ)*p.lo := by
    by_contra hn
    have hlt : ((j-1 : ℕ) : ℚ)*p.lo < p.tau := lt_of_not_ge hn
    have hstop : (triangularWeights p j).stop = j := by
      change (if _ then j else _) = j
      rw [if_pos hlt]
    rw [hstop] at hgroup
    omega
  change p.c * max 0 (1 - (((j-1 : ℕ) : ℚ)*p.lo) / p.tau) = 0
  rw [max_eq_left (by have hh := (one_le_div htau).mpr ht; linarith), mul_zero]

/-- Run the finite-right checker past the actual terminal index if necessary.
After the terminal index is reached, monotonicity of the numerical state
preserves the established budget bounds. -/
theorem finiteBandMajorizes_of_run (p : TriangularInput) (right : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (hK : K ≤ p.last) (hr : p.right = some right) (htau : 0 < p.tau)
    (hsingle : ∀ i < K, 0 < (triangularWeights p (i+1)).beta →
      0 < (triangularWeights p (i+1)).p → PrefixStepBounds p right K b q z h i)
    (hblock : ∀ n < K, 0 < (triangularWeights p (n+1)).beta →
      0 < (triangularWeights p (n+1)).p → (triangularWeights p (n+1)).w = 0 →
      ∀ stop, n < stop → stop ≤ K → stop ≤ (triangularWeights p (n+1)).stop →
        PrefixBlockBounds p right K n stop b q z h)
    (st out : TriangularState) (hRun : TriangularRunValid p st out) :
    ∀ n, PrefixMajorizes p right K b q z h n st → st.NumeratorNonneg →
      PrefixMajorizes p right K b q z h K {out with j := K+1} := by
  induction hRun with
  | done st hd =>
    intro n hn h0
    have heq : n = K := by
      have hle := hn.n_le
      rw [hn.j_eq] at hd
      omega
    subst n
    exact prefixMajorizes_mono p right K K b q z h st st hn (TriangularStateLE.refl st)
  | step st out hactive hb hp htail ih =>
    intro n hn h0
    have hstepLE := triangularNext_monotone p st (triangularWeights p st.j) h0 hb hp
    have hnext0 := hstepLE.nonneg h0
    by_cases hnK : n = K
    · subst n
      have htailLE := triangularRun_monotone p _ _ htail hnext0
      exact prefixMajorizes_mono p right K K b q z h st out hn (hstepLE.trans htailLE)
    have hnlt : n < K := lt_of_le_of_ne hn.n_le hnK
    have hjlast : n+1 ≤ p.last := by rw [hn.j_eq] at hactive; omega
    have hstops := triangularStop_bounds p (n+1) hjlast
    rw [hn.j_eq] at hb hp
    by_cases hsingleStop : (triangularWeights p (n+1)).stop = n+1
    · have hm := prefixMajorizes_step p right K n b q z h st hn hnlt hr hsingleStop hb hp
        (hsingle n hnlt hb hp)
      apply ih (n+1)
      · simpa only [hn.j_eq] using hm
      · exact hnext0
    have hgroup : n+1 < (triangularWeights p (n+1)).stop := lt_of_le_of_ne hstops.1 (Ne.symm hsingleStop)
    have hw := triangularWeights_zero_of_group p (n+1) htau hgroup
    let stop := min (triangularWeights p (n+1)).stop K
    have hnstop : n < stop := lt_min (by omega) hnlt
    have hstopK : stop ≤ K := min_le_right _ _
    have hstopW : stop ≤ (triangularWeights p (n+1)).stop := min_le_left _ _
    have hm := prefixMajorizes_zero_block_partial p right K n stop b q z h st hn hnstop hstopK hr
      hstopW hw hb hp h0.2.2 (hblock n hnlt hb hp hw stop hnstop hstopK hstopW)
    by_cases hdone : stop = K
    · rw [hdone] at hm
      have htailLE := triangularRun_monotone p _ _ htail hnext0
      have hle : TriangularStateLE
          {triangularNext p st (triangularWeights p (n+1)) with j := K+1} out := by
        rw [hn.j_eq] at htailLE
        exact ⟨htailLE.diag, htailLE.z, htailLE.cap, htailLE.zright, htailLE.sb, htailLE.sd⟩
      exact prefixMajorizes_mono p right K K b q z h _ out hm hle
    · have hstopEq : stop = (triangularWeights p (n+1)).stop := by
        dsimp only [stop] at hdone ⊢
        by_cases he : (triangularWeights p (n+1)).stop ≤ K
        · exact min_eq_left he
        · exact False.elim (hdone (min_eq_right (le_of_not_ge he)))
      have hrestore : {triangularNext p st (triangularWeights p (n+1)) with j := stop+1} =
          triangularNext p st (triangularWeights p (n+1)) := by
        rw [hstopEq]
        rfl
      rw [hrestore] at hm
      apply ih stop
      · simpa only [hn.j_eq] using hm
      · exact hnext0

theorem finiteBandCertificate_budget (p : TriangularInput) (right bound : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (κ : ℝ) (hK0 : 0 < K) (hK : K ≤ p.last)
    (hr : p.right = some right) (htau : 0 < p.tau)
    (hsingle : ∀ i < K, 0 < (triangularWeights p (i+1)).beta →
      0 < (triangularWeights p (i+1)).p → PrefixStepBounds p right K b q z h i)
    (hblock : ∀ n < K, 0 < (triangularWeights p (n+1)).beta →
      0 < (triangularWeights p (n+1)).p → (triangularWeights p (n+1)).w = 0 →
      ∀ stop, n < stop → stop ≤ K → stop ≤ (triangularWeights p (n+1)).stop →
        PrefixBlockBounds p right K n stop b q z h)
    (hk : (kappa (max p.left p.lo) p.r : ℝ) ≤ κ)
    (hc : checkTriangularLe p bound = true) :
    (∀ i < K, 0 < b i) ∧ (∀ i < K, 0 < q i) ∧
    ∃ diag : ℝ, (∀ i < K, z i / b i ≤ diag) ∧
      diag + Real.sqrt (smallBudgetSB (fun i : Fin K => b i) (fun i => z i) / 2) +
        smallBudgetZ (fun i : Fin K => b i) (fun i => z i) / (4*κ) +
        smallBudgetSD (fun i : Fin K => b i) (fun i => q i) (fun i => z i) (fun i => h i) / 4 ≤
          (bound : ℝ) := by
  obtain ⟨value, hv, hb⟩ := checkTriangularLe_sound p bound hc
  rcases triangularBudget_real_sound p value hv with hz | ⟨out, hrun, _, hkap, _, hbudget⟩
  · omega
  have hm := finiteBandMajorizes_of_run p right K b q z h hK hr htau hsingle hblock _ _ hrun 0
    (prefixMajorizes_initial p right K b q z h)
    (by norm_num [TriangularState.NumeratorNonneg, triangularInitial])
  refine ⟨hm.b_pos, hm.p_pos, (out.diag : ℝ), hm.diag, ?_⟩
  have hreal : triangularRealFinal p out ≤ (value : ℝ) := by
    simpa only [triangularTail, hr] using hbudget
  have hvalue : (value : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hb
  exact (prefixMajorizes_budget_bound p right K b q z h {out with j := K+1} κ hm hkap hk).trans
    (hreal.trans hvalue)

end DrsConjecture.SmallNumerics
