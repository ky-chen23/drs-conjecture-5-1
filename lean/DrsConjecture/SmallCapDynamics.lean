import DrsConjecture.SmallGroupedDynamics
import DrsConjecture.SmallBudgetTail

namespace DrsConjecture.SmallNumerics

open Finset

/-- The unbounded-time cells need only the cap envelope, not Zright. -/
structure CapMajorizes (p : TriangularInput) (K : ℕ) (b q z h : ℕ → ℝ)
    (n : ℕ) (st : TriangularState) : Prop where
  j_eq : st.j = n+1
  n_le : n ≤ K
  diag_nonneg : 0 ≤ st.diag
  b_pos : ∀ i < n, 0 < b i
  p_pos : ∀ i < n, 0 < q i
  diag : ∀ i < n, z i/b i ≤ (st.diag : ℝ)
  zbound : prefixZ b z n ≤ (st.z : ℝ)
  sb : prefixSB b z n ≤ (st.sb : ℝ)
  sd : prefixSD b q z h n ≤ (st.sd : ℝ)
  cap : ∀ m, n ≤ m → m < K → h m^2*prefixZ b z n ≤ (st.cap : ℝ)

theorem capMajorizes_initial (p : TriangularInput) (K : ℕ) (b q z h : ℕ → ℝ) :
    CapMajorizes p K b q z h 0 triangularInitial := by
  constructor <;> simp [triangularInitial]

theorem capMajorizes_mono (p : TriangularInput) (K n : ℕ) (b q z h : ℕ → ℝ)
    (st out : TriangularState) (hm : CapMajorizes p K b q z h n st)
    (hle : TriangularStateLE st out) : CapMajorizes p K b q z h n {out with j := n+1} := by
  refine ⟨rfl, hm.n_le, hm.diag_nonneg.trans hle.diag, hm.b_pos, hm.p_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact (hm.diag i hi).trans (by exact_mod_cast hle.diag)
  · exact hm.zbound.trans (by exact_mod_cast hle.z)
  · exact hm.sb.trans (by exact_mod_cast hle.sb)
  · exact hm.sd.trans (by exact_mod_cast hle.sd)
  · intro m hnm hmK; exact (hm.cap m hnm hmK).trans (by exact_mod_cast hle.cap)

theorem capMajorizes_to_prefix (p : TriangularInput) (K : ℕ) (b q z h : ℕ → ℝ)
    (st : TriangularState) (hm : CapMajorizes p K b q z h K st) :
    PrefixMajorizes p 0 K b q z h K st := by
  refine ⟨hm.j_eq, hm.n_le, hm.diag_nonneg, hm.b_pos, hm.p_pos, hm.diag,
    hm.zbound, hm.sb, hm.sd, hm.cap, ?_⟩
  intro m hmK hKm
  omega

theorem capMajorizes_step (p : TriangularInput) (right : ℚ) (K n : ℕ)
    (b q z h : ℕ → ℝ) (st : TriangularState)
    (hs : CapMajorizes p K b q z h n st) (hn : n < K) (hr : p.right = none)
    (hstop : (triangularWeights p (n+1)).stop = n+1)
    (hb : 0 < (triangularWeights p (n+1)).beta)
    (hp : 0 < (triangularWeights p (n+1)).p)
    (hl : PrefixStepBounds p right K b q z h n) :
    CapMajorizes p K b q z h (n+1) (triangularNext p st (triangularWeights p (n+1))) := by
  let w := triangularWeights p (n+1)
  let out := triangularNext p st w
  change CapMajorizes p K b q z h (n+1) out
  have hstop' : w.stop = st.j := hstop.trans hs.j_eq.symm
  have hdenb : (0 : ℝ) < (((n+1 : ℕ) : ℚ)*w.beta : ℚ) := by
    exact_mod_cast mul_pos (by positivity : (0 : ℚ) < (n+1 : ℕ)) hb
  have hdenp : (0 : ℝ) < (((n+1 : ℕ) : ℚ)*w.p : ℚ) := by
    exact_mod_cast mul_pos (by positivity : (0 : ℚ) < (n+1 : ℕ)) hp
  have hz0 := prefixZ_nonneg b z n hs.b_pos
  have hdiagOld : (st.diag : ℝ) ≤ (out.diag : ℝ) := by exact_mod_cast triangularNext_diag_ge p st w
  have hdiagNew : (gridDiag p w : ℝ) ≤ (out.diag : ℝ) := by
    exact_mod_cast triangularNext_gridDiag_ge p st w hs.diag_nonneg
  have hzNew : (st.z : ℝ) + ((gridAddActive p w (n+1)/w.hmin^2 : ℚ) : ℝ) ≤ (out.z : ℝ) := by
    have hh := triangularNext_z_ge p st w
    rw [hs.j_eq] at hh
    exact_mod_cast hh
  have hcapNew : (st.cap : ℝ) + (gridAddActive p w (n+1) : ℝ) ≤ (out.cap : ℝ) := by
    have hh := triangularNext_cap_ge p st w
    rw [hs.j_eq] at hh
    exact_mod_cast hh
  have hcap (m : ℕ) (hm : n ≤ m) (hmK : m < K) :
      h m^2*prefixZ b z (n+1) ≤ (out.cap : ℝ) := by
    rw [prefixZ_succ, mul_add]
    exact (add_le_add (hs.cap m hm hmK) (hl.cap m hm hmK)).trans hcapNew
  have hsbInc : prefixZ b z n/b n ≤ (st.z : ℝ)/((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ) :=
    (div_le_div_of_nonneg_left hz0 hdenb hl.b_lower).trans
      (div_le_div_of_nonneg_right hs.zbound hdenb.le)
  have hsbNew : (st.sb : ℝ) + (st.z : ℝ)/((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ) ≤ (out.sb : ℝ) := by
    have hh := triangularNext_sb_ge p st w hstop'
    rw [hs.j_eq] at hh
    exact_mod_cast hh
  have hbprev : ∀ i < n+1, 0 < b i := by
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact hs.b_pos i hi
    · exact hl.b_pos
  have hsdInc : h n^2*prefixZ b z (n+1)/q n ≤
      (out.cap : ℝ)/((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ) :=
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (prefixZ_nonneg b z (n+1) hbprev))
      hdenp hl.p_lower).trans (div_le_div_of_nonneg_right (hcap n le_rfl hn) hdenp.le)
  have hsdNew : (st.sd : ℝ) + (out.cap : ℝ)/((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ) ≤ (out.sd : ℝ) := by
    have hout : out.sd = upper (st.sd + out.cap/((st.j : ℚ)*w.p)) := by
      change upper (st.sd + ((w.stop-st.j+1 : ℕ) : ℚ)*
        (match p.right with | none => out.cap | some r => min out.cap (out.zright*(gridRightDen p r st.j)^2)) /
        ((st.j : ℚ)*w.p)) = _
      simp only [hr, hstop', Nat.sub_self, zero_add, Nat.cast_one, one_mul]
    have hh := le_upper (st.sd + out.cap/((st.j : ℚ)*w.p))
    rw [← hout, hs.j_eq] at hh
    exact_mod_cast hh
  refine ⟨?_, hn, hs.diag_nonneg.trans (triangularNext_diag_ge p st w), hbprev, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w.stop+1 = n+1+1; rw [hstop]
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact hs.p_pos i hi
    · exact hl.p_pos
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact (hs.diag i hi).trans hdiagOld
    · exact hl.diag.trans hdiagNew
  · rw [prefixZ_succ]; exact (add_le_add hs.zbound hl.zinc).trans hzNew
  · rw [prefixSB_succ]; exact (add_le_add hs.sb hsbInc).trans hsbNew
  · rw [prefixSD_succ]; exact (add_le_add hs.sd hsdInc).trans hsdNew
  · intro m hm hmK; exact hcap m (Nat.le_trans (Nat.le_succ n) hm) hmK

theorem capMajorizes_zero_block_partial (p : TriangularInput) (right : ℚ) (K n stop : ℕ)
    (b q z h : ℕ → ℝ) (st : TriangularState)
    (hs : CapMajorizes p K b q z h n st) (hn : n < stop) (hstopK : stop ≤ K)
    (hr : p.right = none) (hstop : stop ≤ (triangularWeights p (n+1)).stop)
    (hw0 : (triangularWeights p (n+1)).w = 0)
    (hb : 0 < (triangularWeights p (n+1)).beta) (hp : 0 < (triangularWeights p (n+1)).p)
    (hl : PrefixBlockBounds p right K n stop b q z h) :
    CapMajorizes p K b q z h stop {triangularNext p st (triangularWeights p (n+1)) with j := stop+1} := by
  let w := triangularWeights p (n+1)
  let out := triangularNext p st w
  change CapMajorizes p K b q z h stop {out with j := stop+1}
  have hw : w.w = 0 := hw0
  have hstopW : stop ≤ w.stop := hstop
  have hwidth : stop-n ≤ w.stop-(n+1)+1 := by omega
  have hwidthR : ((stop-n : ℕ) : ℝ) ≤ ((w.stop-(n+1)+1 : ℕ) : ℝ) := by exact_mod_cast hwidth
  have hdiag : out.diag = st.diag := by change (if w.w=0 then _ else _)=_; rw [if_pos hw]
  have hzout : out.z = st.z := by change (if w.w=0 then _ else _)=_; rw [if_pos hw]
  have hcapout : out.cap = st.cap := by change (if w.w=0 then _ else _)=_; rw [if_pos hw]
  have hz : prefixZ b z stop = prefixZ b z n := prefixZ_eq_of_zero b z n stop hn.le hl.z_zero
  have hdenb : (0 : ℝ) < (((n+1 : ℕ) : ℚ)*w.beta : ℚ) := by
    exact_mod_cast mul_pos (by positivity : (0 : ℚ) < (n+1 : ℕ)) hb
  have hdenp : (0 : ℝ) < (((n+1 : ℕ) : ℚ)*w.p : ℚ) := by
    exact_mod_cast mul_pos (by positivity : (0 : ℚ) < (n+1 : ℕ)) hp
  have hz0 := prefixZ_nonneg b z n hs.b_pos
  have hstz0 : (0 : ℝ) ≤ (st.z : ℝ) := hz0.trans hs.zbound
  have hcap0 : (0 : ℝ) ≤ (st.cap : ℝ) :=
    (mul_nonneg (sq_nonneg (h n)) hz0).trans (hs.cap n le_rfl (hn.trans_le hstopK))
  have hsb (i : ℕ) (hi : i ∈ Ico n stop) : prefixZ b z n/b i ≤
      (st.z : ℝ)/((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ) :=
    (div_le_div_of_nonneg_left hz0 hdenb (hl.b_lower i hi)).trans
      (div_le_div_of_nonneg_right hs.zbound hdenb.le)
  have hsbSum : (∑ i ∈ Ico n stop, prefixZ b z n/b i) ≤
      ((stop-n : ℕ) : ℝ)*((st.z : ℝ)/((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ)) :=
    (sum_le_sum hsb).trans_eq (sum_block_const n stop _)
  have hsbOut : (st.sb : ℝ) + ((stop-n : ℕ) : ℝ)*
      ((st.z : ℝ)/((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ)) ≤ (out.sb : ℝ) := by
    have hh := le_upper (st.sb + ((w.stop-st.j+1 : ℕ) : ℚ)*st.z/((st.j : ℚ)*w.beta))
    change _ ≤ out.sb at hh
    rw [hs.j_eq] at hh
    have hfull : (st.sb : ℝ) + ((w.stop-(n+1)+1 : ℕ) : ℝ)*
        ((st.z : ℝ)/((((n+1 : ℕ) : ℚ)*w.beta : ℚ) : ℝ)) ≤ (out.sb : ℝ) := by
      exact_mod_cast (by simpa only [mul_div_assoc] using hh)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hwidthR (div_nonneg hstz0 hdenb.le))).trans hfull
  have hsd (i : ℕ) (hi : i ∈ Ico n stop) : h i^2*prefixZ b z n/q i ≤
      (st.cap : ℝ)/((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ) :=
    (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hz0) hdenp (hl.p_lower i hi)).trans
      (div_le_div_of_nonneg_right (hs.cap i (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.trans_le hstopK)) hdenp.le)
  have hsdSum : (∑ i ∈ Ico n stop, h i^2*prefixZ b z n/q i) ≤
      ((stop-n : ℕ) : ℝ)*((st.cap : ℝ)/((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ)) :=
    (sum_le_sum hsd).trans_eq (sum_block_const n stop _)
  have hsdOut : (st.sd : ℝ) + ((stop-n : ℕ) : ℝ)*
      ((st.cap : ℝ)/((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ)) ≤ (out.sd : ℝ) := by
    have hout : out.sd = upper (st.sd + ((w.stop-st.j+1 : ℕ) : ℚ)*st.cap/((st.j : ℚ)*w.p)) := by
      change upper (st.sd + ((w.stop-st.j+1 : ℕ) : ℚ)*
        (match p.right with | none => out.cap | some r => min out.cap (out.zright*(gridRightDen p r st.j)^2)) /
        ((st.j : ℚ)*w.p)) = _
      rw [hr, hcapout]
    have hh := le_upper (st.sd + ((w.stop-st.j+1 : ℕ) : ℚ)*st.cap/((st.j : ℚ)*w.p))
    rw [← hout, hs.j_eq] at hh
    have hfull : (st.sd : ℝ) + ((w.stop-(n+1)+1 : ℕ) : ℝ)*
        ((st.cap : ℝ)/((((n+1 : ℕ) : ℚ)*w.p : ℚ) : ℝ)) ≤ (out.sd : ℝ) := by
      exact_mod_cast (by simpa only [mul_div_assoc] using hh)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hwidthR (div_nonneg hcap0 hdenp.le))).trans hfull
  refine ⟨rfl, hstopK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

theorem capMajorizes_of_run (p : TriangularInput) (right : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (hr : p.right = none) (htau : 0 < p.tau)
    (hsingle : ∀ i < K, i < p.last → 0 < (triangularWeights p (i+1)).beta →
      0 < (triangularWeights p (i+1)).p → PrefixStepBounds p right K b q z h i)
    (hblock : ∀ n < K, n < p.last → 0 < (triangularWeights p (n+1)).beta →
      0 < (triangularWeights p (n+1)).p → (triangularWeights p (n+1)).w = 0 →
      ∀ stop, n < stop → stop ≤ K → stop ≤ (triangularWeights p (n+1)).stop →
        PrefixBlockBounds p right K n stop b q z h)
    (st out : TriangularState) (hRun : TriangularRunValid p st out) :
    ∀ n, n ≤ p.last → CapMajorizes p K b q z h n st → st.NumeratorNonneg →
      CapMajorizes p K b q z h (min K p.last) {out with j := min K p.last + 1} := by
  induction hRun with
  | done st hd =>
    intro n hnlast hn h0
    have heq : n = p.last := by rw [hn.j_eq] at hd; omega
    have hmin : min K p.last = n := by rw [← heq]; exact min_eq_right hn.n_le
    rw [hmin]
    exact capMajorizes_mono p K n b q z h st st hn (TriangularStateLE.refl st)
  | step st out hactive hb hp htail ih =>
    intro n hnlast hn h0
    have hstepLE := triangularNext_monotone p st (triangularWeights p st.j) h0 hb hp
    have hnext0 := hstepLE.nonneg h0
    by_cases hnK : n = K
    · subst n
      rw [min_eq_left hnlast]
      have htailLE := triangularRun_monotone p _ _ htail hnext0
      exact capMajorizes_mono p K K b q z h st out hn (hstepLE.trans htailLE)
    have hnlt : n < K := lt_of_le_of_ne hn.n_le hnK
    have hjlast : n+1 ≤ p.last := by rw [hn.j_eq] at hactive; omega
    have hstops := triangularStop_bounds p (n+1) hjlast
    rw [hn.j_eq] at hb hp
    by_cases hsingleStop : (triangularWeights p (n+1)).stop = n+1
    · have hm := capMajorizes_step p right K n b q z h st hn hnlt hr hsingleStop hb hp
        (hsingle n hnlt hjlast hb hp)
      apply ih (n+1) hjlast
      · simpa only [hn.j_eq] using hm
      · exact hnext0
    have hgroup : n+1 < (triangularWeights p (n+1)).stop := lt_of_le_of_ne hstops.1 (Ne.symm hsingleStop)
    have hw := triangularWeights_zero_of_group p (n+1) htau hgroup
    let stop := min (triangularWeights p (n+1)).stop K
    have hnstop : n < stop := lt_min (by omega) hnlt
    have hstopK : stop ≤ K := min_le_right _ _
    have hstopW : stop ≤ (triangularWeights p (n+1)).stop := min_le_left _ _
    have hstopLast : stop ≤ p.last := hstopW.trans hstops.2
    have hm := capMajorizes_zero_block_partial p right K n stop b q z h st hn hnstop hstopK hr
      hstopW hw hb hp (hblock n hnlt hjlast hb hp hw stop hnstop hstopK hstopW)
    by_cases hdone : stop = K
    · rw [hdone] at hm hstopLast
      rw [min_eq_left hstopLast]
      have htailLE := triangularRun_monotone p _ _ htail hnext0
      have hle : TriangularStateLE
          {triangularNext p st (triangularWeights p (n+1)) with j := K+1} out := by
        rw [hn.j_eq] at htailLE
        exact ⟨htailLE.diag, htailLE.z, htailLE.cap, htailLE.zright, htailLE.sb, htailLE.sd⟩
      exact capMajorizes_mono p K K b q z h _ out hm hle
    · have hstopEq : stop = (triangularWeights p (n+1)).stop := by
        dsimp only [stop] at hdone ⊢
        by_cases he : (triangularWeights p (n+1)).stop ≤ K
        · exact min_eq_left he
        · exact False.elim (hdone (min_eq_right (le_of_not_ge he)))
      have hrestore : {triangularNext p st (triangularWeights p (n+1)) with j := stop+1} =
          triangularNext p st (triangularWeights p (n+1)) := by rw [hstopEq]; rfl
      rw [hrestore] at hm
      apply ih stop hstopLast
      · simpa only [hn.j_eq] using hm
      · exact hnext0

/-- Add the exact harmonic tail charges used by `triangularTail`. -/
theorem capMajorizes_tail (p : TriangularInput) (K : ℕ) (b q z h : ℕ → ℝ)
    (out : TriangularState) (hr : p.right = none) (hlo : 0 < p.lo) (hrho : 0 < p.r)
    (hdiss : 0 < 2-p.hi-p.r) (hn : 0 < p.last)
    (h0 : out.NumeratorNonneg)
    (hm : CapMajorizes p K b q z h (min K p.last) {out with j := min K p.last+1})
    (htail : ∀ i, p.last ≤ i → i < K →
      z i = 0 ∧ (p.lo : ℝ)/(p.r : ℝ)*(i : ℝ)*((i : ℝ)+1) ≤ b i ∧
        (2-(p.hi : ℝ)-(p.r : ℝ))*(p.lo : ℝ)*((i : ℝ)+1)^2 ≤ q i) :
    CapMajorizes p K b q z h K {triangularTail p out with j := K+1} := by
  have hd1 : (0 : ℝ) < (p.lo : ℝ)/(p.r : ℝ) := by exact_mod_cast div_pos hlo hrho
  have hd2 : (0 : ℝ) < (2-(p.hi : ℝ)-(p.r : ℝ))*(p.lo : ℝ) := by
    exact_mod_cast mul_pos hdiss hlo
  have htailLE : TriangularStateLE out (triangularTail p out) := by
    simp only [triangularTail, hr]
    refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_⟩
    · change out.sb ≤ out.sb + out.z*p.r/(p.lo*(p.last : ℚ))
      apply le_add_of_nonneg_right
      exact div_nonneg (mul_nonneg h0.1 hrho.le) (mul_nonneg hlo.le (Nat.cast_nonneg _))
    · change out.sd ≤ out.sd + out.cap/((2-p.hi-p.r)*p.lo*(p.last : ℚ))
      apply le_add_of_nonneg_right
      exact div_nonneg h0.2.1 (by positivity)
  by_cases hK : K ≤ p.last
  · rw [min_eq_left hK] at hm
    have hh : TriangularStateLE {out with j := K+1} (triangularTail p out) :=
      ⟨htailLE.diag, htailLE.z, htailLE.cap, htailLE.zright, htailLE.sb, htailLE.sd⟩
    exact capMajorizes_mono p K K b q z h _ _ hm hh
  have hlastK : p.last ≤ K := le_of_not_ge hK
  rw [min_eq_right hlastK] at hm
  have hzTail (i : ℕ) (hi : i ∈ Ico p.last K) : z i = 0 :=
    (htail i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2).1
  have hzp : prefixZ b z K = prefixZ b z p.last :=
    prefixZ_eq_of_zero b z p.last K hlastK hzTail
  have hBpos (i : ℕ) (hi : p.last ≤ i) (hiK : i < K) : 0 < b i := by
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hn.trans_le hi
    exact (by positivity : 0 < (p.lo : ℝ)/(p.r : ℝ)*(i : ℝ)*((i : ℝ)+1)).trans_le (htail i hi hiK).2.1
  have hPpos (i : ℕ) (hi : p.last ≤ i) (hiK : i < K) : 0 < q i := by
    exact (by positivity : 0 < (2-(p.hi : ℝ)-(p.r : ℝ))*(p.lo : ℝ)*((i : ℝ)+1)^2).trans_le
      (htail i hi hiK).2.2
  have hsbTail := sum_tail_budget_le p.last K hn hlastK
    (fun _ => prefixZ b z p.last) b (out.z : ℝ) ((p.lo : ℝ)/(p.r : ℝ))
    (by exact_mod_cast h0.1) hd1 (fun _ _ => hm.zbound)
    (fun i hi => (htail i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2).2.1)
  have hsdTail := sum_tail_square_budget_le p.last K hn hlastK
    (fun i => h i^2*prefixZ b z p.last) q (out.cap : ℝ) ((2-(p.hi : ℝ)-(p.r : ℝ))*(p.lo : ℝ))
    (by exact_mod_cast h0.2.1) hd2
    (fun i hi => hm.cap i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
    (fun i hi => (htail i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2).2.2)
  simp only [triangularTail, hr]
  refine ⟨rfl, le_rfl, hm.diag_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hil : i < p.last
    · exact hm.b_pos i hil
    · exact hBpos i (by omega) hi
  · intro i hi
    by_cases hil : i < p.last
    · exact hm.p_pos i hil
    · exact hPpos i (by omega) hi
  · intro i hi
    by_cases hil : i < p.last
    · exact hm.diag i hil
    · rw [(htail i (by omega) hi).1, zero_div]
      exact_mod_cast hm.diag_nonneg
  · simpa only [hzp] using hm.zbound
  · rw [prefixSB_block b z p.last K hlastK hzTail]
    have hbound := add_le_add hm.sb hsbTail
    convert hbound using 1
    push_cast
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · rw [prefixSD_block b q z h p.last K hlastK hzTail]
    have hbound := add_le_add hm.sd hsdTail
    convert hbound using 1
    push_cast
    ring
  · intro m hmK hKm
    omega

theorem noneBandCertificate_budget (p : TriangularInput) (right bound : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (κ : ℝ) (hr : p.right = none)
    (hlo : 0 < p.lo) (hrho : 0 < p.r) (htau : 0 < p.tau) (hlast : 0 < p.last)
    (hsingle : ∀ i < K, i < p.last → 0 < (triangularWeights p (i+1)).beta →
      0 < (triangularWeights p (i+1)).p → PrefixStepBounds p right K b q z h i)
    (hblock : ∀ n < K, n < p.last → 0 < (triangularWeights p (n+1)).beta →
      0 < (triangularWeights p (n+1)).p → (triangularWeights p (n+1)).w = 0 →
      ∀ stop, n < stop → stop ≤ K → stop ≤ (triangularWeights p (n+1)).stop →
        PrefixBlockBounds p right K n stop b q z h)
    (htail : triangularTailValid p → ∀ i, p.last ≤ i → i < K →
      z i = 0 ∧ (p.lo : ℝ)/(p.r : ℝ)*(i : ℝ)*((i : ℝ)+1) ≤ b i ∧
        (2-(p.hi : ℝ)-(p.r : ℝ))*(p.lo : ℝ)*((i : ℝ)+1)^2 ≤ q i)
    (hk : (kappa (max p.left p.lo) p.r : ℝ) ≤ κ)
    (hc : checkTriangularLe p bound = true) :
    (∀ i < K, 0 < b i) ∧ (∀ i < K, 0 < q i) ∧
    ∃ diag : ℝ, (∀ i < K, z i/b i ≤ diag) ∧
      diag + Real.sqrt (smallBudgetSB (fun i : Fin K => b i) (fun i => z i)/2) +
        smallBudgetZ (fun i : Fin K => b i) (fun i => z i)/(4*κ) +
        smallBudgetSD (fun i : Fin K => b i) (fun i => q i) (fun i => z i) (fun i => h i)/4 ≤
          (bound : ℝ) := by
  obtain ⟨value,hv,hb⟩ := checkTriangularLe_sound p bound hc
  rcases triangularBudget_real_sound p value hv with hz | ⟨out,hrun,htr,hkap,_,hbudget⟩
  · omega
  have hinit : triangularInitial.NumeratorNonneg := by norm_num [TriangularState.NumeratorNonneg, triangularInitial]
  have h0 := (triangularRun_monotone p _ _ hrun hinit).nonneg hinit
  have hm := capMajorizes_of_run p right K b q z h hr htau hsingle hblock _ _ hrun 0 (Nat.zero_le _)
    (capMajorizes_initial p K b q z h) hinit
  have hvalid := htr (by simp only [hr, Option.isNone_none])
  have hfull := capMajorizes_tail p K b q z h out hr hlo hrho hvalid.2.2 hlast h0 hm (htail hvalid)
  have hprefix := capMajorizes_to_prefix p K b q z h _ hfull
  refine ⟨hprefix.b_pos, hprefix.p_pos, ((triangularTail p out).diag : ℝ), hprefix.diag, ?_⟩
  have hh := prefixMajorizes_budget_bound p 0 K b q z h
    {triangularTail p out with j := K+1} κ hprefix hkap hk
  have hvalue : (value : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hb
  exact hh.trans (hbudget.trans hvalue)

end DrsConjecture.SmallNumerics
