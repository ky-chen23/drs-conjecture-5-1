import DrsConjecture.SmallTriangular
import DrsConjecture.SmallQuadraticBudget

namespace DrsConjecture.SmallNumerics

open Finset

noncomputable def prefixZ (b z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, z i ^ 2 / b i

noncomputable def prefixSB (b z : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, prefixZ b z i / b i

noncomputable def prefixSD (b p z h : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, h i ^ 2 * prefixZ b z (i+1) / p i

@[simp] theorem prefixZ_zero (b z : ℕ → ℝ) : prefixZ b z 0 = 0 := by simp [prefixZ]
@[simp] theorem prefixSB_zero (b z : ℕ → ℝ) : prefixSB b z 0 = 0 := by simp [prefixSB]
@[simp] theorem prefixSD_zero (b p z h : ℕ → ℝ) : prefixSD b p z h 0 = 0 := by simp [prefixSD]

theorem prefixZ_succ (b z : ℕ → ℝ) (n : ℕ) :
    prefixZ b z (n+1) = prefixZ b z n + z n ^ 2 / b n := by
  simp only [prefixZ, sum_range_succ]

theorem prefixSB_succ (b z : ℕ → ℝ) (n : ℕ) :
    prefixSB b z (n+1) = prefixSB b z n + prefixZ b z n / b n := by
  simp only [prefixSB, sum_range_succ]

theorem prefixSD_succ (b p z h : ℕ → ℝ) (n : ℕ) :
    prefixSD b p z h (n+1) = prefixSD b p z h n + h n ^ 2 * prefixZ b z (n+1) / p n := by
  simp only [prefixSD, sum_range_succ]

theorem prefixZ_nonneg (b z : ℕ → ℝ) (n : ℕ) (hb : ∀ i < n, 0 < b i) :
    0 ≤ prefixZ b z n :=
  sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hb i (mem_range.mp hi)).le

def gridAdd (p : TriangularInput) (w : TriangularWeights) (j : ℕ) : ℚ :=
  w.w ^ 2 * (j : ℚ) * p.hi ^ 2 / w.beta

def gridAddActive (p : TriangularInput) (w : TriangularWeights) (j : ℕ) : ℚ :=
  if w.w = 0 then 0 else gridAdd p w j

def gridRightDen (p : TriangularInput) (right : ℚ) (i : ℕ) : ℚ :=
  2 + 2 * right - (i : ℚ) * p.lo

def gridDiag (p : TriangularInput) (w : TriangularWeights) : ℚ :=
  if w.w = 0 then 0 else w.w * p.hi / (w.hmin * w.beta)

theorem triangularNext_diag_ge (p : TriangularInput) (st : TriangularState) (w : TriangularWeights) :
    st.diag ≤ (triangularNext p st w).diag := by
  change st.diag ≤ if w.w = 0 then st.diag else max st.diag _
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem triangularNext_gridDiag_ge (p : TriangularInput) (st : TriangularState)
    (w : TriangularWeights) (h0 : 0 ≤ st.diag) :
    gridDiag p w ≤ (triangularNext p st w).diag := by
  change (if w.w = 0 then 0 else _) ≤ if w.w = 0 then st.diag else max st.diag _
  split_ifs
  · exact h0
  · exact le_max_right _ _

theorem triangularNext_z_ge (p : TriangularInput) (st : TriangularState) (w : TriangularWeights) :
    st.z + gridAddActive p w st.j / w.hmin ^ 2 ≤ (triangularNext p st w).z := by
  change st.z + (if w.w = 0 then 0 else gridAdd p w st.j) / w.hmin ^ 2 ≤
    if w.w = 0 then st.z else upper (st.z + gridAdd p w st.j / w.hmin ^ 2)
  split_ifs
  · simp
  · exact le_upper _

theorem triangularNext_cap_ge (p : TriangularInput) (st : TriangularState) (w : TriangularWeights) :
    st.cap + gridAddActive p w st.j ≤ (triangularNext p st w).cap := by
  change st.cap + (if w.w = 0 then 0 else gridAdd p w st.j) ≤
    if w.w = 0 then st.cap else upper (st.cap + gridAdd p w st.j)
  split_ifs
  · simp
  · exact le_upper _

theorem triangularNext_zright_ge (p : TriangularInput) (st : TriangularState)
    (w : TriangularWeights) (right : ℚ) (hr : p.right = some right) :
    st.zright + gridAddActive p w st.j / (gridRightDen p right (st.j-1)) ^ 2 ≤
      (triangularNext p st w).zright := by
  unfold triangularNext
  simp only [hr]
  change st.zright + (if w.w = 0 then 0 else gridAdd p w st.j) / (gridRightDen p right (st.j-1)) ^ 2 ≤
    if w.w = 0 then st.zright else upper (st.zright + gridAdd p w st.j /
      (gridRightDen p right (st.j-1)) ^ 2)
  split_ifs
  · simp
  · exact le_upper _

theorem triangularNext_sb_ge (p : TriangularInput) (st : TriangularState)
    (w : TriangularWeights) (hstop : w.stop = st.j) :
    st.sb + st.z / ((st.j : ℚ) * w.beta) ≤ (triangularNext p st w).sb := by
  change _ ≤ upper (st.sb + ((w.stop - st.j + 1 : ℕ) : ℚ) * st.z / ((st.j : ℚ) * w.beta))
  simp only [hstop, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  exact le_upper _

theorem triangularNext_sd_ge (p : TriangularInput) (st : TriangularState)
    (w : TriangularWeights) (right : ℚ) (hr : p.right = some right) (hstop : w.stop = st.j) :
    st.sd + min (triangularNext p st w).cap
        ((triangularNext p st w).zright * (gridRightDen p right st.j)^2) /
        ((st.j : ℚ) * w.p) ≤ (triangularNext p st w).sd := by
  change _ ≤ upper (st.sd + ((w.stop - st.j + 1 : ℕ) : ℚ) *
    (match p.right with
      | none => (triangularNext p st w).cap
      | some right => min (triangularNext p st w).cap
          ((triangularNext p st w).zright * (gridRightDen p right st.j)^2)) /
    ((st.j : ℚ) * w.p))
  simp only [hr, hstop, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  exact le_upper _

/-- Pointwise interface between the real trajectory weights and one checked
arithmetic step. Indices in this structure are zero based. -/
structure PrefixStepBounds (p : TriangularInput) (right : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (i : ℕ) : Prop where
  b_pos : 0 < b i
  p_pos : 0 < q i
  b_lower : (((i+1 : ℕ) : ℚ) * (triangularWeights p (i+1)).beta : ℚ) ≤ b i
  p_lower : (((i+1 : ℕ) : ℚ) * (triangularWeights p (i+1)).p : ℚ) ≤ q i
  diag : z i / b i ≤ (gridDiag p (triangularWeights p (i+1)) : ℝ)
  zinc : z i ^ 2 / b i ≤
    ((gridAddActive p (triangularWeights p (i+1)) (i+1) /
      (triangularWeights p (i+1)).hmin ^ 2 : ℚ) : ℝ)
  cap : ∀ m, i ≤ m → m < K →
    h m ^ 2 * (z i ^ 2 / b i) ≤
      (gridAddActive p (triangularWeights p (i+1)) (i+1) : ℝ)
  right_bound : ∀ m, i ≤ m → m < K →
    h m ^ 2 * (z i ^ 2 / b i) ≤
      ((gridAddActive p (triangularWeights p (i+1)) (i+1) /
        gridRightDen p right i ^ 2 : ℚ) : ℝ) * (gridRightDen p right (m+1) : ℝ)^2

structure PrefixMajorizes (p : TriangularInput) (right : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (n : ℕ) (st : TriangularState) : Prop where
  j_eq : st.j = n+1
  n_le : n ≤ K
  diag_nonneg : 0 ≤ st.diag
  b_pos : ∀ i < n, 0 < b i
  p_pos : ∀ i < n, 0 < q i
  diag : ∀ i < n, z i / b i ≤ (st.diag : ℝ)
  zbound : prefixZ b z n ≤ (st.z : ℝ)
  sb : prefixSB b z n ≤ (st.sb : ℝ)
  sd : prefixSD b q z h n ≤ (st.sd : ℝ)
  cap : ∀ m, n ≤ m → m < K → h m^2 * prefixZ b z n ≤ (st.cap : ℝ)
  right_bound : ∀ m, n ≤ m → m < K →
    h m^2 * prefixZ b z n ≤ (st.zright : ℝ) * (gridRightDen p right (m+1) : ℝ)^2

theorem prefixMajorizes_initial (p : TriangularInput) (right : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) : PrefixMajorizes p right K b q z h 0 triangularInitial := by
  constructor <;> simp [triangularInitial]

theorem prefixMajorizes_step (p : TriangularInput) (right : ℚ) (K n : ℕ)
    (b q z h : ℕ → ℝ) (st : TriangularState)
    (hs : PrefixMajorizes p right K b q z h n st) (hn : n < K)
    (hr : p.right = some right)
    (hstop : (triangularWeights p (n+1)).stop = n+1)
    (hb : 0 < (triangularWeights p (n+1)).beta)
    (hp : 0 < (triangularWeights p (n+1)).p)
    (hl : PrefixStepBounds p right K b q z h n) :
    PrefixMajorizes p right K b q z h (n+1)
      (triangularNext p st (triangularWeights p (n+1))) := by
  let w := triangularWeights p (n+1)
  let out := triangularNext p st w
  have hstop' : w.stop = st.j := hstop.trans hs.j_eq.symm
  have hdenb : (0 : ℝ) < (((n+1 : ℕ) : ℚ) * w.beta : ℚ) := by
    exact_mod_cast mul_pos (by positivity : (0 : ℚ) < (n+1 : ℕ)) hb
  have hdenp : (0 : ℝ) < (((n+1 : ℕ) : ℚ) * w.p : ℚ) := by
    exact_mod_cast mul_pos (by positivity : (0 : ℚ) < (n+1 : ℕ)) hp
  have hz0 := prefixZ_nonneg b z n hs.b_pos
  have hdiagOld : (st.diag : ℝ) ≤ (out.diag : ℝ) := by
    exact_mod_cast triangularNext_diag_ge p st w
  have hdiagNew : (gridDiag p w : ℝ) ≤ (out.diag : ℝ) := by
    exact_mod_cast triangularNext_gridDiag_ge p st w hs.diag_nonneg
  have hzNew : (st.z : ℝ) + ((gridAddActive p w (n+1) / w.hmin^2 : ℚ) : ℝ) ≤
      (out.z : ℝ) := by
    have hh := triangularNext_z_ge p st w
    rw [hs.j_eq] at hh
    exact_mod_cast hh
  have hcapNew : (st.cap : ℝ) + (gridAddActive p w (n+1) : ℝ) ≤ (out.cap : ℝ) := by
    have hh := triangularNext_cap_ge p st w
    rw [hs.j_eq] at hh
    exact_mod_cast hh
  have hrightNew : (st.zright : ℝ) +
      ((gridAddActive p w (n+1) / (gridRightDen p right n)^2 : ℚ) : ℝ) ≤ (out.zright : ℝ) := by
    have hh := triangularNext_zright_ge p st w right hr
    rw [hs.j_eq, Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  have hcap (m : ℕ) (hm : n ≤ m) (hmK : m < K) :
      h m^2 * prefixZ b z (n+1) ≤ (out.cap : ℝ) := by
    rw [prefixZ_succ, mul_add]
    exact (add_le_add (hs.cap m hm hmK) (hl.cap m hm hmK)).trans hcapNew
  have hright (m : ℕ) (hm : n ≤ m) (hmK : m < K) :
      h m^2 * prefixZ b z (n+1) ≤ (out.zright : ℝ) * (gridRightDen p right (m+1) : ℝ)^2 := by
    rw [prefixZ_succ, mul_add]
    calc
      _ ≤ (st.zright : ℝ) * (gridRightDen p right (m+1) : ℝ)^2 +
          ((gridAddActive p w (n+1) / gridRightDen p right n^2 : ℚ) : ℝ) *
            (gridRightDen p right (m+1) : ℝ)^2 :=
        add_le_add (hs.right_bound m hm hmK) (hl.right_bound m hm hmK)
      _ = ((st.zright : ℝ) +
          ((gridAddActive p w (n+1) / gridRightDen p right n^2 : ℚ) : ℝ)) *
            (gridRightDen p right (m+1) : ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrightNew (sq_nonneg _)
  have hsbInc : prefixZ b z n / b n ≤ (st.z : ℝ) /
      ((((n+1 : ℕ) : ℚ) * w.beta : ℚ) : ℝ) :=
    (div_le_div_of_nonneg_left hz0 hdenb hl.b_lower).trans
      (div_le_div_of_nonneg_right hs.zbound hdenb.le)
  have hsbNew : (st.sb : ℝ) + (st.z : ℝ) /
      ((((n+1 : ℕ) : ℚ) * w.beta : ℚ) : ℝ) ≤ (out.sb : ℝ) := by
    have hh := triangularNext_sb_ge p st w hstop'
    rw [hs.j_eq] at hh
    exact_mod_cast hh
  have hbprev : ∀ i < n+1, 0 < b i := by
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact hs.b_pos i hi
    · exact hl.b_pos
  have hnum0 : 0 ≤ h n^2 * prefixZ b z (n+1) :=
    mul_nonneg (sq_nonneg _) (prefixZ_nonneg b z (n+1) hbprev)
  have hsdInc : h n^2 * prefixZ b z (n+1) / q n ≤
      min (out.cap : ℝ) ((out.zright : ℝ) * (gridRightDen p right (n+1) : ℝ)^2) /
        ((((n+1 : ℕ) : ℚ) * w.p : ℚ) : ℝ) :=
    (div_le_div_of_nonneg_left hnum0 hdenp hl.p_lower).trans
      (div_le_div_of_nonneg_right (le_min (hcap n le_rfl hn) (hright n le_rfl hn)) hdenp.le)
  have hsdNew : (st.sd : ℝ) +
      min (out.cap : ℝ) ((out.zright : ℝ) * (gridRightDen p right (n+1) : ℝ)^2) /
        ((((n+1 : ℕ) : ℚ) * w.p : ℚ) : ℝ) ≤ (out.sd : ℝ) := by
    have hh := triangularNext_sd_ge p st w right hr hstop'
    rw [hs.j_eq] at hh
    exact_mod_cast hh
  refine ⟨?_, hn, ?_, hbprev, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w.stop+1 = n+1+1
    rw [hstop]
  · exact hs.diag_nonneg.trans (triangularNext_diag_ge p st w)
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact hs.p_pos i hi
    · exact hl.p_pos
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact (hs.diag i hi).trans hdiagOld
    · exact hl.diag.trans hdiagNew
  · rw [prefixZ_succ]
    exact (add_le_add hs.zbound hl.zinc).trans hzNew
  · rw [prefixSB_succ]
    exact (add_le_add hs.sb hsbInc).trans hsbNew
  · rw [prefixSD_succ]
    exact (add_le_add hs.sd hsdInc).trans hsdNew
  · intro m hm hmK
    exact hcap m (Nat.le_trans (Nat.le_succ n) hm) hmK
  · intro m hm hmK
    exact hright m (Nat.le_trans (Nat.le_succ n) hm) hmK

theorem triangularWeights_stop_small (p : TriangularInput) (j : ℕ)
    (hj : j < 64) (hlast : j ≤ p.last) : (triangularWeights p j).stop = j := by
  change (if ((j-1 : ℕ) : ℚ) * p.lo < p.tau then j else min p.last (max j (65*j/64))) = j
  have hdiv : 65*j/64 = j := by omega
  simp only [hdiv, max_self, min_eq_right hlast, ite_self]

theorem triangularPrefix_last (p : TriangularInput) (K : ℕ) (hK : K < 64)
    (hlo : 0 < p.lo) (horder : p.lo ≤ p.hi) (hratio : p.hi ≤ (65/64) * p.lo)
    (hr : p.right = some ((K : ℚ) * p.hi)) : p.last = K := by
  unfold TriangularInput.last
  rw [hr]
  simp only [Option.getD_some]
  have hhi : 0 ≤ p.hi := hlo.le.trans horder
  apply (Nat.floor_eq_iff (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hhi) hlo.le)).mpr
  constructor
  · apply (le_div_iff₀ hlo).mpr
    exact mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg K)
  · apply (div_lt_iff₀ hlo).mpr
    have hKq : (K : ℚ) < 64 := by exact_mod_cast hK
    have htimes := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg K)
    have hgap := mul_pos (sub_pos.mpr hKq) hlo
    nlinarith

/-- The prefix regime never groups steps: its output index is below 64. -/
theorem prefixMajorizes_of_run (p : TriangularInput) (right : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (hK : K < 64) (hlast : p.last = K)
    (hr : p.right = some right)
    (hlocal : ∀ i < K, 0 < (triangularWeights p (i+1)).beta →
      0 < (triangularWeights p (i+1)).p → PrefixStepBounds p right K b q z h i)
    (st out : TriangularState) (hRun : TriangularRunValid p st out) :
    ∀ n, PrefixMajorizes p right K b q z h n st → PrefixMajorizes p right K b q z h K out := by
  induction hRun with
  | done st hd =>
    intro n hn
    have heq : n = K := by
      have hle := hn.n_le
      rw [hlast, hn.j_eq] at hd
      omega
    simpa only [heq] using hn
  | step st out hactive hb hp htail ih =>
    intro n hn
    have hnk : n < K := by rw [hlast, hn.j_eq] at hactive; omega
    have hstop : (triangularWeights p (n+1)).stop = n+1 :=
      triangularWeights_stop_small p (n+1) (by omega) (by rw [hlast]; omega)
    rw [hn.j_eq] at hb hp
    have hstep := prefixMajorizes_step p right K n b q z h st hn hnk hr hstop hb hp
      (hlocal n hnk hb hp)
    apply ih (n+1)
    simpa only [hn.j_eq] using hstep

theorem prefixMajorizes_checked_run (p : TriangularInput) (right : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (hK : K < 64) (hlast : p.last = K)
    (hr : p.right = some right)
    (hlocal : ∀ i < K, 0 < (triangularWeights p (i+1)).beta →
      0 < (triangularWeights p (i+1)).p → PrefixStepBounds p right K b q z h i)
    (out : TriangularState) (hRun : triangularRun p (p.last+1) triangularInitial = some out) :
    PrefixMajorizes p right K b q z h K out :=
  prefixMajorizes_of_run p right K b q z h hK hlast hr hlocal _ _
    (triangularRun_sound p _ _ _ hRun) 0 (prefixMajorizes_initial p right K b q z h)

theorem sum_fin_prefix (K n : ℕ) (f : ℕ → ℝ) (hn : n ≤ K) :
    (∑ i : Fin K, if (i : ℕ) < n then f i else 0) = ∑ i ∈ range n, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then f i else 0), ← sum_filter]
  have hset : (range K).filter (fun i => i < n) = range n := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [hset]

theorem prefixZ_eq_smallBudgetZ (K : ℕ) (b z : ℕ → ℝ) :
    prefixZ b z K = smallBudgetZ (fun i : Fin K => b i) (fun i => z i) := by
  rw [smallBudgetZ, Fin.sum_univ_eq_sum_range (fun i => z i^2 / b i)]
  rfl

theorem prefixSB_eq_smallBudgetSB (K : ℕ) (b z : ℕ → ℝ) :
    prefixSB b z K = smallBudgetSB (fun i : Fin K => b i) (fun i => z i) := by
  unfold smallBudgetSB
  rw [small_strict_pairs_sum (fun i j : Fin K => z i^2 / (b i*b j)), sum_comm]
  have inner (j : Fin K) :
      (∑ i : Fin K, if i < j then z i ^ 2 / (b i * b j) else 0) = prefixZ b z j / b j := by
    calc
      _ = (∑ i : Fin K, if (i : ℕ) < j then z i ^ 2 / b i else 0) / b j := by
        rw [sum_div]
        apply sum_congr rfl
        intro i _
        simp only [Fin.lt_def]
        split_ifs <;> simp [div_div]
      _ = _ := by rw [sum_fin_prefix K j (fun i => z i^2 / b i) j.isLt.le]; rfl
  simp_rw [inner]
  rw [Fin.sum_univ_eq_sum_range (fun i => prefixZ b z i / b i)]
  rfl

theorem prefixSD_eq_smallBudgetSD (K : ℕ) (b q z h : ℕ → ℝ) :
    prefixSD b q z h K = smallBudgetSD (fun i : Fin K => b i) (fun i => q i)
      (fun i => z i) (fun i => h i) := by
  unfold smallBudgetSD
  rw [small_upper_pairs_sum (fun i j : Fin K => h j^2*z i^2 / (b i*q j)), sum_comm]
  have inner (j : Fin K) :
      (∑ i : Fin K, if i ≤ j then h j ^ 2 * z i ^ 2 / (b i * q j) else 0) =
        h j ^ 2 * prefixZ b z (j+1) / q j := by
    calc
      _ = h j ^ 2 * (∑ i : Fin K, if (i : ℕ) < (j : ℕ)+1 then z i ^ 2 / b i else 0) / q j := by
        rw [mul_sum, sum_div]
        apply sum_congr rfl
        intro i _
        simp only [Fin.le_def, Nat.lt_add_one_iff]
        split_ifs <;> simp [mul_div_assoc, div_div]
      _ = _ := by rw [sum_fin_prefix K (j+1) (fun i => z i^2 / b i) j.isLt]; rfl
  simp_rw [inner]
  rw [Fin.sum_univ_eq_sum_range (fun i => h i^2 * prefixZ b z (i+1) / q i)]
  rfl

theorem prefixMajorizes_budget_bound (p : TriangularInput) (right : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (out : TriangularState) (κ : ℝ)
    (hm : PrefixMajorizes p right K b q z h K out)
    (hk0 : 0 < kappa (max p.left p.lo) p.r)
    (hk : (kappa (max p.left p.lo) p.r : ℝ) ≤ κ) :
    (out.diag : ℝ) + Real.sqrt (smallBudgetSB (fun i : Fin K => b i) (fun i => z i) / 2) +
      smallBudgetZ (fun i : Fin K => b i) (fun i => z i) / (4*κ) +
      smallBudgetSD (fun i : Fin K => b i) (fun i => q i) (fun i => z i) (fun i => h i) / 4 ≤
        triangularRealFinal p out := by
  rw [← prefixZ_eq_smallBudgetZ, ← prefixSB_eq_smallBudgetSB, ← prefixSD_eq_smallBudgetSD]
  have hroot := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hm.sb (by norm_num : (0 : ℝ) ≤ 2))
  have hk0r : (0 : ℝ) < (kappa (max p.left p.lo) p.r : ℝ) := by exact_mod_cast hk0
  have hden : 0 < 4 * (kappa (max p.left p.lo) p.r : ℝ) := by positivity
  have hdenle : 4 * (kappa (max p.left p.lo) p.r : ℝ) ≤ 4*κ := by linarith
  have hz := (div_le_div_of_nonneg_left (prefixZ_nonneg b z K hm.b_pos) hden hdenle).trans
    (div_le_div_of_nonneg_right hm.zbound hden.le)
  have hsd := div_le_div_of_nonneg_right hm.sd (by norm_num : (0 : ℝ) ≤ 4)
  unfold triangularRealFinal
  linarith

/-- Finite-prefix certificate soundness, parameterized only by the local
trajectory weight estimates and the terminal Schur-complement comparison. -/
theorem prefixCertificate_budget (p : TriangularInput) (right bound : ℚ) (K : ℕ)
    (b q z h : ℕ → ℝ) (κ : ℝ) (hK0 : 0 < K) (hK : K < 64)
    (hlast : p.last = K) (hr : p.right = some right)
    (hlocal : ∀ i < K, 0 < (triangularWeights p (i+1)).beta →
      0 < (triangularWeights p (i+1)).p → PrefixStepBounds p right K b q z h i)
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
  · rw [hlast] at hz
    omega
  have hm := prefixMajorizes_of_run p right K b q z h hK hlast hr hlocal _ _ hrun 0
    (prefixMajorizes_initial p right K b q z h)
  refine ⟨hm.b_pos, hm.p_pos, (out.diag : ℝ), hm.diag, ?_⟩
  have hreal : triangularRealFinal p out ≤ (value : ℝ) := by
    simpa only [triangularTail, hr] using hbudget
  have hvalue : (value : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hb
  exact (prefixMajorizes_budget_bound p right K b q z h out κ hm hkap hk).trans
    (hreal.trans hvalue)

end DrsConjecture.SmallNumerics
