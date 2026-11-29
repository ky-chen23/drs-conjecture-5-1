import DrsConjecture.SmallPrefixDynamics
import DrsConjecture.SmallTriangularLocal
import DrsConjecture.SmallRatio

namespace DrsConjecture.SmallNumerics

noncomputable def TriangularInput.lossFactor (p : TriangularInput) : ℝ :=
  if p.tau ≤ 2 then 1 else 24/25

theorem TriangularInput.lossFactor_pos (p : TriangularInput) : 0 < p.lossFactor := by
  unfold TriangularInput.lossFactor
  split <;> norm_num

/-- Each occupied row of the finite-prefix computation bounds its orbit row,
including its contributions to all later anchor products. -/
theorem triangular_orbit_prefix_step (p : TriangularInput) (l : ℝ) (K i : ℕ) (right : ℚ)
    (params : TriangularParameters p) (cell : p.Contains l ((K:ℝ)*l))
    (hR' : (K:ℝ)*l ≤ (right:ℝ)) (hi : i < K) (hs : i+1 ≤ triangularStop p (i+1))
    (hβq : 0 < (triangularWeights p (i+1)).beta) (hpq : 0 < (triangularWeights p (i+1)).p) :
    let w := p.orbitWeights l K
    PrefixStepBounds p right K (fun i => w.b i/p.lossFactor) w.p w.z w.h i := by
  intro w
  let v := triangularWeights p (i+1)
  let H := smallAnchorWeight l K i
  let n : ℝ := (i:ℝ)+1
  let X := 2+2*((K:ℝ)*l)
  let Y := 2+2*(right:ℝ)
  let b := w.b i/p.lossFactor
  have hn : 0 < n := by dsimp [n]; positivity
  obtain ⟨hm0,hmH,hθ,hθH,hbl,hpl⟩ :=
    triangular_local_coefficients p l K (i+1) i params cell (by omega) le_rfl hs hi
  have hH : 0 < H := hm0.trans_le hmH
  have hβ : 0 < (v.beta:ℝ) := by exact_mod_cast hβq
  have hp : 0 < (v.p:ℝ) := by exact_mod_cast hpq
  have hb : n*(v.beta:ℝ) ≤ b := by
    apply (le_div_iff₀ p.lossFactor_pos).mpr
    change n*p.lossFactor*(v.beta:ℝ) ≤ w.b i at hbl
    linarith only [hbl]
  have hb0 : 0 < b := (mul_pos hn hβ).trans_le hb
  have hq0 : 0 < w.p i := (mul_pos hn hp).trans_le hpl
  obtain ⟨hlo,hhi,_,_⟩ := cell
  have hlo0 : 0 < (p.lo:ℝ) := by exact_mod_cast params.lo
  have hl := hlo0.trans_le hlo
  have hT := mul_nonneg (Nat.cast_nonneg K) hl.le
  have hhi0 := hl.trans_le hhi
  have hW : 0 ≤ (v.w:ℝ) := (mul_nonneg hθ hH.le).trans hθH
  have half := small_local_row_majorant hn hl.le hhi hH hθ hθH hβ hb
  have hz : w.z i / b ≤ (v.w:ℝ)*(p.hi:ℝ)/(H*(v.beta:ℝ)) := half.1
  have hA : (gridAddActive p v (i+1):ℝ) = (v.w:ℝ)^2*n*(p.hi:ℝ)^2/(v.beta:ℝ) := by
    unfold gridAddActive gridAdd
    split_ifs with he
    · simp [he]
    · push_cast; rfl
  have hA0 : 0 ≤ (gridAddActive p v (i+1):ℝ) := by rw [hA]; positivity
  have hz2 : (w.z i)^2 / b ≤ (gridAddActive p v (i+1):ℝ)/H^2 := by
    rw [hA]; exact half.2
  have hHdef : H = X-(i:ℝ)*l := by dsimp [H, X, smallAnchorWeight]; ring
  have hden (m : ℕ) : (gridRightDen p right m:ℝ) = Y-(m:ℝ)*(p.lo:ℝ) := by
    simp [gridRightDen, Y]
  have hnonneg (m : ℕ) (hm : m ≤ K) : 0 ≤ X-(m:ℝ)*l := by
    have h := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ (K:ℝ) by exact_mod_cast hm) hl.le
    dsimp [X]; linarith
  have hYpos (m : ℕ) (hm : m ≤ K) : 0 < Y-(m:ℝ)*(p.lo:ℝ) := by
    have h := mul_le_mul (show (m:ℝ) ≤ (K:ℝ) by exact_mod_cast hm) hlo hlo0.le (Nat.cast_nonneg _)
    dsimp [Y]; linarith
  have hh (m : ℕ) : w.h m = X-((m+1:ℕ):ℝ)*l := by
    change smallAnchorWeight l K (m+1) = _
    dsimp only [smallAnchorWeight,X]; ring
  constructor
  · exact hb0
  · exact hq0
  · push_cast; exact hb
  · push_cast; exact hpl
  · change w.z i/b ≤ (gridDiag p v:ℝ)
    have h := hz.trans (div_le_div_of_nonneg_left (mul_nonneg hW hhi0.le)
      (mul_pos hm0 hβ) (mul_le_mul_of_nonneg_right hmH hβ.le))
    unfold gridDiag
    split_ifs with he
    · simpa [he] using h
    · push_cast; exact h
  · push_cast
    exact hz2.trans (div_le_div_of_nonneg_left hA0 (sq_pos_of_pos hm0)
      ((sq_le_sq₀ hm0.le hH.le).mpr hmH))
  · intro m him hm
    have hM : w.h m ≤ H := by
      rw [hh,hHdef]
      have hij : (i:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ_of_le him)
      linarith [mul_le_mul_of_nonneg_right hij hl.le]
    have hM0 : 0 ≤ w.h m := (hh m).symm ▸ hnonneg _ hm
    have h' := mul_le_mul_of_nonneg_left hz2 (sq_nonneg (w.h m))
    apply h'.trans
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hH)]
    nlinarith only [mul_le_mul_of_nonneg_right ((sq_le_sq₀ hM0 hH.le).mpr hM) hA0]
  · intro m him hm
    have hM0 : 0 ≤ w.h m := (hh m).symm ▸ hnonneg _ hm
    have hrat : w.h m/H ≤ (gridRightDen p right (m+1):ℝ)/(gridRightDen p right i:ℝ) := by
      rw [hh,hden,hden,hHdef]
      apply small_anchor_ratio (by dsimp [X]; positivity) (by dsimp [X,Y]; linarith)
        hlo0.le hlo (by exact_mod_cast Nat.le_succ_of_le him) (hHdef ▸ hH) (hYpos i hi.le)
    have hiR : 0 < (gridRightDen p right i:ℝ) := hden i ▸ hYpos i hi.le
    have hmR : 0 < (gridRightDen p right (m+1):ℝ) := hden _ ▸ hYpos _ hm
    have sq := (sq_le_sq₀ (div_nonneg hM0 hH.le) (div_nonneg hmR.le hiR.le)).mpr hrat
    apply (mul_le_mul_of_nonneg_left hz2 (sq_nonneg (w.h m))).trans
    push_cast
    convert mul_le_mul_of_nonneg_left sq hA0 using 1 <;> ring

theorem triangular_orbit_zero_block (p : TriangularInput) (l : ℝ) (K j i : ℕ)
    (params : TriangularParameters p) (cell : p.Contains l ((K:ℝ)*l))
    (hj : 1 ≤ j) (hji : j ≤ i+1) (his : i+1 ≤ triangularStop p j) (hi : i < K)
    (hw : (triangularWeights p j).w = 0) (hβq : 0 < (triangularWeights p j).beta)
    (hpq : 0 < (triangularWeights p j).p) :
    let w := p.orbitWeights l K
    let v := triangularWeights p j
    w.z i = 0 ∧ (j:ℝ)*(v.beta:ℝ) ≤ w.b i/p.lossFactor ∧ (j:ℝ)*(v.p:ℝ) ≤ w.p i := by
  intro w v
  obtain ⟨hm0,hmH,hθ,hθH,hbl,hpl⟩ := triangular_local_coefficients p l K j i params cell hj hji his hi
  have Hz := hm0.trans_le hmH
  have Hz' : w.θ i = 0 := by
    rw [hw,Rat.cast_zero] at hθH
    exact le_antisymm (nonpos_of_mul_nonpos_left hθH Hz) hθ
  have hji' : (j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hji
  refine ⟨by change w.θ i*_ = 0; rw [Hz',zero_mul], ?_, ?_⟩
  · apply (mul_le_mul_of_nonneg_right hji' (by exact_mod_cast hβq.le : 0 ≤ (v.beta:ℝ))).trans
    apply (le_div_iff₀ p.lossFactor_pos).mpr
    change ((i:ℝ)+1)*p.lossFactor*(v.beta:ℝ) ≤ w.b i at hbl
    linarith only [hbl]
  · exact (mul_le_mul_of_nonneg_right hji' (by exact_mod_cast hpq.le : 0 ≤ (v.p:ℝ))).trans hpl

/-- Outside the last checked block the taper is zero. The two diagonal
weights then dominate the quadratic denominators used in the harmonic tail. -/
theorem triangular_orbit_tail (p : TriangularInput) (l : ℝ) (K i : ℕ)
    (params : TriangularParameters p) (cell : p.Contains l ((K:ℝ)*l))
    (htail : triangularTailValid p) (hhi1 : p.hi ≤ 1) (hi : p.last ≤ i) :
    let w := p.orbitWeights l K
    w.z i = 0 ∧ (p.lo:ℝ)/(p.r:ℝ)*(i:ℝ)*((i:ℝ)+1) ≤ w.b i/p.lossFactor ∧
      (2-(p.hi:ℝ)-(p.r:ℝ))*(p.lo:ℝ)*((i:ℝ)+1)^2 ≤ w.p i := by
  intro w
  obtain ⟨hc1,hc2,hc3⟩ := htail
  have hlo : 0 < (p.lo:ℝ) := by exact_mod_cast params.lo
  have hr : 0 < (p.r:ℝ) := by exact_mod_cast params.r
  have hl := hlo.trans_le cell.1
  have hτ : 0 < (p.tau:ℝ) := by exact_mod_cast params.tau
  have h1 : (p.hi:ℝ) ≤ 1 := by exact_mod_cast hhi1
  have h3 : 0 < 2-(p.hi:ℝ)-(p.r:ℝ) := by exact_mod_cast hc3
  have htime : (p.tau:ℝ) ≤ (i:ℝ)*l := by
    have h : (p.tau:ℝ) ≤ ((p.last-1:ℕ):ℝ)*(p.lo:ℝ) := by exact_mod_cast hc1
    exact h.trans (mul_le_mul (by exact_mod_cast (show p.last-1 ≤ i by omega)) cell.1 hlo.le (Nat.cast_nonneg i))
  have htime2 : 2*(p.r:ℝ)+2*(p.lo:ℝ) ≤ (i:ℝ)*l := by
    have h : 2*(p.r:ℝ)+2*(p.lo:ℝ) ≤ (p.last:ℝ)*(p.lo:ℝ) := by exact_mod_cast hc2
    exact h.trans (mul_le_mul (by exact_mod_cast hi) cell.1 hlo.le (Nat.cast_nonneg i))
  have hH : 0 < 2+2*((K:ℝ)*l) := by positivity
  have hcut := (one_le_div (lt_min hτ hH)).mpr ((min_le_left _ _).trans htime)
  have hθ : w.θ i = 0 := by
    change _ * max 0 (1-(i:ℝ)*l/min (p.tau:ℝ) (2+2*((K:ℝ)*l)))/_ = 0
    rw [max_eq_left (sub_nonpos.mpr hcut),mul_zero,zero_div]
  have hi0 := Nat.cast_nonneg (α := ℝ) i
  have hn : 0 ≤ (i:ℝ)+1 := by positivity
  have hbase : (i:ℝ)*(p.lo:ℝ)/(p.r:ℝ) ≤ 2*((i:ℝ)*l)/(p.r:ℝ)-2+2*l/(2*(p.r:ℝ)) := by
    have h := mul_le_mul_of_nonneg_left cell.1 hi0
    field_simp [hr.ne']
    linarith
  have hscale : p.lossFactor ≤ 1 := by unfold TriangularInput.lossFactor; split <;> norm_num
  constructor
  · change w.θ i*_ = 0
    rw [hθ,zero_mul]
  constructor
  · apply (le_div_iff₀ p.lossFactor_pos).mpr
    apply le_trans (mul_le_mul_of_nonneg_left hscale (by positivity))
    change _ ≤ ((i:ℝ)+1)*smallBeta l (p.r:ℝ) (w.θ i) (w.θ i*_) i
    simp only [hθ,zero_mul,smallBeta,sub_zero,mul_zero,add_zero,mul_one]
    calc
      _ = ((i:ℝ)+1)*((i:ℝ)*(p.lo:ℝ)/(p.r:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase hn
  · change _ ≤ ((i:ℝ)+1)*smallP l (p.r:ℝ) (w.θ i) i
    rw [hθ]
    unfold smallP
    have hu : (2-(p.hi:ℝ)-(p.r:ℝ))*(p.lo:ℝ) ≤ (2-l-(p.r:ℝ))*l :=
      mul_le_mul (by linarith [cell.2.1]) cell.1 hlo.le (by linarith [cell.2.1])
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg ((i:ℝ)+1)),
      mul_nonneg hn (sub_nonneg.mpr (cell.2.1.trans h1))]

end DrsConjecture.SmallNumerics
