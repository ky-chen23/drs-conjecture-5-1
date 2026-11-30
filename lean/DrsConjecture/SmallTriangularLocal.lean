import DrsConjecture.SmallGrid
import DrsConjecture.SmallRelaxationOrbitBudget

namespace DrsConjecture.SmallNumerics

def TriangularInput.orbitWeights (p : TriangularInput) (l : ℝ) (K : ℕ) : SmallWeights :=
  ⟨l, p.r, p.c, p.tau, K⟩

theorem kappa_cast (T r : ℚ) : (kappa T r : ℝ) = smallKappa T r := by
  unfold kappa smallKappa smallKappaNum smallKappaDen
  push_cast
  rfl

theorem triangularBetaBase_cast (p : TriangularInput) (t : ℚ) (hr : 0 < p.r)
    (hc : 0 ≤ p.c) :
    (triangularBetaBase p t : ℝ) = smallBetaBase p.r p.c p.tau t := by
  have hpos : 0 < 1+1/p.r := by positivity
  have heq : p.c - ((1+1/p.r)*p.c/p.tau)*t/(1+1/p.r) = p.c*(1-t/p.tau) := by
    field_simp [hpos.ne']
  unfold triangularBetaBase smallBetaBase
  dsimp only
  rw [heq]
  push_cast
  rw [mul_assoc, mul_max_of_nonneg _ _ (show 0 ≤ (p.c:ℝ) by exact_mod_cast hc), mul_zero]

structure TriangularParameters (p : TriangularInput) : Prop where
  lo : 0 < p.lo
  left : 0 ≤ p.left
  c : 0 ≤ p.c
  c4 : p.c < 4
  tau : 0 < p.tau
  r : 0 < p.r
  taper : p.tau ≤ 2 ∨ (p.tau = 16/7 ∧ p.r = 64/35 ∧ (1+1/p.r)*p.c = 13/4)

/-- One rational block may contain several orbit steps after the taper
vanishes. Its interpolation and dissipation bounds hold at every such step. -/
theorem triangular_local_coefficients (p : TriangularInput) (l : ℝ) (K j i : ℕ)
    (params : TriangularParameters p) (cell : p.Contains l ((K:ℝ)*l))
    (hj : 1 ≤ j) (hji : j ≤ i+1) (his : i+1 ≤ triangularStop p j) (hiK : i < K) :
    let v := triangularWeights p j
    let w := p.orbitWeights l K
    let H := smallAnchorWeight l K i
    let scale : ℝ := if p.tau ≤ 2 then 1 else 24/25
    0 < (v.hmin:ℝ) ∧ (v.hmin:ℝ) ≤ H ∧
    0 ≤ w.θ i ∧ w.θ i*H ≤ (v.w:ℝ) ∧
    ((i:ℝ)+1)*scale*(v.beta:ℝ) ≤ w.b i ∧
    ((i:ℝ)+1)*(v.p:ℝ) ≤ w.p i := by
  intro v w H scale
  let a := ((j-1:ℕ):ℚ)*p.lo
  let s := triangularStop p j
  let b := ((s-1:ℕ):ℚ)*p.hi
  let θup := triangularTheta p v.w v.hmin
  have hj' : j-1 ≤ i := by omega
  have hi' : i ≤ s-1 := by dsimp [s]; omega
  obtain ⟨hlo,hhi,hleft,hright⟩ := cell
  have hlo0 : 0 < (p.lo:ℝ) := by exact_mod_cast params.lo
  have hl := hlo0.trans_le hlo
  have hleft0 : 0 ≤ (p.left:ℝ) := by exact_mod_cast params.left
  have hc : 0 ≤ (p.c:ℝ) := by exact_mod_cast params.c
  have hc4 : (p.c:ℝ) < 4 := by exact_mod_cast params.c4
  have hτ : 0 < (p.tau:ℝ) := by exact_mod_cast params.tau
  have hr : 0 < (p.r:ℝ) := by exact_mod_cast params.r
  have hT : 0 ≤ (K:ℝ)*l := mul_nonneg (Nat.cast_nonneg _) hl.le
  have ht0 : 0 ≤ (i:ℝ)*l := mul_nonneg (Nat.cast_nonneg _) hl.le
  have htT : (i:ℝ)*l ≤ (K:ℝ)*l :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hiK.le) hl.le
  have ha : (a:ℝ) ≤ (i:ℝ)*l := by
    dsimp [a]; push_cast
    exact mul_le_mul (by exact_mod_cast hj') hlo hlo0.le (Nat.cast_nonneg _)
  have hb : (i:ℝ)*l ≤ (b:ℝ) := by
    dsimp [b]; push_cast
    exact mul_le_mul (by exact_mod_cast hi') hhi hl.le (Nat.cast_nonneg _)
  have Hreal : H = 2+2*((K:ℝ)*l)-(i:ℝ)*l := by dsimp [H,smallAnchorWeight]; ring
  have Hpos : 0 < H := by linarith
  have hminEq : (v.hmin:ℝ) = max (2+(p.left:ℝ)) (2+2*(p.left:ℝ)-(b:ℝ)) := by
    change ((max (2+p.left) (2+2*p.left-b) : ℚ):ℝ) = _
    push_cast; rfl
  have hmin0 : 0 < (v.hmin:ℝ) := by rw [hminEq]; exact (by linarith : 0 < 2+(p.left:ℝ)).trans_le (le_max_left _ _)
  have hminH : (v.hmin:ℝ) ≤ H := by rw [hminEq]; apply max_le <;> linarith
  have hwEq : (v.w:ℝ) = (p.c:ℝ)*max 0 (1-(a:ℝ)/(p.tau:ℝ)) := by
    change ((p.c*max 0 (1-a/p.tau) : ℚ):ℝ) = _
    push_cast; rfl
  have htheta := smallTaperTheta_bounds hc hτ ht0 htT
  have heff : w.θ i*H = smallTaperWeight p.c p.tau (2+2*((K:ℝ)*l)) ((i:ℝ)*l) := by
    change (_ / (2+2*((K:ℝ)*l)-(i:ℝ)*l)) * H = _
    rw [← Hreal, div_mul_cancel₀ _ Hpos.ne']
    rfl
  have hw : w.θ i*H ≤ (v.w:ℝ) := by
    rw [heff, hwEq]
    apply (smallTaper_le_original hc hτ (by positivity) ht0).trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply max_le_max_left
    linarith [div_le_div_of_nonneg_right ha hτ.le]
  have hθup : w.θ i ≤ (θup:ℝ) ∧ (θup:ℝ) < 2 := by
    dsimp only [θup, triangularTheta]
    split_ifs with hz hcut
    · simp only [Rat.cast_zero]
      exact ⟨by rw [hz, Rat.cast_zero] at hw; exact nonpos_of_mul_nonpos_left hw Hpos, by norm_num⟩
    · push_cast
      have hlDen : 0 < 2+2*(p.left:ℝ) := by linarith
      have hden : (p.c:ℝ)/(2+2*((K:ℝ)*l)) ≤ (p.c:ℝ)/(2+2*(p.left:ℝ)) :=
        div_le_div_of_nonneg_left hc hlDen (by linarith)
      refine ⟨le_min (htheta.2.trans hden) ((le_div_iff₀ hmin0).mpr ?_), ?_⟩
      · exact (mul_le_mul_of_nonneg_left hminH htheta.1).trans hw
      · exact (min_le_left _ _).trans_lt ((div_lt_iff₀ hlDen).mpr (by linarith))
    · push_cast
      refine ⟨htheta.2.trans (div_le_div_of_nonneg_left hc (by norm_num) (by linarith)), by linarith⟩
  have hblo : (((j:ℚ)*p.lo:ℚ):ℝ) ≤ ((i:ℝ)+1)*l := by
    push_cast
    exact mul_le_mul (by exact_mod_cast hji) hlo hlo0.le (by positivity)
  have hbhi : ((i:ℝ)+1)*l ≤ ((min ((s:ℚ)*p.hi) (p.right.getD ((s:ℚ)*p.hi)):ℚ):ℝ) := by
    have h1 : ((i:ℝ)+1)*l ≤ (s:ℝ)*(p.hi:ℝ) := mul_le_mul (by exact_mod_cast his) hhi hl.le (by positivity)
    cases he : p.right with
    | none => simpa [he] using h1
    | some u =>
      push_cast
      apply le_min h1
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hiK : (i:ℝ)+1 ≤ K) hl.le).trans (hright _ he)
  have hcase : (p.tau:ℝ) ≤ 2 ∨ ((p.tau:ℝ) = 11/4 ∧ (p.r:ℝ) = 11/6 ∧ (1+1/(p.r:ℝ))*(p.c:ℝ) = 3) ∨
      ((p.tau:ℝ) = 16/7 ∧ (p.r:ℝ) = 64/35 ∧ (1+1/(p.r:ℝ))*(p.c:ℝ) = 13/4) := by
    rcases params.taper with h|⟨h1,h2,h3⟩
    · left; exact_mod_cast h
    · right; right
      refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, ?_⟩
      have h := congrArg (fun x : ℚ => (x:ℝ)) h3
      push_cast at h
      exact h
  have hβ := smallBeta_clipped i hlo0.le hlo hr hτ htT ha hb hθup.1 hθup.2.le hcase
  have hp := smallP_cell i hl.le hr.le hhi hθup.1 hθup.2 hblo hbhi
  refine ⟨hmin0,hminH,htheta.1,hw,?_,?_⟩
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change scale * ((min (min (triangularBetaBase p a) (triangularBetaBase p b))
      (triangularBetaBase p (min (max a p.tau) b)) + (2-θup)*p.lo/(2*p.r) : ℚ):ℝ) ≤
      smallBeta l p.r (w.θ i) (w.θ i*H) i
    rw [heff]
    push_cast
    simp only [triangularBetaBase_cast p _ params.r params.c] 
    push_cast
    have he : (p.tau:ℝ) ≤ 2 ↔ p.tau ≤ 2 := by norm_cast
    simpa only [scale, he] using hβ
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    let slope := 2-p.hi-2*p.r/(2-θup)
    change ((2-2*p.hi + slope*(if 0 ≤ slope then (j:ℚ)*p.lo else
      min ((s:ℚ)*p.hi) (p.right.getD ((s:ℚ)*p.hi))) : ℚ):ℝ) ≤ smallP l p.r (w.θ i) i
    dsimp only at hp
    by_cases hs : 0 ≤ slope
    · rw [if_pos hs]; push_cast
      have hs' : 0 ≤ 2-(p.hi:ℝ)-2*(p.r:ℝ)/(2-(θup:ℝ)) := by exact_mod_cast hs
      simpa [slope, hs'] using hp
    · rw [if_neg hs]; push_cast
      have hs' : ¬ 0 ≤ 2-(p.hi:ℝ)-2*(p.r:ℝ)/(2-(θup:ℝ)) := by exact_mod_cast hs
      simpa [slope, hs'] using hp

end DrsConjecture.SmallNumerics
