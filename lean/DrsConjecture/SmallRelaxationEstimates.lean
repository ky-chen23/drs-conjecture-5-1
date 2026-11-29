import DrsConjecture.SmallRelaxationTaper
import DrsConjecture.SmallRelaxationBudget

namespace DrsConjecture

noncomputable def smallBetaBase (r c τ t : ℝ) :=
  2*t/r-2+(1+1/r)*c*max 0 (1-t/τ)

private theorem affine_min_le {a b x m e : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (m*a+e) (m*b+e) ≤ m*x+e := by
  by_cases hm : 0 ≤ m
  · exact (min_le_left _ _).trans (add_le_add_left (mul_le_mul_of_nonneg_left ha hm) _)
  · exact (min_le_right _ _).trans (add_le_add_left (mul_le_mul_of_nonpos_left hb (le_of_not_ge hm)) _)

/-- The minimum of the local β profile on a grid block is attained at an
endpoint or at the clipped taper cutoff. -/
theorem smallBetaBase_cell {a b x r c τ : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hτ : 0 < τ) :
    min (min (smallBetaBase r c τ a) (smallBetaBase r c τ b))
      (smallBetaBase r c τ (min (max a τ) b)) ≤ smallBetaBase r c τ x := by
  let F := smallBetaBase r c τ
  have left (y : ℝ) (hy : y ≤ τ) : F y =
      (2/r-(1+1/r)*c/τ)*y + ((1+1/r)*c-2) := by
    have h := (div_le_one hτ).mpr hy
    dsimp only [F, smallBetaBase]
    rw [max_eq_right (sub_nonneg.mpr h)]
    ring
  have right (y : ℝ) (hy : τ ≤ y) : F y = (2/r)*y+(-2) := by
    have h := (one_le_div hτ).mpr hy
    dsimp only [F, smallBetaBase]
    rw [max_eq_left (sub_nonpos.mpr h)]
    ring
  change min (min (F a) (F b)) (F (min (max a τ) b)) ≤ F x
  by_cases hba : b ≤ τ
  · apply (min_le_left _ _).trans
    rw [left a ((ha.trans hb).trans hba), left b hba, left x (hb.trans hba)]
    exact affine_min_le ha hb
  by_cases hat : τ ≤ a
  · apply (min_le_left _ _).trans
    rw [right a hat, right b ((hat.trans ha).trans hb), right x (hat.trans ha)]
    exact affine_min_le ha hb
  have h₁ := le_of_not_ge hat
  have h₂ := le_of_not_ge hba
  rw [max_eq_right h₁, min_eq_left h₂]
  by_cases hx : x ≤ τ
  · apply le_trans (b := min (F a) (F τ))
    · exact le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _)
    · rw [left a h₁, left τ le_rfl, left x hx]
      exact affine_min_le ha hx
  · apply le_trans (b := min (F τ) (F b))
    · exact le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
    · rw [right τ le_rfl, right b h₂, right x (le_of_not_ge hx)]
      exact affine_min_le (le_of_not_ge hx) hb

/-- A lower bound for the D coefficient for a block of consecutive steps,
allowing either sign of the affine slope. -/
theorem smallP_cell {l r θ hi upperTheta lowerU upperU : ℝ} (j : ℕ)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hhi : l ≤ hi) (hθ : θ ≤ upperTheta)
    (hθ2 : upperTheta < 2) (hloU : lowerU ≤ ((j:ℝ)+1)*l)
    (hhiU : ((j:ℝ)+1)*l ≤ upperU) :
    let slope := 2-hi-2*r/(2-upperTheta)
    2-2*hi+slope*(if 0 ≤ slope then lowerU else upperU) ≤ smallP l r θ j := by
  intro slope
  let u := ((j:ℝ)+1)*l
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hdiv : 2*r/(2-θ) ≤ 2*r/(2-upperTheta) :=
    div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hθ2) (by linarith)
  have hs : slope ≤ 2-l-2*r/(2-θ) := by dsimp [slope]; linarith
  have htimes := mul_le_mul_of_nonneg_right hs hu
  have hchoose : slope*(if 0 ≤ slope then lowerU else upperU) ≤ slope*u := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left hloU h
    · exact mul_le_mul_of_nonpos_left hhiU (le_of_not_ge h)
  unfold smallP
  dsimp only [u] at htimes hchoose
  linarith only [hhi, htimes, hchoose]

theorem smallTaperTheta_bounds {c τ t T : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    0 ≤ smallTaperTheta c τ (2+2*T) t ∧
      smallTaperTheta c τ (2+2*T) t ≤ c/(2+2*T) := by
  have hT := ht.trans htT
  have hH : 0 < 2+2*T := by linarith
  have htH : t < 2+2*T := by linarith
  refine ⟨div_nonneg (mul_nonneg hc (le_max_left _ _)) (by linarith), ?_⟩
  simpa [smallTaperTheta, smallTaperWeight] using
    smallTaper_antitone hc hτ hH ht htH

/-- Rounding a short taper down to the anchor cutoff costs at most a
twenty-fifth of the local diagonal coefficient. -/
theorem smallBeta_clipped {l r c τ T θ upperTheta lo a b : ℝ} (i : ℕ)
    (hl : 0 ≤ lo) (hlo : lo ≤ l) (hr : 0 < r) (hτ : 0 < τ)
    (ht : (i:ℝ)*l ≤ T) (ha : a ≤ (i:ℝ)*l) (hb : (i:ℝ)*l ≤ b)
    (hθ : θ ≤ upperTheta) (hθ2 : upperTheta ≤ 2)
    (hcase : τ ≤ 2 ∨ (τ = 11/4 ∧ r = 11/6 ∧ (1+1/r)*c = 3) ∨
      (τ = 16/7 ∧ r = 64/35 ∧ (1+1/r)*c = 13/4)) :
    (if τ ≤ 2 then 1 else 24/25 : ℝ) *
      (min (min (smallBetaBase r c τ a) (smallBetaBase r c τ b))
        (smallBetaBase r c τ (min (max a τ) b)) + (2-upperTheta)*lo/(2*r)) ≤
      smallBeta l r θ (smallTaperWeight c τ (2+2*T) ((i:ℝ)*l)) i := by
  let t := (i:ℝ)*l
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (hl.trans hlo)
  have hT : 0 ≤ T := ht0.trans ht
  have Hpos : 0 < 2+2*T := by linarith
  have hterm : 0 ≤ (2-upperTheta)*lo/(2*r) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hθ2) hl) (by positivity)
  have hterm' : (2-upperTheta)*lo/(2*r) ≤ (2-θ)*l/(2*r) :=
    div_le_div_of_nonneg_right (mul_le_mul (by linarith) hlo hl (by linarith)) (by positivity)
  have hbase := smallBetaBase_cell (r := r) (c := c) ha hb hτ
  let d := if τ ≤ 2 then (1:ℝ) else 24/25
  have hd : 0 ≤ d := by dsimp [d]; split <;> norm_num
  have hd1 : d ≤ 1 := by dsimp [d]; split <;> norm_num
  have hcomp : d*smallBetaBase r c τ t ≤
      2*t/r-2+(1+1/r)*smallTaperWeight c τ (2+2*T) t := by
    by_cases hlong : τ ≤ 2+2*T
    · rw [smallTaperWeight, min_eq_left hlong, ← mul_assoc (1+1/r)]
      change d*smallBetaBase r c τ t ≤ smallBetaBase r c τ t
      by_cases hd2 : τ ≤ 2
      · simp [d, hd2]
      · have Hbase : 0 ≤ smallBetaBase r c τ t := by
          unfold smallBetaBase
          by_cases hcut : t ≤ τ
          · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hτ).mpr hcut))]
            rcases hcase with h|⟨rfl,rfl,hc⟩|⟨rfl,rfl,hc⟩
            · contradiction
            all_goals rw [hc]; nlinarith
          · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hτ).mpr (le_of_not_ge hcut)))]
            rcases hcase with h|⟨rfl,rfl,hc⟩|⟨rfl,rfl,hc⟩
            · contradiction
            all_goals nlinarith
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 Hbase
    · have hshort := le_of_not_ge hlong
      have hτ2 : ¬ τ ≤ 2 := by linarith
      have htH : t ≤ 2+2*T := by linarith
      have htτ := htH.trans hshort
      have loss := smallTaper_short_loss ht0 ht hshort (a := (1+1/r)*c) (by
        rcases hcase with h|h|h
        · contradiction
        · exact Or.inl ⟨h.1,h.2.2⟩
        · exact Or.inr ⟨h.1,h.2.2⟩)
      simp only [d, if_neg hτ2, smallBetaBase, smallTaperWeight, min_eq_right hshort,
        max_eq_right (sub_nonneg.mpr ((div_le_one hτ).mpr htτ)),
        max_eq_right (sub_nonneg.mpr ((div_le_one Hpos).mpr htH)), ← mul_assoc]
      rcases hcase with h|⟨rfl,rfl,hc⟩|⟨rfl,rfl,hc⟩
      · contradiction
      all_goals rw [hc] at loss ⊢; nlinarith
  have hextra := (mul_le_mul_of_nonneg_right hd1 hterm).trans (by simpa using hterm')
  unfold smallBeta
  change d*(_+_) ≤ 2*t/r-2+_+_
  rw [mul_add]
  linarith only [mul_le_mul_of_nonneg_left hbase hd, hcomp, hextra]

end DrsConjecture
