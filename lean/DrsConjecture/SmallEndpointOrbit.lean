import DrsConjecture.SmallEndpointEstimates
import DrsConjecture.SmallEndpointCap
import DrsConjecture.SmallRelaxationOrbitBudget
import DrsConjecture.SmallPrefixDynamics
import DrsConjecture.SmallRatio

namespace DrsConjecture

open SmallNumerics Finset

noncomputable def endpointOrbitWeights (l : ℝ) (K : ℕ) : SmallWeights := ⟨l,11/6,33/17,11/4,K⟩

noncomputable def endpointOrbitDen (T : ℝ) := 2+2*T-min (11/4) T

noncomputable def endpointOrbitAdd (l : ℝ) (i : ℕ) :=
  l*(((i:ℝ)+1)*l)*((33/17)*max 0 (1-(i:ℝ)*l/(11/4)))^2

theorem endpointOrbitDen_pos {T : ℝ} (ht : 0 ≤ T) : 0 < endpointOrbitDen T := by
  unfold endpointOrbitDen
  linarith [min_le_right (11/4) T]

theorem endpoint_orbit_row (l : ℝ) (K i : ℕ) (hl : 0 < l) (hi : i < K) :
    let w := endpointOrbitWeights l K
    let d := endpointOrbitDen w.T
    ((i:ℝ)+1)*(24/25) ≤ w.b i ∧
    w.z i^2/w.b i ≤ (25/24)/d^2 * endpointOrbitAdd l i ∧
    ∀ j, i ≤ j → j < K → w.h j^2*(w.z i^2/w.b i) ≤ (25/24)*endpointOrbitAdd l i := by
  intro w d
  let n : ℝ := (i:ℝ)+1
  let H := smallAnchorWeight l K i
  let W : ℝ := (33/17)*max 0 (1-(i:ℝ)*l/(11/4))
  have hn : 0 < n := by dsimp [n]; positivity
  have hT : 0 ≤ w.T := mul_nonneg (Nat.cast_nonneg K) hl.le
  have ht : (i:ℝ)*l ≤ w.T := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hl.le
  have ht0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hl.le
  have hHdef : H = 2+2*w.T-(i:ℝ)*l := by dsimp [H,w,SmallWeights.T,endpointOrbitWeights,smallAnchorWeight]; ring
  have hH : 0 < H := by linarith
  have hd : 0 < d := endpointOrbitDen_pos hT
  have hθ := smallTaperTheta_bounds (by norm_num : 0 ≤ (33:ℝ)/17)
    (by norm_num : 0 < (11:ℝ)/4) ht0 ht
  have hb : n*(24/25) ≤ w.b i := by
    change n*(24/25) ≤ n*smallBeta l (11/6) (w.θ i) (w.θ i*H) i
    rw [hHdef]
    exact mul_le_mul_of_nonneg_left (endpoint_beta_lower l w.T i hl.le ht) hn.le
  have heff : w.θ i*H = smallTaperWeight (33/17) (11/4) (2+2*w.T) ((i:ℝ)*l) := by
    change (_/(2+2*w.T-(i:ℝ)*l))*H = _
    rw [← hHdef, div_mul_cancel₀ _ hH.ne']
    rfl
  have hW : w.θ i*H ≤ W := by
    rw [heff]
    exact smallTaper_le_original (by norm_num) (by norm_num) (by linarith) ht0
  have hZ := (small_local_row_majorant hn hl.le le_rfl hH hθ.1 hW (by norm_num) hb).2
  have hnum : W^2*n*l^2/(24/25) = (25/24)*endpointOrbitAdd l i := by
    dsimp [n,W,endpointOrbitAdd]; ring
  rw [hnum] at hZ
  change w.z i^2/w.b i ≤ (25/24)*endpointOrbitAdd l i/H^2 at hZ
  have hA : 0 ≤ endpointOrbitAdd l i := by dsimp [endpointOrbitAdd]; positivity
  refine ⟨hb, ?_, ?_⟩
  · by_cases hcut : (i:ℝ)*l ≤ 11/4
    · have hden : d ≤ H := by
        rw [hHdef]; unfold d endpointOrbitDen; linarith [le_min hcut ht]
      apply hZ.trans
      calc
        _ ≤ (25/24)*endpointOrbitAdd l i/d^2 := div_le_div_of_nonneg_left
          (by positivity) (sq_pos_of_pos hd) ((sq_le_sq₀ hd.le hH.le).mpr hden)
        _ = _ := by ring
    · have hw0 : W = 0 := by
        dsimp [W]
        rw [max_eq_left (sub_nonpos.mpr ((one_le_div (by norm_num)).mpr (le_of_not_ge hcut))),mul_zero]
      have hz0 : w.θ i = 0 := le_antisymm (nonpos_of_mul_nonpos_left (hw0 ▸ hW) hH) hθ.1
      change (w.θ i*_)^2/_ ≤ _
      rw [hz0,zero_mul,zero_pow (by decide),zero_div]
      positivity
  · intro j hij hj
    have hjT : ((j+1:ℕ):ℝ)*l ≤ w.T := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hl.le
    have hhdef : w.h j = 2+2*w.T-((j+1:ℕ):ℝ)*l := by
      dsimp [SmallWeights.h,w,SmallWeights.T,endpointOrbitWeights,smallAnchorWeight]; ring
    have hh0 : 0 ≤ w.h j := by linarith
    have hij' : (i:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ_of_le hij
    have hhH : w.h j ≤ H := by linarith [mul_le_mul_of_nonneg_right hij' hl.le]
    apply (mul_le_mul_of_nonneg_left hZ (sq_nonneg (w.h j))).trans
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hH)]
    nlinarith only [mul_le_mul_of_nonneg_right ((sq_le_sq₀ hh0 hH.le).mpr hhH) hA]

theorem endpoint_orbit_prefix (l : ℝ) (K n : ℕ) (hl : 0 < l) (hn : n ≤ K) :
    let w := endpointOrbitWeights l K
    prefixZ w.b w.z n ≤ (25/24)/(endpointOrbitDen w.T)^2 * endpointDiscreteCap (33/17) (11/4) l n := by
  intro w
  rw [prefixZ,endpointDiscreteCap,mul_sum]
  apply sum_le_sum
  intro i hi
  exact (endpoint_orbit_row l K i hl ((mem_range.mp hi).trans_le hn)).2.1

theorem endpoint_orbit_anchor_prefix (l : ℝ) (K j : ℕ) (hl : 0 < l) (hj : j < K) :
    let w := endpointOrbitWeights l K
    w.h j^2*prefixZ w.b w.z (j+1) ≤ (25/24)*endpointDiscreteCap (33/17) (11/4) l (j+1) := by
  intro w
  rw [prefixZ,endpointDiscreteCap,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have hij : i ≤ j := by simpa using hi
  exact (endpoint_orbit_row l K i hl (hij.trans_lt hj)).2.2 j hij hj

theorem endpoint_orbit_Z (l : ℝ) (K : ℕ) (hl : 0 < l) :
    let w := endpointOrbitWeights l K
    smallBudgetZ (fun i : Fin K => w.b i) (fun i => w.z i) ≤
      (25/24)/(endpointOrbitDen w.T)^2*endpointDiscreteCap (33/17) (11/4) l K := by
  intro w
  rw [← prefixZ_eq_smallBudgetZ]
  exact endpoint_orbit_prefix l K K hl le_rfl

theorem endpoint_orbit_SF (l : ℝ) (K : ℕ) (hl : 0 < l) :
    let w := endpointOrbitWeights l K
    smallBudgetSF (fun i : Fin K => w.b i) (fun i => w.z i) ≤
      ((25/24)/endpointOrbitDen w.T)^2*(l*(∑ j ∈ range K,
        endpointDiscreteCap (33/17) (11/4) l (j+1)/(((j+1:ℕ):ℝ)*l))) := by
  intro w
  let d := endpointOrbitDen w.T
  have hSF : smallBudgetSF (fun i : Fin K => w.b i) (fun i => w.z i) =
      ∑ j ∈ range K, prefixZ w.b w.z (j+1)/w.b j := by
    rw [smallBudgetSF_prefix, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    congr 1
    simpa only [Fin.le_def,Nat.lt_add_one_iff,prefixZ] using
      sum_fin_prefix K (j+1) (fun i => w.z i^2/w.b i) j.isLt
  rw [hSF,mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  let A := endpointDiscreteCap (33/17) (11/4) l (j+1)
  have hjK := mem_range.mp hj
  have hA : 0 ≤ A := by
    unfold A endpointDiscreteCap
    apply sum_nonneg
    intro i _
    positivity
  have H := endpoint_orbit_prefix l K (j+1) hl hjK
  have hb := (endpoint_orbit_row l K j hl hjK).1
  have hβ : 0 < ((j:ℝ)+1)*(24/25) := by positivity
  have hbj : 0 < w.b j := hβ.trans_le hb
  calc
    _ ≤ ((25/24)/d^2*A)/w.b j := div_le_div_of_nonneg_right H hbj.le
    _ ≤ ((25/24)/d^2*A)/(((j:ℝ)+1)*(24/25)) :=
      div_le_div_of_nonneg_left (by positivity) hβ hb
    _ = _ := by change _ = ((25/24)/d)^2*(l*(A/(((j+1:ℕ):ℝ)*l))); push_cast; field_simp [hl.ne']

theorem endpoint_orbit_SD (l : ℝ) (K : ℕ) (hl : 0 < l)
    (hp : ∀ j < K, 0 < smallP l (11/6) ((endpointOrbitWeights l K).θ j) j) :
    let w := endpointOrbitWeights l K
    smallBudgetSD (fun i : Fin K => w.b i) (fun i => w.p i) (fun i => w.z i) (fun i => w.h i) ≤
      (25/24)*(l*(∑ j ∈ range K, endpointDiscreteCap (33/17) (11/4) l (j+1)/
        ((((j+1:ℕ):ℝ)*l)*smallP l (11/6) (w.θ j) j))) := by
  intro w
  rw [← prefixSD_eq_smallBudgetSD, prefixSD, mul_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  have h := endpoint_orbit_anchor_prefix l K j hl (mem_range.mp hj)
  let P := smallP l (11/6) (w.θ j) j
  have hP : 0 < P := hp j (mem_range.mp hj)
  have hwp : w.p j = ((j:ℝ)+1)*P := rfl
  rw [hwp]
  apply (div_le_div_of_nonneg_right h (by positivity)).trans_eq
  change _ = (25/24)*(l*(_/((((j+1:ℕ):ℝ)*l)*P)))
  push_cast
  field_simp [hl.ne',hP.ne']

end DrsConjecture
