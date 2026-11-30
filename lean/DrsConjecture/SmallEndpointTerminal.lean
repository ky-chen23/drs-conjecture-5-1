import DrsConjecture.SmallEndpointOrbit
import DrsConjecture.SmallTriangularLocal

namespace DrsConjecture

open SmallNumerics Finset

theorem endpoint_den_mono {L T : ℝ} (hL : 0 ≤ L) (hLT : L ≤ T) :
    endpointOrbitDen L ≤ endpointOrbitDen T ∧
    (2+T)/(endpointOrbitDen T)^2 ≤ (2+L)/(endpointOrbitDen L)^2 := by
  let d := endpointOrbitDen
  have hT := hL.trans hLT
  have hratio : d L ≤ d T ∧ (2+T)*d L ≤ (2+L)*d T := by
    unfold d endpointOrbitDen
    by_cases ht : T ≤ 11/4
    · rw [min_eq_right ht, min_eq_right (hLT.trans ht)]
      constructor <;> linarith
    · rw [min_eq_left (le_of_not_ge ht)]
      by_cases hl : L ≤ 11/4
      · rw [min_eq_right hl]
        constructor
        · linarith
        · nlinarith [mul_nonneg (show 0 ≤ 2+L by linarith) (show 0 ≤ T-11/4 by linarith)]
      · rw [min_eq_left (le_of_not_ge hl)]
        constructor <;> linarith
  have hdL := endpointOrbitDen_pos hL
  have hdT := endpointOrbitDen_pos hT
  refine ⟨hratio.1,(div_le_div_iff₀ (sq_pos_of_pos hdT) (sq_pos_of_pos hdL)).mpr ?_⟩
  have h := mul_le_mul hratio.2 hratio.1 hdL.le (mul_nonneg (by linarith) hdT.le)
  change _ ≤ _ at h
  calc
    _ = ((2+T)*d L)*d L := by ring
    _ ≤ ((2+L)*d T)*d T := h
    _ = _ := by ring

theorem endpoint_terminal_first {T L κ cap A : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (hLT : L ≤ T)
    (hk : 0 < κ) (hklo : 2*T ≤ 5*(2+T)*κ) (hA : 0 ≤ A) (hc : cap/T ≤ A) :
    cap/(endpointOrbitDen T)^2/(4*κ) ≤ (5/8)*A*(2+L)/(endpointOrbitDen L)^2 := by
  have hd := endpointOrbitDen_pos hT.le
  have hc' := (div_le_iff₀ hT).mp hc
  have hnum : cap/(4*κ) ≤ (5/8)*A*(2+T) := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hc',mul_le_mul_of_nonneg_left hklo hA]
  have hm := mul_le_mul_of_nonneg_left (endpoint_den_mono hL hLT).2
    (show 0 ≤ (5/8)*A by positivity)
  calc
    _ = cap/(4*κ)/(endpointOrbitDen T)^2 := by ring
    _ ≤ ((5/8)*A*(2+T))/(endpointOrbitDen T)^2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ _ := by simpa only [mul_div_assoc] using hm

theorem endpoint_terminal_second {T L κ k cap A : ℝ} (hL : 0 ≤ L) (hLT : L ≤ T)
    (hk : 0 < k) (hkκ : k ≤ κ) (hA : 0 ≤ A) (hc : cap ≤ A) :
    cap/(endpointOrbitDen T)^2/(4*κ) ≤ A/(4*k*(endpointOrbitDen L)^2) := by
  have hdL := endpointOrbitDen_pos hL
  have hdT := endpointOrbitDen_pos (hL.trans hLT)
  have hm := (sq_le_sq₀ hdL.le hdT.le).mpr (endpoint_den_mono hL hLT).1
  have hden := mul_le_mul (show 4*k ≤ 4*κ by linarith) hm (sq_nonneg _) (by linarith)
  rw [div_div, mul_comm ((endpointOrbitDen T)^2)]
  exact (div_le_div_of_nonneg_right hc (mul_nonneg (by linarith) (sq_nonneg _))).trans
    (div_le_div_of_nonneg_left hA (by positivity) hden)

/-- Transfer the two rational choices of terminal bound to the true Schur
complement, including the first cell where the rational complement can vanish. -/
theorem endpoint_terminal_value (p : EndpointInput) (global : ℚ) (st : EndpointState)
    (l r : ℝ) (K : ℕ) (hparams : p.params = ⟨11/6,1/64⟩)
    (hl : 0 < l) (hlδ : l ≤ 1/64) (hK : 0 < K) (hr : 0 < r) (hcap : r ≤ 2*Real.sqrt 2-1)
    (hL : 0 ≤ (p.left:ℝ)) (hLT : (p.left:ℝ) ≤ (K:ℝ)*l)
    (hRT : ∀ right, p.right = some right → (K:ℝ)*l ≤ (right:ℝ))
    (hglobal : endpointDiscreteCap (33/17) (11/4) l K/((K:ℝ)*l) ≤ (global:ℝ))
    (hend : endpointDiscreteCap (33/17) (11/4) l K ≤ (endpointCap p.params p.timeEnd:ℝ)) :
    let w := endpointOrbitWeights l K
    smallBudgetZ (fun i : Fin K => w.b i) (fun i => w.z i)/(4*smallKappa w.T r) ≤
      (25/24)*((endpointValues p global st).terminal:ℝ) := by
  intro w
  let T := (K:ℝ)*l
  let A := endpointDiscreteCap (33/17) (11/4) l K
  let κ := smallKappa T r
  let density := match p.right with
    | none => global
    | some right => min global (p.params.c^2*(right+p.params.limit)/2)
  have hT : 0 < T := mul_pos (by exact_mod_cast hK) hl
  have hA : 0 ≤ A := by
    unfold A endpointDiscreteCap
    exact sum_nonneg fun i _ => by positivity
  have hk := smallKappa_lower hT.le hr.le hcap
  have hκ : 0 < κ := by
    by_contra! hnon
    linarith only [hk,hT,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 5*(2+T) by positivity) hnon]
  have hdens : A/T ≤ (density:ℝ) := by
    cases hh : p.right with
    | none => simpa only [density,hh] using hglobal
    | some right =>
      simp only [density,hh,Rat.cast_min]
      apply le_min hglobal
      have h := endpoint_discrete_cap_quadratic (c := (33/17:ℝ)) hl.le hlδ
        (by norm_num : (0:ℝ) < 11/4) K
      have hR := hRT _ hh
      change A ≤ (33/17)^2*T*(T+1/64)/2 at h
      change T ≤ (right:ℝ) at hR
      rw [hparams]
      norm_num [EndpointParameters.c]
      apply (div_le_iff₀ hT).mpr
      nlinarith only [h,mul_le_mul_of_nonneg_right hR hT.le]
  have hn := (div_nonneg hA hT.le).trans hdens
  have hden : (p.denom:ℝ) = endpointOrbitDen (p.left:ℝ) := by
    unfold EndpointInput.denom endpointOrbitDen
    rw [hparams]
    norm_num [EndpointParameters.tau]
  have hfirst := endpoint_terminal_first hT hL hLT hκ hk hn hdens
  have hterminal : A/(endpointOrbitDen T)^2/(4*κ) ≤ ((endpointValues p global st).terminal:ℝ) := by
    let first := 5/8*density*(2+p.left)/p.denom^2
    let k := kappa p.left p.params.r
    change _ ≤ ((if 0 < k then min first (endpointCap p.params p.timeEnd/(4*k*p.denom^2)) else first : ℚ):ℝ)
    have hf : A/(endpointOrbitDen T)^2/(4*κ) ≤ (first:ℝ) := by
      unfold first
      push_cast
      simpa only [hden] using hfirst
    split_ifs with hkq
    · rw [Rat.cast_min]
      refine le_min hf ?_
      have hr' : r ≤ 11/6 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hkc : (k:ℝ) = smallKappa (p.left:ℝ) (11/6) := by
        dsimp only [k]; rw [kappa_cast,hparams]; norm_num
      have hkκ : (k:ℝ) ≤ κ := by
        rw [hkc]
        exact (smallKappa_mono_time hL hLT (Or.inl rfl)).trans
          (smallKappa_antitone_parameter hT.le hr.le hr')
      have hsecond := endpoint_terminal_second hL hLT (by exact_mod_cast hkq : 0 < (k:ℝ))
        hkκ (hA.trans hend) hend
      push_cast
      simpa only [hden] using hsecond
    · exact hf
  have hZ := endpoint_orbit_Z l K hl
  apply (div_le_div_of_nonneg_right hZ (by change 0 ≤ 4*κ; positivity)).trans
  convert mul_le_mul_of_nonneg_left hterminal (by norm_num : (0:ℝ) ≤ 25/24) using 1
  change (25/24)/(endpointOrbitDen T)^2*A/(4*κ) = (25/24)*(A/(endpointOrbitDen T)^2/(4*κ))
  ring

end DrsConjecture
