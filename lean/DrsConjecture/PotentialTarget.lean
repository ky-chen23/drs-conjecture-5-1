import DrsConjecture.PotentialTrajectory
import DrsConjecture.PotentialChain
import Mathlib.Tactic.FinCases

open scoped RealInnerProductSpace

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinates of one local state in the exact potential model. -/
structure PotentialStateData (dim nv : ℕ) where
  wn : Fin dim → ℝ
  d : Fin dim → ℝ
  b : Fin dim → ℝ
  v : Fin dim → ℝ
  h : Fin nv → ℝ
  values : Fin 3 → Fin nv → ℝ

noncomputable def potentialLocalState (n : ℕ) (lam : ℝ) (i : ℕ) :
    PotentialStateData (3*n+2) (3*n+1) where
  wn := potentialWCoord n lam (i+1)
  d := potentialDCoord n i
  b := potentialBCoord n i
  v := potentialVCoord n i
  h := potentialHCoord n i
  values := ![potentialUnit (3*n+1) i, potentialUnit (3*n+1) (i+1),
    potentialUnit (3*n+1) (n+1+i)]

/-- Semantic interpretation of a state; polynomial time is independent of its index. -/
structure RealizesPotentialState {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st : PotentialStateData dim nv) (i : ℕ) : Prop where
  wn_eq : potentialVector u st.wn = C.w (i+1)
  d_eq : potentialVector u st.d = C.d i
  b_eq : potentialVector u st.b = C.a (i+1)
  v_eq : potentialVector u st.v = C.a (i+1) - C.a i
  h_eq : potentialValue fv st.h = C.f (C.y i) + C.g (C.y i)
  values_eq : ∀ f : Fin 3, potentialValue fv (st.values f) = potentialFunctionValues C i f

theorem potentialLocalState_realizes (C : CanonicalDrs H) {n i : ℕ} (hi : i < n) :
    RealizesPotentialState C (potentialBasis C n) (potentialValues C n)
      (potentialLocalState n C.lam i) i := by
  refine ⟨potentialWCoord_realizes C (by omega), potentialDCoord_realizes C hi,
    potentialBCoord_realizes C hi, potentialVCoord_realizes C hi,
    potentialHCoord_realizes C hi, ?_⟩
  intro f
  fin_cases f
  · simpa only [potentialLocalState, Matrix.cons_val_zero, potentialFunctionValues] using
      (potentialValue_unit (potentialValues C n) (show i < 3*n+1 by omega)).trans
        (potentialValues_x C (by omega : i ≤ n))
  · simpa only [potentialLocalState, Matrix.cons_val_one, Matrix.cons_val_zero,
      potentialFunctionValues] using
      (potentialValue_unit (potentialValues C n) (show i+1 < 3*n+1 by omega)).trans
        (potentialValues_x C (by omega : i+1 ≤ n))
  · simpa only [potentialLocalState, Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.cons_val_zero, potentialFunctionValues] using
      (potentialValue_unit (potentialValues C n) (show n+1+i < 3*n+1 by omega)).trans
        (potentialValues_fy C hi)

/-- The seven quadratic feature matrices, with symmetric cross terms. -/
noncomputable def potentialFeatureMatrix {dim nv : ℕ} (st : PotentialStateData dim nv)
    (f : Fin 7) (i j : Fin dim) : ℝ :=
  ![st.wn i * st.b j + st.wn j * st.b i,
    st.wn i * st.v j + st.wn j * st.v i,
    st.d i * st.b j + st.d j * st.b i,
    st.d i * st.v j + st.d j * st.v i,
    st.b i * st.b j, st.b i * st.v j + st.b j * st.v i,
    st.v i * st.v j] f

theorem potentialFeatureMatrix_realizes {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st : PotentialStateData dim nv) {i : ℕ}
    (hs : RealizesPotentialState C u fv st i) (f : Fin 7) :
    gramQuad (potentialFeatureMatrix st f) u = potentialFeatures C i f := by
  have hrank (a : Fin dim → ℝ) :
      gramQuad (fun r c => a r * a c) u = ‖potentialVector u a‖ ^ 2 := gramQuad_rank1 a u
  have hcross (a b : Fin dim → ℝ) :
      gramQuad (fun r c => a r * b c + a c * b r) u =
        2 * inner ℝ (potentialVector u a) (potentialVector u b) := gramQuad_sym_rank2 a b u
  unfold potentialFeatureMatrix
  fin_cases f <;> simp [potentialFeatures, hrank, hcross,
    hs.wn_eq, hs.d_eq, hs.b_eq, hs.v_eq]

/-- Function coefficients of the general potential before any polynomial expansion. -/
noncomputable def potentialTargetFunction {dim nv : ℕ} (st : PotentialStateData dim nv)
    (fval : Fin 3 → ℝ → ℝ → ℝ) (k lam : ℝ) (j : Fin nv) : ℝ :=
  2*k*lam*st.h j + ∑ f : Fin 3, fval f k lam * st.values f j

/-- Gram coefficients of the general seven-feature potential. -/
noncomputable def potentialTargetMatrix {dim nv : ℕ} (st : PotentialStateData dim nv)
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (k lam : ℝ) (i j : Fin dim) : ℝ :=
  st.wn i*st.wn j + k*lam*(k*lam+2*(1-lam))*(st.d i*st.d j)
    + ∑ f : Fin 7, coeff f k lam * potentialFeatureMatrix st f i j

theorem potentialValue_sum {nv m : ℕ} (fv : Fin nv → ℝ) (a : Fin m → Fin nv → ℝ) :
    potentialValue fv (fun j => ∑ f : Fin m, a f j) = ∑ f : Fin m, potentialValue fv (a f) := by
  simp only [potentialValue, Finset.sum_mul]
  exact Finset.sum_comm

theorem potentialGram_add {dim : ℕ} (u : Fin dim → H) (a b : Fin dim → Fin dim → ℝ) :
    gramQuad (fun i j => a i j + b i j) u = gramQuad a u + gramQuad b u := by
  simp only [gramQuad, gramQuadF, add_mul, Finset.sum_add_distrib]

theorem potentialGram_mul {dim : ℕ} (u : Fin dim → H) (c : ℝ) (a : Fin dim → Fin dim → ℝ) :
    gramQuad (fun i j => c * a i j) u = c * gramQuad a u := by
  simp only [gramQuad, gramQuadF, mul_assoc, Finset.mul_sum]

theorem potentialGram_sum {dim m : ℕ} (u : Fin dim → H) (a : Fin m → Fin dim → Fin dim → ℝ) :
    gramQuad (fun i j => ∑ f : Fin m, a f i j) u = ∑ f : Fin m, gramQuad (a f) u := by
  simp only [gramQuad, gramQuadF, Finset.sum_mul]
  calc
    _ = ∑ i : Fin dim, ∑ f : Fin m, ∑ j : Fin dim, a f i j * inner ℝ (u i) (u j) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Exact semantic target identity, valid for arbitrary coefficient functions. -/
theorem potentialTarget_realizes {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st : PotentialStateData dim nv) {i : ℕ}
    (hs : RealizesPotentialState C u fv st i)
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (fval : Fin 3 → ℝ → ℝ → ℝ) (k : ℝ) :
    potentialValue fv (potentialTargetFunction st fval k C.lam) +
      gramQuad (potentialTargetMatrix st coeff k C.lam) u = U_general_at C coeff fval k i := by
  unfold potentialTargetFunction potentialTargetMatrix
  rw [potentialValue_add, potentialValue_mul, potentialValue_sum,
    potentialGram_add, potentialGram_add, potentialGram_mul, potentialGram_sum]
  simp_rw [potentialValue_mul, potentialGram_mul,
    potentialFeatureMatrix_realizes C u fv st hs]
  have hnorm (a : Fin dim → ℝ) : gramQuad (fun r c => a r*a c) u =
      ‖potentialVector u a‖ ^ 2 := gramQuad_rank1 a u
  rw [hnorm, hnorm, hs.wn_eq, hs.d_eq, hs.h_eq]
  simp_rw [hs.values_eq]
  unfold U_general_at
  ring

/-- Gradient-correction matrix; `b-v` realizes the current gradient. -/
noncomputable def potentialCorrectionMatrix {dim nv : ℕ} (st : PotentialStateData dim nv)
    (delta : ℝ) (i j : Fin dim) : ℝ :=
  delta * ((st.b i-st.v i)*(st.b j-st.v j))

theorem potentialCorrectionMatrix_realizes {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st : PotentialStateData dim nv) {i : ℕ}
    (hs : RealizesPotentialState C u fv st i) (delta : ℝ) :
    gramQuad (potentialCorrectionMatrix st delta) u = delta * ‖C.a i‖ ^ 2 := by
  unfold potentialCorrectionMatrix
  rw [potentialGram_mul, gramQuad_rank1]
  change delta * ‖potentialVector u (fun j => st.b j-st.v j)‖ ^ 2 = _
  rw [potentialVector_sub, hs.b_eq, hs.v_eq, sub_sub_cancel]

/-- A target as separate function-value and Gram coefficient tables. -/
structure PotentialTargetData (dim nv : ℕ) where
  function : Fin nv → ℝ
  matrix : Fin dim → Fin dim → ℝ

noncomputable def PotentialTargetData.eval {dim nv : ℕ} (target : PotentialTargetData dim nv)
    (u : Fin dim → H) (fv : Fin nv → ℝ) : ℝ :=
  potentialValue fv target.function + gramQuad target.matrix u

noncomputable def PotentialTargetData.sub {dim nv : ℕ}
    (a b : PotentialTargetData dim nv) : PotentialTargetData dim nv where
  function j := a.function j - b.function j
  matrix i j := a.matrix i j - b.matrix i j

theorem PotentialTargetData.eval_sub {dim nv : ℕ} (a b : PotentialTargetData dim nv)
    (u : Fin dim → H) (fv : Fin nv → ℝ) :
    (a.sub b).eval u fv = a.eval u fv - b.eval u fv := by
  simp only [eval, sub, potentialValue, gramQuad, gramQuadF,
    sub_mul, Finset.sum_sub_distrib]
  ring

noncomputable def potentialEnergyTarget {dim nv : ℕ} (st : PotentialStateData dim nv)
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (fval : Fin 3 → ℝ → ℝ → ℝ)
    (k lam delta : ℝ) : PotentialTargetData dim nv where
  function := potentialTargetFunction st fval k lam
  matrix i j := potentialTargetMatrix st coeff k lam i j + potentialCorrectionMatrix st delta i j

theorem potentialEnergyTarget_realizes {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st : PotentialStateData dim nv) {i : ℕ}
    (hs : RealizesPotentialState C u fv st i)
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (fval : Fin 3 → ℝ → ℝ → ℝ) (k delta : ℝ) :
    (potentialEnergyTarget st coeff fval k C.lam delta).eval u fv =
      U_general_at C coeff fval k i + delta * ‖C.a i‖ ^ 2 := by
  dsimp only [PotentialTargetData.eval, potentialEnergyTarget]
  rw [potentialGram_add, ← add_assoc, potentialTarget_realizes C u fv st hs,
    potentialCorrectionMatrix_realizes C u fv st hs]

noncomputable def potentialInitialTarget {dim nv : ℕ} (w : Fin dim → ℝ) :
    PotentialTargetData dim nv where
  function _ := 0
  matrix i j := w i * w j

theorem potentialInitialTarget_eval {dim nv : ℕ} (w : Fin dim → ℝ)
    (u : Fin dim → H) (fv : Fin nv → ℝ) :
    (potentialInitialTarget w).eval u fv = ‖potentialVector u w‖ ^ 2 := by
  simp only [PotentialTargetData.eval, potentialInitialTarget, potentialValue,
    zero_mul, Finset.sum_const_zero, zero_add, gramQuad_rank1, potentialVector]

noncomputable def potentialObjectiveTarget {dim nv : ℕ} (st : PotentialStateData dim nv)
    (k lam : ℝ) : PotentialTargetData dim nv where
  function j := 4 * (1 + (k-1)*lam) * st.h j
  matrix _ _ := 0

theorem potentialObjectiveTarget_realizes {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st : PotentialStateData dim nv) {i : ℕ}
    (hs : RealizesPotentialState C u fv st i) (k : ℝ) :
    (potentialObjectiveTarget st k C.lam).eval u fv =
      4 * (1 + (k-1)*C.lam) * (C.f (C.y i) + C.g (C.y i)) := by
  change potentialValue fv (fun j => _ * st.h j) + gramQuad (fun _ _ => 0) u = _
  rw [potentialValue_mul, hs.h_eq]
  simp only [gramQuad, gramQuadF, zero_mul, Finset.sum_const_zero, add_zero]

/-- Startup target: initial squared distance minus the corrected potential. -/
theorem potential_startup_target_eq {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st : PotentialStateData dim nv) {i : ℕ}
    (hs : RealizesPotentialState C u fv st i) (w : Fin dim → ℝ)
    (hw : potentialVector u w = C.w 0)
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (fval : Fin 3 → ℝ → ℝ → ℝ) (k delta : ℝ) :
    ((potentialInitialTarget w).sub (potentialEnergyTarget st coeff fval k C.lam delta)).eval u fv =
      ‖C.w 0‖ ^ 2 - (U_general_at C coeff fval k i + delta * ‖C.a i‖ ^ 2) := by
  rw [PotentialTargetData.eval_sub, potentialInitialTarget_eval, hw,
    potentialEnergyTarget_realizes C u fv st hs]

/-- Bridge target: the difference of two consecutive corrected potentials. -/
theorem potential_bridge_target_eq {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st next : PotentialStateData dim nv) {i : ℕ}
    (hs : RealizesPotentialState C u fv st i)
    (hn : RealizesPotentialState C u fv next (i+1))
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (fval : Fin 3 → ℝ → ℝ → ℝ)
    (k delta nextDelta : ℝ) :
    ((potentialEnergyTarget st coeff fval k C.lam delta).sub
      (potentialEnergyTarget next coeff fval (k+1) C.lam nextDelta)).eval u fv =
      (U_general_at C coeff fval k i + delta * ‖C.a i‖ ^ 2) -
      (U_general_at C coeff fval (k+1) (i+1) + nextDelta * ‖C.a (i+1)‖ ^ 2) := by
  rw [PotentialTargetData.eval_sub, potentialEnergyTarget_realizes C u fv st hs,
    potentialEnergyTarget_realizes C u fv next hn]

/-- Descent target with arbitrary real tail time, so it also applies to every natural time. -/
theorem potential_descent_target_eq {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st next : PotentialStateData dim nv) {i : ℕ}
    (hs : RealizesPotentialState C u fv st i)
    (hn : RealizesPotentialState C u fv next (i+1))
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (fval : Fin 3 → ℝ → ℝ → ℝ) (k0 t : ℝ) :
    ((potentialEnergyTarget st coeff fval (k0+t) C.lam 0).sub
      (potentialEnergyTarget next coeff fval (k0+t+1) C.lam 0)).eval u fv =
      U_general_at C coeff fval (k0+t) i - U_general_at C coeff fval (k0+t+1) (i+1) := by
  simpa only [zero_mul, add_zero] using
    potential_bridge_target_eq C u fv st next hs hn coeff fval (k0+t) 0 0

/-- Terminal target: corrected potential minus the desired objective bound. -/
theorem potential_terminal_target_eq {dim nv : ℕ} (C : CanonicalDrs H)
    (u : Fin dim → H) (fv : Fin nv → ℝ) (st : PotentialStateData dim nv) {i : ℕ}
    (hs : RealizesPotentialState C u fv st i)
    (coeff : Fin 7 → ℝ → ℝ → ℝ) (fval : Fin 3 → ℝ → ℝ → ℝ) (k delta : ℝ) :
    ((potentialEnergyTarget st coeff fval k C.lam delta).sub
      (potentialObjectiveTarget st k C.lam)).eval u fv =
      (U_general_at C coeff fval k i + delta * ‖C.a i‖ ^ 2) -
      4 * (1 + (k-1)*C.lam) * (C.f (C.y i) + C.g (C.y i)) := by
  rw [PotentialTargetData.eval_sub, potentialEnergyTarget_realizes C u fv st hs,
    potentialObjectiveTarget_realizes C u fv st hs]

end DrsConjecture
