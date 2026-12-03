import DrsConjecture.PotentialPolyTarget

namespace DrsConjecture.PotentialPoly
local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul

/-- A coefficient affine separately in relaxation and iteration. -/
structure AffineWeight where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def AffineWeight.poly (v : AffineWeight) (k l : Poly) :=
  const v.a ⊞ const v.b ⊠ l ⊞ k ⊠ (const v.c ⊞ const v.d ⊠ l)

noncomputable def weightValue {n} (v : Fin n → AffineWeight) (i : Fin n) (k l : ℝ) :=
  (v i).a + (v i).b * l + k * ((v i).c + (v i).d * l)

def unifiedEnergy (n idx : ℕ) (lo dl : ℚ) (c : Fin 7 → AffineWeight) (f : Fin 3 → AffineWeight)
    (k : Poly) : Target (3*n+2) (3*n+1) where
  fn j :=
    let l := relaxation lo dl
    let h := fun i => (f i).poly k l
    const 2 ⊠ k ⊠ l ⊠ const (hCoord n idx j)
      ⊞ h 0 ⊠ const (rationalPotentialUnit _ idx j)
      ⊞ h 1 ⊠ const (rationalPotentialUnit _ (idx+1) j)
      ⊞ h 2 ⊠ const (rationalPotentialUnit _ (n+1+idx) j)
  gram i j :=
    let l := relaxation lo dl
    let kl := k ⊠ l
    let h := fun a => (c a).poly k l
    let w := wCoord n lo dl (idx+1)
    let d := dCoord n idx
    let b := bCoord n idx
    let v := vCoord n idx
    w i ⊠ w j ⊞ kl ⊠ (kl ⊞ const 2 ⊠ (const 1 ⊟ l)) ⊠ const (d i * d j)
      ⊞ h 0 ⊠ (w i ⊠ const (b j) ⊞ w j ⊠ const (b i))
      ⊞ h 1 ⊠ (w i ⊠ const (v j) ⊞ w j ⊠ const (v i))
      ⊞ h 2 ⊠ const (d i*b j + d j*b i)
      ⊞ h 3 ⊠ const (d i*v j + d j*v i)
      ⊞ h 4 ⊠ const (b i*b j)
      ⊞ h 5 ⊠ const (b i*v j + b j*v i)
      ⊞ h 6 ⊠ const (v i*v j)

theorem unifiedEnergy_eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : CanonicalDrs H) {n idx : ℕ} (hi : idx < n) (lo dl : ℚ)
    (c : Fin 7 → AffineWeight) (f : Fin 3 → AffineWeight) (k : Poly) (t s : ℝ)
    (hl : (lo:ℝ)+s*dl = C.lam) :
    ((unifiedEnergy n idx lo dl c f k).realize t s).eval (potentialBasis C n) (potentialValues C n) =
      U_general_at C (weightValue c) (weightValue f) (eval k t s) idx := by
  have h : (unifiedEnergy n idx lo dl c f k).realize t s =
      potentialEnergyTarget (potentialLocalState n ((lo:ℝ)+s*dl) idx) (weightValue c)
        (weightValue f) (eval k t s) ((lo:ℝ)+s*dl) 0 := by
    unfold Target.realize potentialEnergyTarget
    congr 1
    · funext j
      simp [unifiedEnergy, AffineWeight.poly, weightValue, potentialTargetFunction,
        potentialLocalState, Fin.sum_univ_succ]
      ring
    · funext i j
      simp [unifiedEnergy, AffineWeight.poly, weightValue, potentialTargetMatrix,
        potentialCorrectionMatrix, potentialLocalState, potentialFeatureMatrix, Fin.sum_univ_succ]
      ring
  rw [h, hl, potentialEnergyTarget_realizes C _ _ _ (potentialLocalState_realizes C hi)]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem initial_eval (C : CanonicalDrs H) (n : ℕ) (t s : ℝ) :
    ((initial n).realize t s).eval (potentialBasis C n) (potentialValues C n) = ‖C.w 0‖^2 := by
  rw [realize_initial, potentialInitialTarget_eval,
    potentialVector_unit _ (by omega : 0 < 3*n+2), potentialBasis_zero]

theorem objective_eval (C : CanonicalDrs H) {n idx : ℕ} (hi : idx < n)
    (lo dl : ℚ) (k : Poly) (t s : ℝ)
    (hl : (lo:ℝ) + s*(dl:ℝ) = C.lam) :
    ((objective n idx k (relaxation lo dl)).realize t s).eval
      (potentialBasis C n) (potentialValues C n) =
      4*(1+(eval k t s-1)*C.lam)*(C.f (C.y idx)+C.g (C.y idx)) := by
  rw [realize_objective, eval_relaxation, hl,
    potentialObjectiveTarget_realizes C _ _ _ (potentialLocalState_realizes C hi)]

end DrsConjecture.PotentialPoly
