import DrsConjecture.PotentialPolyTarget

namespace DrsConjecture.PotentialPoly

local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul

/-- The redistributed energy used in bundle 04, including its gradient correction. -/
def redistributedEnergy (n idx : ℕ) (lo dl p q : ℚ) (k : Poly) (delta : ℚ) :
    Target (3*n+2) (3*n+1) where
  fn j :=
    let l := relaxation lo dl
    const 2 ⊠ k ⊠ l ⊠ const (hCoord n idx j)
      ⊞ k ⊠ (l ⊟ const (1/2)) ⊠ const (rationalPotentialUnit _ idx j)
      ⊞ k ⊠ const (1/2) ⊠ const (rationalPotentialUnit _ (idx+1) j)
      ⊟ k ⊠ l ⊠ const (rationalPotentialUnit _ (n+1+idx) j)
  gram i j :=
    let l := relaxation lo dl
    let kl := k ⊠ l
    let w := wCoord n lo dl (idx+1)
    let d := dCoord n idx
    let b := bCoord n idx
    let v := vCoord n idx
    w i ⊠ w j ⊞ kl ⊠ (kl ⊞ const 2 ⊠ (const 1 ⊟ l)) ⊠ const (d i*d j)
      ⊞ const p ⊠ (w i ⊠ const (b j) ⊞ w j ⊠ const (b i))
      ⊞ kl ⊠ const (1/2+p) ⊠ const (d i*b j+d j*b i)
      ⊞ k ⊠ const q ⊠ const (d i*v j+d j*v i)
      ⊞ k ⊠ const (1/2) ⊠ const (b i*v j+b j*v i)
      ⊞ const (delta * ((b i-v i)*(b j-v j)))

theorem realize_redistributedEnergy (n idx : ℕ) (lo dl p q : ℚ)
    (k : Poly) (delta : ℚ) (t s : ℝ) :
    (redistributedEnergy n idx lo dl p q k delta).realize t s =
      potentialEnergyTarget (potentialLocalState n ((lo:ℝ)+s*dl) idx)
        (redistributedCoefficients p q) sharedFunctionCoefficients
        (eval k t s) ((lo:ℝ)+s*dl) delta := by
  unfold Target.realize potentialEnergyTarget
  congr 1
  · funext j
    simp [redistributedEnergy, potentialTargetFunction, potentialLocalState,
      sharedFunctionCoefficients, Fin.sum_univ_succ, eval_add, eval_mul, eval_sub, eval_const]
    ring
  · funext i j
    simp [redistributedEnergy, potentialTargetMatrix, potentialCorrectionMatrix,
      potentialLocalState, potentialFeatureMatrix, redistributedCoefficients,
      Fin.sum_univ_succ, eval_add, eval_mul, eval_sub, eval_const]
    ring

end DrsConjecture.PotentialPoly
