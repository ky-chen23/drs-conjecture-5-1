import DrsConjecture.PotentialPoly
import DrsConjecture.PotentialTarget
import DrsConjecture.PotentialRationalRows

namespace DrsConjecture.PotentialPoly

local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul

/-- Polynomial coefficients of the energy on the full local trajectory basis. -/
structure Target (n v : ℕ) where
  fn : Fin v → Poly
  gram : Fin n → Fin n → Poly

noncomputable def Target.realize {n v} (P : Target n v) (t s : ℝ) : PotentialTargetData n v where
  function j := eval (P.fn j) t s
  matrix i j := eval (P.gram i j) t s

def Target.diff {n v} (P Q : Target n v) : Target n v where
  fn i := P.fn i ⊟ Q.fn i
  gram i j := P.gram i j ⊟ Q.gram i j

theorem Target.realize_diff {n v} (P Q : Target n v) (t s : ℝ) :
    (P.diff Q).realize t s = (P.realize t s).sub (Q.realize t s) := by
  simp only [Target.diff, Target.realize, PotentialTargetData.sub, eval_sub]

def relaxation (lo dl : ℚ) := const lo ⊞ (varS ⊠ const dl)

def wCoord (n : ℕ) (lo dl : ℚ) (k : ℕ) (j : Fin (3*n+2)) :=
  const (rationalPotentialW0 n lo k j) ⊞ (varS ⊠ const (rationalPotentialW1 n dl k j))

def dCoord (n k : ℕ) (j : Fin (3*n+2)) : ℚ :=
  (1/2) * (rationalPotentialUnit _ (1+k) j + rationalPotentialUnit _ (n+2+k) j)

def bCoord (n k : ℕ) (j : Fin (3*n+2)) : ℚ :=
  (1/2) * rationalPotentialUnit _ (1+(k+1)) j

def vCoord (n k : ℕ) (j : Fin (3*n+2)) : ℚ :=
  bCoord n k j - (1/2) * rationalPotentialUnit _ (1+k) j

def hCoord (n k : ℕ) (j : Fin (3*n+1)) : ℚ :=
  (1/2) * (rationalPotentialUnit _ (n+1+k) j + rationalPotentialUnit _ (2*n+1+k) j)

@[simp] theorem eval_relaxation (lo dl : ℚ) (t s : ℝ) :
    eval (relaxation lo dl) t s = (lo : ℝ) + s * (dl : ℝ) := by
  simp only [relaxation, eval_add, eval_mul, eval_const, eval_varS]

@[simp] theorem eval_wCoord (n : ℕ) (lo dl : ℚ) (k : ℕ) (j : Fin (3*n+2)) (t s : ℝ) :
    eval (wCoord n lo dl k j) t s = potentialWCoord n ((lo:ℝ) + s * dl) k j := by
  simpa only [wCoord, eval_add, eval_mul, eval_const, eval_varS] using
    rationalPotentialW_eval n lo dl k s j

@[simp] theorem cast_dCoord (n k : ℕ) (j : Fin (3*n+2)) :
    (dCoord n k j : ℝ) = potentialDCoord n k j := by
  simp [dCoord, potentialDCoord]

@[simp] theorem cast_bCoord (n k : ℕ) (j : Fin (3*n+2)) :
    (bCoord n k j : ℝ) = potentialBCoord n k j := by
  simp [bCoord, potentialBCoord]

@[simp] theorem cast_vCoord (n k : ℕ) (j : Fin (3*n+2)) :
    (vCoord n k j : ℝ) = potentialVCoord n k j := by
  simp [vCoord, potentialVCoord]

@[simp] theorem cast_hCoord (n k : ℕ) (j : Fin (3*n+1)) :
    (hCoord n k j : ℝ) = potentialHCoord n k j := by
  simp [hCoord, potentialHCoord]

def initial (n : ℕ) : Target (3*n+2) (3*n+1) where
  fn _ := const 0
  gram i j := const (rationalPotentialUnit _ 0 i * rationalPotentialUnit _ 0 j)

theorem realize_initial (n : ℕ) (t s : ℝ) :
    (initial n).realize t s = potentialInitialTarget (potentialUnit (3*n+2) 0) := by
  simp [initial, Target.realize, potentialInitialTarget, eval_const]

def objective (n idx : ℕ) (k l : Poly) : Target (3*n+2) (3*n+1) where
  fn j := const 4 ⊠ (const 1 ⊞ (k ⊟ const 1) ⊠ l) ⊠ const (hCoord n idx j)
  gram _ _ := const 0

theorem realize_objective (n idx : ℕ) (k l : Poly) (t s : ℝ) :
    (objective n idx k l).realize t s =
      potentialObjectiveTarget (potentialLocalState n (eval l t s) idx) (eval k t s) (eval l t s) := by
  simp [objective, Target.realize, potentialObjectiveTarget, potentialLocalState,
    eval_add, eval_mul, eval_sub, eval_const]

/-- The seven terms use the same ordering as `potentialFeatureMatrix`. -/
def overEnergy (n idx : ℕ) (lo dl : ℚ) (k : Poly) (delta : ℚ) : Target (3*n+2) (3*n+1) where
  fn j := const 2 ⊠ k ⊠ relaxation lo dl ⊠ const (hCoord n idx j)
  gram i j :=
    let l := relaxation lo dl
    let kl := k ⊠ l
    let w := wCoord n lo dl (idx+1)
    let d := dCoord n idx
    let b := bCoord n idx
    let v := vCoord n idx
    w i ⊠ w j ⊞ kl ⊠ (kl ⊞ const 2 ⊠ (const 1 ⊟ l)) ⊠ const (d i * d j)
      ⊞ const (-1/2) ⊠ (w i ⊠ const (b j) ⊞ w j ⊠ const (b i))
      ⊞ const (-1/8) ⊠ (w i ⊠ const (v j) ⊞ w j ⊠ const (v i))
      ⊞ (const (7/8) ⊞ kl ⊠ const (1/2)) ⊠ const (d i*b j + d j*b i)
      ⊞ (const (-23/8) ⊞ k ⊠ const (3/2)) ⊠ const (d i*v j + d j*v i)
      ⊞ (const 2 ⊟ k ⊠ const (3/8)) ⊠ const (b i*b j)
      ⊞ (const (-15/8) ⊞ k ⊠ const (3/8)) ⊠ const (b i*v j + b j*v i)
      ⊞ const (17/4) ⊠ const (v i*v j)
      ⊞ const (delta * ((b i-v i)*(b j-v j)))

theorem realize_overEnergy (n idx : ℕ) (lo dl : ℚ) (k : Poly) (delta : ℚ) (t s : ℝ) :
    (overEnergy n idx lo dl k delta).realize t s =
      potentialEnergyTarget (potentialLocalState n ((lo:ℝ)+s*dl) idx) overCoefficients
        (fun _ _ _ => 0) (eval k t s) ((lo:ℝ)+s*dl) delta := by
  unfold Target.realize potentialEnergyTarget
  congr 1
  · funext j
    simp [overEnergy, potentialTargetFunction, potentialLocalState, eval_mul, eval_const]
  · funext i j
    simp [overEnergy, potentialTargetMatrix, potentialCorrectionMatrix, potentialLocalState,
      potentialFeatureMatrix, overCoefficients, Fin.sum_univ_succ, eval_add, eval_mul,
      eval_sub, eval_const]
    ring

end DrsConjecture.PotentialPoly
