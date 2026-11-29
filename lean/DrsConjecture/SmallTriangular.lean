import DrsConjecture.SmallNumerics

/-! Rational implementation of the triangular budget. Failure to satisfy any
local positivity or tail condition returns `none`, rather than a numerical
bound. The implementation follows `verifier.small_relaxation.triangular_budget`.
The checked budget is a numerical ingredient; trajectory estimates are proved
separately. -/

namespace DrsConjecture.SmallNumerics

structure TriangularInput where
  r : ℚ
  lo : ℚ
  hi : ℚ
  left : ℚ
  right : Option ℚ
  c : ℚ
  tau : ℚ
  deriving DecidableEq

def TriangularInput.last (p : TriangularInput) : ℕ :=
  ⌊p.right.getD 128 / p.lo⌋₊

structure TriangularState where
  j : ℕ := 1
  diag : ℚ := 0
  z : ℚ := 0
  zright : ℚ := 0
  cap : ℚ := 0
  sb : ℚ := 0
  sd : ℚ := 0
  deriving DecidableEq

def triangularInitial : TriangularState := {}

structure TriangularWeights where
  stop : ℕ
  hmin : ℚ
  w : ℚ
  beta : ℚ
  p : ℚ
  deriving DecidableEq

def triangularBetaBase (p : TriangularInput) (t : ℚ) : ℚ :=
  let slope := (1 + 1 / p.r) * p.c / p.tau
  2 * t / p.r - 2 + (1 + 1 / p.r) * max 0 (p.c - slope * t / (1 + 1 / p.r))

def triangularStop (p : TriangularInput) (j : ℕ) : ℕ :=
  let t := ((j - 1 : ℕ) : ℚ) * p.lo
  if t < p.tau then j else min p.last (max j (65 * j / 64))

def triangularTheta (p : TriangularInput) (w hmin : ℚ) : ℚ :=
  if w = 0 then 0 else if p.tau ≤ 2 + 2 * p.left then
    min (p.c / (2 + 2 * p.left)) (w / hmin) else p.c / 2

def triangularWeights (p : TriangularInput) (j : ℕ) : TriangularWeights := Id.run do
  let t := ((j - 1 : ℕ) : ℚ) * p.lo
  let stop := triangularStop p j
  let endT := ((stop - 1 : ℕ) : ℚ) * p.hi
  let hmin := max (2 + p.left) (2 + 2 * p.left - endT)
  let w := p.c * max 0 (1 - t / p.tau)
  let theta := triangularTheta p w hmin
  let beta := min (min (triangularBetaBase p t) (triangularBetaBase p endT))
      (triangularBetaBase p (min (max t p.tau) endT)) + (2 - theta) * p.lo / (2 * p.r)
  let slope := 2 - p.hi - 2 * p.r / (2 - theta)
  let dissipation := 2 - 2 * p.hi + slope * (if 0 ≤ slope then (j : ℚ) * p.lo
    else min ((stop : ℚ) * p.hi) (p.right.getD ((stop : ℚ) * p.hi)))
  return ⟨stop, hmin, w, beta, dissipation⟩

def triangularNext (p : TriangularInput) (st : TriangularState)
    (w : TriangularWeights) : TriangularState := Id.run do
  let width : ℚ := (w.stop - st.j + 1 : ℕ)
  let sb := upper (st.sb + width * st.z / ((st.j : ℚ) * w.beta))
  let add := w.w ^ 2 * (st.j : ℚ) * p.hi ^ 2 / w.beta
  let z := if w.w = 0 then st.z else upper (st.z + add / w.hmin ^ 2)
  let cap := if w.w = 0 then st.cap else upper (st.cap + add)
  let diag := if w.w = 0 then st.diag else max st.diag (w.w * p.hi / (w.hmin * w.beta))
  let zright := match p.right with
    | none => st.zright
    | some right => if w.w = 0 then st.zright else
        upper (st.zright + add / (2 + 2 * right - ((st.j - 1 : ℕ) : ℚ) * p.lo) ^ 2)
  let ratio := match p.right with
    | none => cap
    | some right => min cap (zright * (2 + 2 * right - (st.j : ℚ) * p.lo) ^ 2)
  return ⟨w.stop + 1, diag, z, zright, cap, sb,
    upper (st.sd + width * ratio / ((st.j : ℚ) * w.p))⟩

def triangularRun (p : TriangularInput) : ℕ → TriangularState → Option TriangularState
  | 0, st => if p.last < st.j then some st else none
  | fuel + 1, st =>
    if p.last < st.j then some st else
      let w := triangularWeights p st.j
      if 0 < w.beta ∧ 0 < w.p then
        triangularRun p fuel (triangularNext p st w)
      else none

/-- Every successful run records positive local interpolation and dissipation
weights and exactly the outward-rounded state transitions. -/
inductive TriangularRunValid (p : TriangularInput) : TriangularState → TriangularState → Prop
  | done (st) (h : p.last < st.j) : TriangularRunValid p st st
  | step (st out) (hactive : ¬ p.last < st.j)
      (hb : 0 < (triangularWeights p st.j).beta)
      (hp : 0 < (triangularWeights p st.j).p)
      (tail : TriangularRunValid p (triangularNext p st (triangularWeights p st.j)) out) :
      TriangularRunValid p st out

theorem triangularRun_sound (p : TriangularInput) (fuel : ℕ) (st out : TriangularState)
    (h : triangularRun p fuel st = some out) : TriangularRunValid p st out := by
  induction fuel generalizing st with
  | zero =>
    simp only [triangularRun] at h
    split at h
    · cases h
      exact .done _ ‹_›
    · contradiction
  | succ fuel ih =>
    simp only [triangularRun] at h
    split at h
    · cases h
      exact .done _ ‹_›
    · split at h
      · exact .step st out ‹_› ‹_ ∧ _›.1 ‹_ ∧ _›.2 (ih _ h)
      · contradiction

def triangularTailValid (p : TriangularInput) : Prop :=
  ((p.last - 1 : ℕ) : ℚ) * p.lo ≥ p.tau ∧
  (p.last : ℚ) * p.lo ≥ 2 * p.r + 2 * p.lo ∧ 0 < 2 - p.hi - p.r

instance (p : TriangularInput) : Decidable (triangularTailValid p) := inferInstanceAs
  (Decidable (_ ∧ _ ∧ _))

def triangularTail (p : TriangularInput) (st : TriangularState) : TriangularState :=
  match p.right with
  | some _ => st
  | none => {st with
      sd := st.sd + st.cap / ((2 - p.hi - p.r) * p.lo * (p.last : ℚ))
      sb := st.sb + st.z * p.r / (p.lo * (p.last : ℚ))}

def triangularFinal (p : TriangularInput) (st : TriangularState) : ℚ :=
  upper (st.diag + upperSqrt (st.sb / 2) + st.z / (4 * kappa (max p.left p.lo) p.r) + st.sd / 4)

def triangularBudget (p : TriangularInput) : Option ℚ := do
  if p.last = 0 then return 0
  let st ← triangularRun p (p.last + 1) triangularInitial
  if p.right.isNone ∧ ¬ triangularTailValid p then none else do
    let out := triangularTail p st
    if 0 < kappa (max p.left p.lo) p.r ∧ 0 ≤ out.sb / 2 then
      some (triangularFinal p out)
    else none

def checkTriangular (p : TriangularInput) : Bool :=
  match triangularBudget p with
  | none => false
  | some q => decide (q < 1)

def checkTriangularLe (p : TriangularInput) (bound : ℚ) : Bool :=
  match triangularBudget p with
  | none => false
  | some q => decide (q ≤ bound)

theorem checkTriangularLe_sound (p : TriangularInput) (bound : ℚ)
    (h : checkTriangularLe p bound = true) :
    ∃ q : ℚ, triangularBudget p = some q ∧ q ≤ bound := by
  unfold checkTriangularLe at h
  split at h
  · contradiction
  · exact ⟨_, ‹_›, of_decide_eq_true h⟩

theorem checkTriangular_sound (p : TriangularInput) (h : checkTriangular p = true) :
    ∃ q : ℚ, triangularBudget p = some q ∧ q < 1 := by
  unfold checkTriangular at h
  split at h
  · contradiction
  · exact ⟨_, ‹_›, of_decide_eq_true h⟩

theorem triangularFinal_real_bound (p : TriangularInput) (st : TriangularState) :
    (st.diag : ℝ) + Real.sqrt ((st.sb : ℝ) / 2) +
      (st.z : ℝ) / (4 * (kappa (max p.left p.lo) p.r : ℝ)) + (st.sd : ℝ) / 4 ≤
        (triangularFinal p st : ℝ) := by
  unfold triangularFinal
  have hroot := real_sqrt_le_upperSqrt (st.sb / 2)
  have hout := real_le_upper
    (st.diag + upperSqrt (st.sb / 2) + st.z / (4 * kappa (max p.left p.lo) p.r) + st.sd / 4)
  push_cast at hroot hout ⊢
  linarith

noncomputable def triangularRealFinal (p : TriangularInput) (st : TriangularState) : ℝ :=
  (st.diag : ℝ) + Real.sqrt ((st.sb : ℝ) / 2) +
    (st.z : ℝ) / (4 * (kappa (max p.left p.lo) p.r : ℝ)) + (st.sd : ℝ) / 4

/-- A successful numerical result bounds the actual real final expression.
The witness includes all local weight checks and the tail hypotheses. -/
theorem triangularBudget_real_sound (p : TriangularInput) (q : ℚ)
    (hq : triangularBudget p = some q) :
    p.last = 0 ∨ ∃ st,
      TriangularRunValid p triangularInitial st ∧
      (p.right.isNone = true → triangularTailValid p) ∧
      0 < kappa (max p.left p.lo) p.r ∧
      0 ≤ (triangularTail p st).sb / 2 ∧
      triangularRealFinal p (triangularTail p st) ≤ (q : ℝ) := by
  by_cases hz : p.last = 0
  · exact Or.inl hz
  right
  cases hr : triangularRun p (p.last + 1) triangularInitial with
  | none => simp [triangularBudget, hz, hr] at hq
  | some st =>
    by_cases ht : p.right.isNone ∧ ¬ triangularTailValid p
    · simp [triangularBudget, hz, hr, ht] at hq
    by_cases hf : 0 < kappa (max p.left p.lo) p.r ∧ 0 ≤ (triangularTail p st).sb / 2
    · have heq : triangularFinal p (triangularTail p st) = q := by
        have hh : (p.right = none → triangularTailValid p) ∧
            triangularFinal p (triangularTail p st) = q := by
          simpa [triangularBudget, hz, hr, hf] using hq
        exact hh.2
      refine ⟨st, triangularRun_sound p _ _ _ hr, ?_, hf.1, hf.2, ?_⟩
      · intro hn
        by_contra hbad
        exact ht ⟨hn, hbad⟩
      · rw [← heq]
        exact triangularFinal_real_bound p (triangularTail p st)
    · simp [triangularBudget, hz, hr, hf] at hq

theorem checkTriangular_real_sound (p : TriangularInput) (h : checkTriangular p = true) :
    p.last = 0 ∨ ∃ st,
      TriangularRunValid p triangularInitial st ∧
      (p.right.isNone = true → triangularTailValid p) ∧
      0 < kappa (max p.left p.lo) p.r ∧
      0 ≤ (triangularTail p st).sb / 2 ∧
      triangularRealFinal p (triangularTail p st) < 1 := by
  obtain ⟨q, hq, hlt⟩ := checkTriangular_sound p h
  rcases triangularBudget_real_sound p q hq with hz | ⟨st, hr, ht, hk, hs, hf⟩
  · exact Or.inl hz
  · right
    have hc : (q : ℝ) < 1 := by exact_mod_cast hlt
    exact ⟨st, hr, ht, hk, hs, hf.trans_lt hc⟩

end DrsConjecture.SmallNumerics
