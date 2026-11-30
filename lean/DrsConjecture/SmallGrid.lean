import DrsConjecture.SmallTriangular

namespace DrsConjecture.SmallNumerics

abbrev RationalInterval := ℚ × ℚ
abbrev RationalTimeInterval := ℚ × Option ℚ

def checkPrefixGeometry (cells : List RationalInterval) : Bool :=
  cells.all fun cell => decide (0 < cell.1 ∧ cell.1 ≤ cell.2 ∧ cell.2 ≤ (65/64)*cell.1)

theorem checkPrefixGeometry_sound (cells : List RationalInterval)
    (h : checkPrefixGeometry cells = true) (cell : RationalInterval) (hc : cell ∈ cells) :
    0 < cell.1 ∧ cell.1 ≤ cell.2 ∧ cell.2 ≤ (65/64)*cell.1 := by
  exact of_decide_eq_true (List.all_eq_true.mp h cell hc)

def checkClosedCover (lo hi : ℚ) : List RationalInterval → Bool
  | [] => false
  | (a, b) :: rest => decide (a ≤ lo ∧ lo ≤ b) &&
      (decide (hi ≤ b) || checkClosedCover b hi rest)

theorem checkClosedCover_sound (lo hi : ℚ) (cells : List RationalInterval)
    (h : checkClosedCover lo hi cells = true) (x : ℝ)
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    ∃ cell ∈ cells, (cell.1 : ℝ) ≤ x ∧ x ≤ (cell.2 : ℝ) := by
  induction cells generalizing lo with
  | nil => simp [checkClosedCover] at h
  | cons cell rest ih =>
    rcases cell with ⟨a, b⟩
    simp only [checkClosedCover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have ha : (a : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h.1.1
    by_cases hb : x ≤ (b : ℝ)
    · exact ⟨(a, b), by simp, ha.trans hlo, hb⟩
    · have hnext : checkClosedCover b hi rest = true := by
        rcases h.2 with hh | hh
        · have hh' : (hi : ℝ) ≤ (b : ℝ) := by exact_mod_cast hh
          exact False.elim (hb (hhi.trans hh'))
        · exact hh
      obtain ⟨cell, hc, hl, hu⟩ := ih b hnext (le_of_not_ge hb)
      exact ⟨cell, by simp [hc], hl, hu⟩

def checkTimeCover (lo : ℚ) : List RationalTimeInterval → Bool
  | [] => false
  | (a, none) :: _ => decide (a ≤ lo)
  | (a, some b) :: rest => decide (a ≤ lo ∧ lo ≤ b) && checkTimeCover b rest

theorem checkTimeCover_sound (lo : ℚ) (cells : List RationalTimeInterval)
    (h : checkTimeCover lo cells = true) (x : ℝ) (hlo : (lo : ℝ) ≤ x) :
    ∃ cell ∈ cells, (cell.1 : ℝ) ≤ x ∧
      (∀ b, cell.2 = some b → x ≤ (b : ℝ)) := by
  induction cells generalizing lo with
  | nil => simp [checkTimeCover] at h
  | cons cell rest ih =>
    rcases cell with ⟨a, right⟩
    cases right with
    | none =>
      have ha : a ≤ lo := by simpa [checkTimeCover] using h
      have har : (a : ℝ) ≤ (lo : ℝ) := by exact_mod_cast ha
      exact ⟨(a, none), by simp, har.trans hlo, by simp⟩
    | some b =>
      simp only [checkTimeCover, Bool.and_eq_true, decide_eq_true_eq] at h
      have ha : (a : ℝ) ≤ (lo : ℝ) := by exact_mod_cast h.1.1
      by_cases hb : x ≤ (b : ℝ)
      · refine ⟨(a, some b), by simp, ha.trans hlo, ?_⟩
        intro c hc
        cases hc
        exact hb
      · obtain ⟨cell, hc, hl, hu⟩ := ih b h.2 (le_of_not_ge hb)
        exact ⟨cell, by simp [hc], hl, hu⟩

def closedIntervals : List ℚ → List RationalInterval
  | a :: b :: rest => (a, b) :: closedIntervals (b :: rest)
  | _ => []

def timeIntervals : List ℚ → List RationalTimeInterval
  | [] => []
  | [a] => [(a, none)]
  | a :: b :: rest => (a, some b) :: timeIntervals (b :: rest)

def triangularBandInput (r c tau lo hi : ℚ) (time : RationalTimeInterval) : TriangularInput :=
  ⟨r, lo, hi, time.1, time.2, c, tau⟩

def checkTriangularBandRow (r c tau lo hi bound : ℚ) (times : List RationalTimeInterval) : Bool :=
  times.all fun time => checkTriangularLe (triangularBandInput r c tau lo hi time) bound

theorem checkTriangularBandRow_sound (r c tau lo hi bound : ℚ)
    (times : List RationalTimeInterval)
    (h : checkTriangularBandRow r c tau lo hi bound times = true)
    (time : RationalTimeInterval) (ht : time ∈ times) :
    ∃ q, triangularBudget (triangularBandInput r c tau lo hi time) = some q ∧ q ≤ bound := by
  apply checkTriangularLe_sound
  exact List.all_eq_true.mp h time ht

def triangularPrefixInput (r c tau : ℚ) (k : ℕ) (cell : RationalInterval) : TriangularInput :=
  ⟨r, cell.1, cell.2, (k : ℚ) * cell.1, some ((k : ℚ) * cell.2), c, tau⟩

def checkTriangularPrefix (r c tau bound : ℚ) (k : ℕ) (cells : List RationalInterval) : Bool :=
  cells.all fun cell => checkTriangularLe (triangularPrefixInput r c tau k cell) bound

theorem checkTriangularPrefix_sound (r c tau bound : ℚ) (k : ℕ)
    (cells : List RationalInterval) (h : checkTriangularPrefix r c tau bound k cells = true)
    (cell : RationalInterval) (hc : cell ∈ cells) :
    ∃ q, triangularBudget (triangularPrefixInput r c tau k cell) = some q ∧ q ≤ bound := by
  apply checkTriangularLe_sound
  exact List.all_eq_true.mp h cell hc

def TriangularInput.Contains (p : TriangularInput) (lam time : ℝ) : Prop :=
  (p.lo : ℝ) ≤ lam ∧ lam ≤ (p.hi : ℝ) ∧ (p.left : ℝ) ≤ time ∧
    (∀ right, p.right = some right → time ≤ (right : ℝ))

/-- Continuous coverage and the finite budget certificates combine without
any rounding of the requested real relaxation or real time. -/
theorem triangularBandCover_sound (r c tau lo hi bound : ℚ)
    (lambdaCells : List RationalInterval) (times : List RationalTimeInterval)
    (hlambda : checkClosedCover lo hi lambdaCells = true)
    (htime : checkTimeCover 0 times = true)
    (hchecked : ∀ cell ∈ lambdaCells,
      checkTriangularBandRow r c tau cell.1 cell.2 bound times = true)
    (lam time : ℝ) (hlo : (lo : ℝ) ≤ lam) (hhi : lam ≤ (hi : ℝ)) (ht : 0 ≤ time) :
    ∃ cell ∈ lambdaCells, ∃ tc ∈ times,
      (triangularBandInput r c tau cell.1 cell.2 tc).Contains lam time ∧
      ∃ q, triangularBudget (triangularBandInput r c tau cell.1 cell.2 tc) = some q ∧ q ≤ bound := by
  obtain ⟨cell, hc, ha, hb⟩ := checkClosedCover_sound lo hi lambdaCells hlambda lam hlo hhi
  obtain ⟨tc, htc, hleft, hright⟩ := checkTimeCover_sound 0 times htime time (by simpa using ht)
  refine ⟨cell, hc, tc, htc, ⟨ha, hb, hleft, hright⟩, ?_⟩
  exact checkTriangularBandRow_sound r c tau cell.1 cell.2 bound times (hchecked cell hc) tc htc

theorem triangularPrefixCover_sound (r c tau lo hi bound : ℚ) (k : ℕ)
    (cells : List RationalInterval) (hcover : checkClosedCover lo hi cells = true)
    (hchecked : checkTriangularPrefix r c tau bound k cells = true)
    (lam : ℝ) (hlo : (lo : ℝ) ≤ lam) (hhi : lam ≤ (hi : ℝ)) :
    ∃ cell ∈ cells,
      (triangularPrefixInput r c tau k cell).Contains lam ((k : ℝ) * lam) ∧
      ∃ q, triangularBudget (triangularPrefixInput r c tau k cell) = some q ∧ q ≤ bound := by
  obtain ⟨cell, hc, ha, hb⟩ := checkClosedCover_sound lo hi cells hcover lam hlo hhi
  refine ⟨cell, hc, ?_, checkTriangularPrefix_sound r c tau bound k cells hchecked cell hc⟩
  refine ⟨ha, hb, ?_, ?_⟩
  · change (((k : ℚ) * cell.1 : ℚ) : ℝ) ≤ (k : ℝ) * lam
    push_cast
    exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg k)
  · intro right hr
    cases hr
    push_cast
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)

end DrsConjecture.SmallNumerics
