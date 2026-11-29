import DrsConjecture.PotentialRationalRows

namespace DrsConjecture

inductive PotentialPointTag where
  | origin
  | x (index : ℕ)
  | y (index : ℕ)
  deriving DecidableEq

def PotentialPointTag.valid (n : ℕ) (isF : Bool) : PotentialPointTag → Bool
  | .origin => true
  | .x i => isF && decide (i ≤ n)
  | .y i => decide (i < n)

def rationalLocalPoint (n : ℕ) (lo dl : ℚ) (isF : Bool) :
    PotentialPointTag → RationalPotentialPoint (3 * n + 2) (3 * n + 1)
  | .origin => rationalPotentialOrigin _ _
  | .x i => rationalPotentialX n lo dl i
  | .y i => if isF then rationalPotentialY n lo dl i else rationalPotentialG n lo dl i

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rationalLocalPoint_smooth (C : CanonicalDrs H) (n : ℕ) (lo dl : ℚ) (s : ℝ)
    (hlam : C.lam = (lo : ℝ) + s * (dl : ℝ)) (tag : PotentialPointTag)
    (hv : tag.valid n true = true) :
    ∃ x, RealizesSmoothPotentialPoint C (potentialBasis C n) (potentialValues C n)
      ((rationalLocalPoint n lo dl true tag).eval s) x := by
  cases tag with
  | origin =>
    refine ⟨0, ?_⟩
    simpa only [rationalLocalPoint, rationalPotentialOrigin_eval] using
      potentialOrigin_smooth C (potentialBasis C n) (potentialValues C n)
  | x i =>
    have hi : i ≤ n := by simpa [PotentialPointTag.valid] using hv
    refine ⟨C.x i, ?_⟩
    simpa only [rationalLocalPoint, rationalPotentialX_eval, ← hlam] using potentialXPoint_realizes C hi
  | y i =>
    have hi : i < n := by simpa [PotentialPointTag.valid] using hv
    refine ⟨C.y i, ?_⟩
    simpa only [rationalLocalPoint, ite_true, rationalPotentialY_eval, ← hlam] using potentialYPoint_realizes C hi

theorem rationalLocalPoint_subgrad (C : CanonicalDrs H) (n : ℕ) (lo dl : ℚ) (s : ℝ)
    (hlam : C.lam = (lo : ℝ) + s * (dl : ℝ)) (tag : PotentialPointTag)
    (hv : tag.valid n false = true) :
    ∃ x ξ, RealizesSubgradPotentialPoint C (potentialBasis C n) (potentialValues C n)
      ((rationalLocalPoint n lo dl false tag).eval s) x ξ := by
  cases tag with
  | origin =>
    refine ⟨0, 0, ?_⟩
    simpa only [rationalLocalPoint, rationalPotentialOrigin_eval] using
      potentialOrigin_subgrad C (potentialBasis C n) (potentialValues C n)
  | x i => simp [PotentialPointTag.valid] at hv
  | y i =>
    have hi : i < n := by simpa [PotentialPointTag.valid] using hv
    refine ⟨C.y i, C.ξ i, ?_⟩
    simpa only [rationalLocalPoint, Bool.false_eq_true, ite_false, rationalPotentialG_eval, ← hlam] using
      potentialGPoint_realizes C hi

def RationalPotentialPoint.project {m n mv nv : ℕ} (P : RationalPotentialPoint n nv)
    (e : Fin m ↪ Fin n) (v : Fin mv ↪ Fin nv) : RationalPotentialPoint m mv where
  position0 i := P.position0 (e i)
  position1 i := P.position1 (e i)
  gradient i := P.gradient (e i)
  value i := P.value (v i)

def potentialEmbeddingMem {m n : ℕ} (e : Fin m ↪ Fin n) (i : Fin n) : Bool :=
  (List.finRange m).any (fun j => e j == i)

theorem potentialEmbeddingMem_iff {m n : ℕ} (e : Fin m ↪ Fin n) (i : Fin n) :
    potentialEmbeddingMem e i = true ↔ i ∈ Set.range e := by
  simp [potentialEmbeddingMem, List.any_eq_true, Set.mem_range]

def checkRationalPointSupport {m n mv nv : ℕ} (P : RationalPotentialPoint n nv)
    (e : Fin m ↪ Fin n) (v : Fin mv ↪ Fin nv) : Bool :=
  (potentialFinAll n fun i => potentialEmbeddingMem e i ||
    decide (P.position0 i = 0 ∧ P.position1 i = 0 ∧ P.gradient i = 0)) &&
  (potentialFinAll nv fun i => potentialEmbeddingMem v i || decide (P.value i = 0))

theorem checkRationalPointSupport_sound {m n mv nv : ℕ} (P : RationalPotentialPoint n nv)
    (e : Fin m ↪ Fin n) (v : Fin mv ↪ Fin nv)
    (hc : checkRationalPointSupport P e v = true) (s : ℝ) :
    (∀ i, i ∉ Set.range e → (P.eval s).position i = 0) ∧
    (∀ i, i ∉ Set.range e → (P.eval s).gradient i = 0) ∧
    (∀ i, i ∉ Set.range v → (P.eval s).value i = 0) := by
  simp only [checkRationalPointSupport, Bool.and_eq_true, potentialFinAll_iff,
    Bool.or_eq_true, decide_eq_true_eq, potentialEmbeddingMem_iff] at hc
  have h : (∀ i, i ∉ Set.range e → P.position0 i = 0 ∧ P.position1 i = 0 ∧ P.gradient i = 0) ∧
      (∀ i, i ∉ Set.range v → P.value i = 0) :=
    ⟨fun i hi => (hc.1 i).resolve_left hi, fun i hi => (hc.2 i).resolve_left hi⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [RationalPotentialPoint.eval, (h.1 i hi).1, (h.1 i hi).2.1,
      Rat.cast_zero, mul_zero, add_zero]
  · intro i hi
    simp only [RationalPotentialPoint.eval, (h.1 i hi).2.2, Rat.cast_zero]
  · intro i hi
    simp only [RationalPotentialPoint.eval, h.2 i hi, Rat.cast_zero]

structure PotentialLocalRowSpec where
  isF : Bool
  left : PotentialPointTag
  right : PotentialPointTag

def checkLocalPotentialRow {m mv : ℕ} (n : ℕ) (lo dl rho scale : ℚ)
    (e : Fin m ↪ Fin (3 * n + 2)) (v : Fin mv ↪ Fin (3 * n + 1))
    (row0 row1 : Array ℤ) (offset : ℕ) (spec : PotentialLocalRowSpec) : Bool :=
  let P := rationalLocalPoint n lo dl spec.isF spec.left
  let Q := rationalLocalPoint n lo dl spec.isF spec.right
  spec.left.valid n spec.isF && spec.right.valid n spec.isF &&
    checkRationalPointSupport P e v && checkRationalPointSupport Q e v &&
    checkRationalPotentialRow row0 row1 offset scale (if spec.isF then 1 / (4 * rho) else 0)
      (P.project e v) (Q.project e v)

/-- Complete semantic connection of an exported, possibly projected integer
row to the canonical DRS trajectory. -/
theorem checkLocalPotentialRow_nonneg {m mv : ℕ} (C : CanonicalDrs H)
    (n : ℕ) (lo dl rho scale : ℚ) (hrho : C.r = (rho : ℝ)) (hscale : 0 ≤ (scale : ℝ))
    (e : Fin m ↪ Fin (3 * n + 2)) (v : Fin mv ↪ Fin (3 * n + 1))
    (row0 row1 : Array ℤ) (offset : ℕ) (spec : PotentialLocalRowSpec)
    (hc : checkLocalPotentialRow n lo dl rho scale e v row0 row1 offset spec = true)
    (s : ℝ) (hlam : C.lam = (lo : ℝ) + s * (dl : ℝ)) :
    0 ≤ potentialDot row0 offset (potentialAtoms (fun i => potentialValues C n (v i))
      (fun i => potentialBasis C n (e i))) +
      s * potentialDot row1 offset (potentialAtoms (fun i => potentialValues C n (v i))
        (fun i => potentialBasis C n (e i))) := by
  simp only [checkLocalPotentialRow, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hleft, hright⟩, hPs⟩, hQs⟩, hrow⟩ := hc
  rw [checkRationalPotentialRow_atoms row0 row1 offset scale _ _ _ hrow]
  apply mul_nonneg hscale
  obtain ⟨hp, hg, hf⟩ := checkRationalPointSupport_sound _ e v hPs s
  obtain ⟨qp, qg, qf⟩ := checkRationalPointSupport_sound _ e v hQs s
  cases hisF : spec.isF with
  | false =>
    rw [hisF] at hleft hright hp hg hf qp qg qf
    obtain ⟨x, ξ, hx⟩ := rationalLocalPoint_subgrad C n lo dl s hlam spec.left hleft
    obtain ⟨y, η, hy⟩ := rationalLocalPoint_subgrad C n lo dl s hlam spec.right hright
    simpa only [Bool.false_eq_true, ite_false, Rat.cast_zero] using
      potential_subgrad_row_nonneg C _ _ _ _ (hx.project e v hp hg hf) (hy.project e v qp qg qf)
  | true =>
    rw [hisF] at hleft hright hp hg hf qp qg qf
    obtain ⟨x, hx⟩ := rationalLocalPoint_smooth C n lo dl s hlam spec.left hleft
    obtain ⟨y, hy⟩ := rationalLocalPoint_smooth C n lo dl s hlam spec.right hright
    have hcurv : ((1 / (4 * rho) : ℚ) : ℝ) = 1 / (4 * C.r) := by
      simp only [Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat, hrho]
    simpa only [ite_true, hcurv] using
      potential_smooth_row_nonneg C _ _ _ _ (hx.project e v hp hg hf) (hy.project e v qp qg qf)

end DrsConjecture

