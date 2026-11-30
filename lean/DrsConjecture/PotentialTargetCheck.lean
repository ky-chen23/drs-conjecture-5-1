import DrsConjecture.PotentialPolyTarget
import DrsConjecture.PotentialProjection
import DrsConjecture.PotentialAtoms

namespace DrsConjecture.PotentialPoly

/-- Compare every coefficient of a semantic polynomial with one column of the
integer certificate. The support check justifies the finite bidegree cutoff. -/
def checkColumn (data : Array ℤ) (stride col : ℕ) (factor : ℤ) (p : Poly) : Bool :=
  let q := scale (factor : ℚ) p
  checkSupport q && decide (∀ a b : Fin 3,
    coeff q a.val b.val = (arrGetInt data ((a.val*3+b.val)*stride+col) : ℚ))

theorem checkColumn_sound (data : Array ℤ) (stride col : ℕ) (factor : ℤ) (p : Poly)
    (hc : checkColumn data stride col factor p = true) (t s : ℝ) :
    potentialEval (fun a b => (arrGetInt data ((a.val*3+b.val)*stride+col) : ℝ)) t s =
      (factor : ℝ) * eval p t s := by
  simp only [checkColumn, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h := eval_eq_coeff (scale (factor : ℚ) p) hc.1 t s
  simp_rw [hc.2] at h
  simpa only [potentialEval, Rat.cast_intCast, eval_scale] using h.symm

def checkTarget {m n mv nv : ℕ} (data : Array ℤ) (factor : ℤ) (P : Target n nv)
    (e : Fin m ↪ Fin n) (v : Fin mv ↪ Fin nv) : Bool :=
  decide ((∀ j : Fin mv, checkColumn data (mv+m*m) j.val factor (P.fn (v j)) = true) ∧
    (∀ i j : Fin m, checkColumn data (mv+m*m) (mv + (finProdFinEquiv (i,j)).val)
      factor (P.gram (e i) (e j)) = true) ∧
    (∀ j, j ∉ Set.range v → checkEqual (P.fn j) (const 0) = true) ∧
    (∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → checkEqual (P.gram i j) (const 0) = true))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem checkTarget_sound {m n mv nv : ℕ} (data : Array ℤ) (factor : ℤ) (P : Target n nv)
    (e : Fin m ↪ Fin n) (v : Fin mv ↪ Fin nv) (hc : checkTarget data factor P e v = true)
    (fv : Fin nv → ℝ) (u : Fin n → H) (t s : ℝ) :
    potentialEval (fun a b => potentialDot data ((a.val*3+b.val)*(mv+m*m))
      (potentialAtoms (fun i => fv (v i)) (fun i => u (e i)))) t s =
      (factor : ℝ) * (P.realize t s).eval u fv := by
  obtain ⟨hf, hg, hf0, hg0⟩ := of_decide_eq_true hc
  have hf' (j : Fin mv) := checkColumn_sound data _ _ factor _ (hf j) t s
  have hg' (i j : Fin m) := checkColumn_sound data _ _ factor _ (hg i j) t s
  have hv := potentialValue_project v fv (P.realize t s).function (fun i hi => by
    simpa only [Target.realize, eval_const, Rat.cast_zero] using checkEqual_sound (hf0 i hi) t s)
  have hu := gramQuad_project e u (P.realize t s).matrix (fun i j hij => by
    simpa only [Target.realize, eval_const, Rat.cast_zero] using checkEqual_sound (hg0 i j hij) t s)
  rw [potentialEval_atoms]
  simp_rw [Nat.add_assoc, hf', hg']
  rw [potentialValue_mul, potentialGram_mul, ← mul_add, PotentialTargetData.eval, hv, hu]
  rfl

end DrsConjecture.PotentialPoly
