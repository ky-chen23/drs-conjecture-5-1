import DrsConjecture.CertEngine

open scoped RealInnerProductSpace

namespace DrsConjecture

/-- The algebraic and nonnegative-multiplier part of a corrected startup.
PSD evidence is supplied separately, allowing Bernstein or other decompositions. -/
def checkCorrectedRows (c : CorrectedCertData) : Bool :=
  decide (2 ≤ c.n) && decide (0 < c.loD) && decide (0 < c.rhoN) &&
  decide (0 < c.rhoD) && decide (0 < c.Sw) &&
  allBelow c.rows.size (fun r =>
    let rw := c.rows.getD r ⟨true, 0, 0, 0, 0⟩
    decide (rw.idxI ≤ c.n ∧ rw.idxJ ≤ c.n ∧ 0 ≤ rw.mu0 ∧ 0 ≤ rw.mu1)) &&
  allBelow (2 * c.n) (fun j =>
    decide (corrFBalEntry c 0 j = 0) && decide (corrFBalEntry c 1 j = 0))

/-- Corrected startup soundness with abstract PSD evidence.  The interpolation
and trajectory argument is the same as `correctedCert_sound`; the explicit
parameter `s` also permits a singleton interval (`dlN = 0`). -/
theorem correctedRows_sound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : CorrectedCertData) (hc : checkCorrectedRows c = true) (C : CanonicalDrs H)
    (hr : C.r = (c.rhoN : ℝ) / (c.rhoD : ℝ))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : C.lam = ((c.loN : ℝ) + s * (c.dlN : ℝ)) / (c.loD : ℝ))
    (hq : ∀ u : Fin (2*c.n+1) → H,
      0 ≤ gramQuad (fun i j => (corrQEntry c 0 i.val j.val : ℝ)) u
        + s * gramQuad (fun i j => (corrQEntry c 1 i.val j.val : ℝ)) u
        + s ^ 2 * gramQuad (fun i j => (corrQEntry c 2 i.val j.val : ℝ)) u) :
    ‖C.w (c.n - 1)‖ ^ 2
      + 2 * (((c.n - 1 : ℕ) : ℝ) * C.lam) * (C.f (C.x (c.n - 1)) + C.g (C.y (c.n - 1)))
      + (((c.n - 1 : ℕ) : ℝ) * C.lam) * (((c.n - 1 : ℕ) : ℝ) * C.lam + 2) * ‖C.d (c.n - 1)‖ ^ 2
      - ((c.ka : ℝ) * C.lam / C.r) * ‖C.a (c.n - 1)‖ ^ 2
      ≤ ‖C.w 0‖ ^ 2 := by
  simp only [checkCorrectedRows, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hn2, hloD⟩, hrhoN⟩, hrhoD⟩, hSw⟩, hrowsOk⟩, hfBal⟩
  rw [allBelow_iff] at hrowsOk hfBal
  have hloD_pos : (0 : ℝ) < (c.loD : ℝ) := by exact_mod_cast hloD
  have hrhoN_pos : (0 : ℝ) < (c.rhoN : ℝ) := by exact_mod_cast hrhoN
  have hrhoD_pos : (0 : ℝ) < (c.rhoD : ℝ) := by exact_mod_cast hrhoD
  have hSw_pos : (0 : ℝ) < (c.Sw : ℝ) := by exact_mod_cast hSw
  let dim := 2 * c.n + 1
  let nv := 2 * c.n
  let m := c.n - 1
  let u := trajU C c.n dim
  let fv := trajFV C c.n nv
  let sBase : ℝ := ((4 * c.rhoN * c.loD * c.loD : ℤ) : ℝ)
  have hsBase_pos : 0 < sBase := by dsimp only [sBase]; push_cast; positivity
  let Q0 (r col : Fin dim) : ℝ := (corrQEntry c 0 r.val col.val : ℝ)
  let Q1 (r col : Fin dim) : ℝ := (corrQEntry c 1 r.val col.val : ℝ)
  let Q2 (r col : Fin dim) : ℝ := (corrQEntry c 2 r.val col.val : ℝ)
  have hQ_nn : 0 ≤ gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u := hq u
  -- 2. Weighted interpolation slacks are nonnegative
  let rowSlack (rIdx : Fin c.rows.size) : ℝ :=
    let rw := c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩
    sBase * (∑ j : Fin nv, (rowFvDiff c.n rw.isF rw.idxI rw.idxJ j.val : ℝ) * fv j)
      - (c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD rw.isF rw.idxI rw.idxJ r.val col.val : ℝ)) u
      - s * ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN rw.isF rw.idxI rw.idxJ r.val col.val : ℝ)) u)
  let rowW (rIdx : Fin c.rows.size) : ℝ :=
    let rw := c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩
    (1 - s) * (rw.mu0 : ℝ) + s * (rw.mu1 : ℝ)
  have hslacks_nn : 0 ≤ ∑ rIdx : Fin c.rows.size, rowW rIdx * rowSlack rIdx := by
    refine Finset.sum_nonneg fun rIdx _ => ?_
    have hri := hrowsOk rIdx.val rIdx.isLt
    simp only [decide_eq_true_eq] at hri
    rcases hri with ⟨hi_le, hj_le, hmu0, hmu1⟩
    have hw_nn : 0 ≤ rowW rIdx := by
      dsimp only [rowW]
      have h0 : (0 : ℝ) ≤ ((c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu0 : ℝ) := by exact_mod_cast hmu0
      have h1 : (0 : ℝ) ≤ ((c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu1 : ℝ) := by exact_mod_cast hmu1
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) h0) (mul_nonneg hs0 h1)
    have hvi : validPt c.n dim nv (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
        (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI := by
      unfold validPt; split_ifs <;> [exact Or.inl hi_le; exact hi_le]
    have hvj : validPt c.n dim nv (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
        (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ := by
      unfold validPt; split_ifs <;> [exact Or.inl hj_le; exact hj_le]
    have hbase := interp_row_nonneg C (by omega) (by omega) hloD hrhoN hrhoD hr hlam hvi hvj
    have hsl : 0 ≤ rowSlack rIdx := by
      have hmul := mul_nonneg (le_of_lt hloD_pos) hbase
      have heq : rowSlack rIdx = (c.loD : ℝ) *
          (((4 * c.rhoN * c.loD : ℤ) : ℝ) * (∑ j : Fin nv, (rowFvDiff c.n
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j)
            - gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u
            - s * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u) := by
        dsimp only [rowSlack, sBase]; push_cast; ring
      rw [heq]; exact hmul
    exact mul_nonneg hw_nn hsl
  -- 3. Vector norm identities for `C.w m`, `C.d m`, `C.a m`, `C.w 0`
  have hw0_gram : gramQuad (fun r col : Fin dim => if r.val = 0 ∧ col.val = 0 then (1 : ℝ) else 0) u = ‖C.w 0‖ ^ 2 := by
    let z0 : Fin dim := ⟨0, by omega⟩
    unfold gramQuad gramQuadF
    rw [Finset.sum_eq_single z0]
    · rw [Finset.sum_eq_single z0]
      · simp [z0, u, trajU]
      · intro col _ hcol; simp [show col.val ≠ 0 from fun h => hcol (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr0; simp [show r.val ≠ 0 from fun h => hr0 (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwm_gram : ((2 * c.loD : ℤ) : ℝ) ^ 2 * ‖C.w m‖ ^ 2
      = gramQuad (fun r col : Fin dim =>
          ((wCoord0 c.n c.loN c.loD m r.val : ℝ) + s * (wCoord1 c.n c.dlN m r.val : ℝ))
          * ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ))) u := by
    rw [gramQuad_rank1, ← traj_w_eq C (by omega) hloD hlam (by omega : m ≤ c.n),
        norm_smul, Real.norm_of_nonneg (by push_cast; positivity), mul_pow]
  have hdm_gram : 4 * ‖C.d m‖ ^ 2
      = gramQuad (fun r col : Fin dim =>
          (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0)
          * (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℝ) else 0)) u := by
    rw [gramQuad_rank1]
    let k1 : Fin dim := ⟨1 + m, by omega⟩
    let k2 : Fin dim := ⟨1 + c.n + m, by omega⟩
    have hne : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; simp [k1, k2] at this; omega
    have hsum : (∑ r : Fin dim, (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0) • u r)
        = (2 : ℝ) • C.d m := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k2⟩)]
      have hrest : ∑ r ∈ (Finset.univ.erase k1).erase k2,
          (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0) • u r = 0 := by
        refine Finset.sum_eq_zero fun r hr' => ?_
        simp only [Finset.mem_erase] at hr'
        have h1 : r.val ≠ 1 + m := fun h => hr'.2.1 (Fin.ext h)
        have h2 : r.val ≠ 1 + c.n + m := fun h => hr'.1 (Fin.ext h)
        simp [h1, h2]
      rw [hrest, add_zero]
      have hu1 : u k1 = (2 : ℝ) • C.a m := by simp [u, trajU, k1, m, show 1 + (c.n - 1) < 1 + c.n by omega]
      have hu2 : u k2 = (2 : ℝ) • C.ξ m := by
        have h2 : ¬ (1 + c.n + m < 1 + c.n) := by omega
        have h3 : 1 + c.n + m < 1 + 2 * c.n := by omega
        have h4 : 1 + c.n + m - 1 - c.n = m := by omega
        simp [u, trajU, k2, h2, h3, h4]
      simp only [k1, k2, true_or, or_true, ↓reduceIte, one_smul, hu1, hu2, C.d_eq_a_add_xi m, smul_add]
    rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; ring
  have ham_gram : 4 * ‖C.a m‖ ^ 2
      = gramQuad (fun r col : Fin dim => if r.val = 1 + m ∧ col.val = 1 + m then (1 : ℝ) else 0) u := by
    let k1 : Fin dim := ⟨1 + m, by omega⟩
    unfold gramQuad gramQuadF
    rw [Finset.sum_eq_single k1]
    · rw [Finset.sum_eq_single k1]
      · have hu1 : u k1 = (2 : ℝ) • C.a m := by simp [u, trajU, k1, m, show 1 + (c.n - 1) < 1 + c.n by omega]
        simp only [k1, and_self, ↓reduceIte, one_mul, hu1, real_inner_self_eq_norm_sq,
            norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]; ring
      · intro col _ hcol; simp [show col.val ≠ 1 + m from fun h => hcol (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr1; simp [show r.val ≠ 1 + m from fun h => hr1 (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- 4. Function-value balance identity
  have hf_zero : ∑ j : Fin nv, ((corrFBalEntry c 0 j.val : ℝ) + s * (corrFBalEntry c 1 j.val : ℝ)) * fv j = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hfj := hfBal j.val j.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfj
    rw [hfj.1, hfj.2]; simp
  have hf_expand : (∑ j : Fin nv, ((corrFBalEntry c 0 j.val : ℝ) + s * (corrFBalEntry c 1 j.val : ℝ)) * fv j)
      = (sBase * (c.Sw : ℝ)) * (-(2 * ((m : ℝ) * C.lam) * (C.f (C.x m) + C.g (C.y m))))
        - ∑ rIdx : Fin c.rows.size, rowW rIdx *
            (sBase * (∑ j : Fin nv, (rowFvDiff c.n
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
              (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j)) := by
    have hterm : ∀ j : Fin nv,
        ((corrFBalEntry c 0 j.val : ℝ) + s * (corrFBalEntry c 1 j.val : ℝ)) * fv j
          = (if j.val = m ∨ j.val = c.n + m then
              (-4 * (c.rhoN : ℝ) * (c.loD : ℝ) * (m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) * (c.Sw : ℝ)) * fv j else 0)
            - ∑ rIdx : Fin c.rows.size,
                rowW rIdx * (sBase * (rowFvDiff c.n
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j) := by
      intro j
      unfold corrFBalEntry
      dsimp only
      simp only [↓reduceIte, one_ne_zero]
      simp_rw [Int.cast_sub, sumUpTo_cast_eq_finset_sum]
      have hsub : (∑ rIdx : Fin c.rows.size,
            ((((c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu0 * (4 * c.rhoN * c.loD * c.loD) *
                rowFvDiff c.n (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℤ) : ℝ)
            + s * ((((c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu1 - (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).mu0)
                * (4 * c.rhoN * c.loD * c.loD) *
                rowFvDiff c.n (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℤ) : ℝ))) * fv j
          = ∑ rIdx : Fin c.rows.size,
              rowW rIdx * (sBase * (rowFvDiff c.n
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun rIdx _ => by dsimp only [rowW, sBase]; push_cast; ring
      dsimp only [m]
      by_cases hj : j.val = c.n - 1 ∨ j.val = c.n + (c.n - 1)
      · simp only [hj, ↓reduceIte]
        rw [← hsub, Finset.sum_add_distrib, ← Finset.mul_sum]
        push_cast; ring
      · simp only [hj, ↓reduceIte, zero_sub]
        rw [← hsub, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    · let j1 : Fin nv := ⟨m, by omega⟩
      let j2 : Fin nv := ⟨c.n + m, by omega⟩
      have hne : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j1, j2] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase j1).erase j2,
          (if j.val = m ∨ j.val = c.n + m then
            (-4 * (c.rhoN : ℝ) * (c.loD : ℝ) * (m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) * (c.Sw : ℝ)) * fv j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_erase] at hj
        have h1 : j.val ≠ m := fun h => hj.2.1 (Fin.ext h)
        have h2 : j.val ≠ c.n + m := fun h => hj.1 (Fin.ext h)
        simp [h1, h2]
      rw [hrest, add_zero]
      have hfv1 : fv j1 = 2 * C.f (C.x m) := by simp [fv, trajFV, j1, show m < c.n by omega]
      have hfv2 : fv j2 = 2 * C.g (C.y m) := by
        have h1 : ¬ (c.n + m < c.n) := by omega
        have h2 : c.n + m < 2 * c.n := by omega
        have h3 : c.n + m - c.n = m := by omega
        simp [fv, trajFV, j2, h1, h2, h3]
      simp only [j1, j2, true_or, or_true, ↓reduceIte, hfv1, hfv2]
      rw [hlam]; dsimp only [sBase]; push_cast
      field_simp [ne_of_gt hloD_pos]; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rIdx _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
  -- 5. Quadratic matrix identity for `Q0 + s Q1 + s^2 Q2`
  have hQ_expand : gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u
      = (sBase * (c.Sw : ℝ)) *
          (‖C.w 0‖ ^ 2 - ‖C.w m‖ ^ 2
            - ((m : ℝ) * C.lam) * ((m : ℝ) * C.lam + 2) * ‖C.d m‖ ^ 2
            + ((c.ka : ℝ) * C.lam / C.r) * ‖C.a m‖ ^ 2)
        + ∑ rIdx : Fin c.rows.size, rowW rIdx *
            ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u
              + s * ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u)) := by
    have hentry : ∀ r col : Fin dim,
        Q0 r col + s * Q1 r col + s ^ 2 * Q2 r col
          = (sBase * (c.Sw : ℝ)) * (if r.val = 0 ∧ col.val = 0 then (1 : ℝ) else 0)
            - (c.rhoN : ℝ) * (c.Sw : ℝ) *
                (((wCoord0 c.n c.loN c.loD m r.val : ℝ) + s * (wCoord1 c.n c.dlN m r.val : ℝ))
                  * ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ)))
            - (c.rhoN : ℝ) * (c.Sw : ℝ) *
                (((m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ))) * ((m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) + 2 * (c.loD : ℝ))) *
                ((if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0)
                  * (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℝ) else 0))
            + ((c.ka : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) * (c.rhoD : ℝ) * (c.loD : ℝ) * (c.Sw : ℝ)) *
                (if r.val = 1 + m ∧ col.val = 1 + m then (1 : ℝ) else 0)
            + ∑ rIdx : Fin c.rows.size, rowW rIdx *
                ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                  + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) := by
      intro r col
      dsimp only [Q0, Q1, Q2]
      unfold corrQEntry
      dsimp only
      simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      simp_rw [Int.cast_add, Int.cast_mul, sumUpTo_cast_eq_finset_sum]
      have hrows_eq : (∑ k : Fin c.rows.size,
            (((c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu0 *
              (c.loD * rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).isF (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val) : ℤ) : ℝ))
          + s * (∑ k : Fin c.rows.size,
            (((c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu0 *
                (c.loD * rowMat1 c.n c.dlN c.rhoN
                  (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).isF (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val)
              + ((c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu1 - (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu0) *
                (c.loD * rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                  (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).isF (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val) : ℤ) : ℝ))
          + s ^ 2 * (∑ k : Fin c.rows.size,
            ((((c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu1 - (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).mu0) *
              (c.loD * rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).isF (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD k.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val) : ℤ) : ℝ))
          = ∑ rIdx : Fin c.rows.size, rowW rIdx *
              ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                  (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun rIdx _ => by dsimp only [rowW]; push_cast; ring
      have hite : ∀ (P : Prop) [Decidable P] (a : ℤ),
          ((if P then a else 0 : ℤ) : ℝ) = (a : ℝ) * (if P then (1 : ℝ) else 0) := fun P _ a => by
        split_ifs <;> simp
      have htgt_eq :
          ((((if r.val = 0 ∧ col.val = 0 then 4 * c.rhoN * c.loD * c.loD else 0)
              - c.rhoN * wCoord0 c.n c.loN c.loD m r.val * wCoord0 c.n c.loN c.loD m col.val
              - c.rhoN * ((m : ℤ) * c.loN * ((m : ℤ) * c.loN + 2 * c.loD)) *
                (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℤ) else 0) *
                (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℤ) else 0)
              + (if r.val = 1 + m ∧ col.val = 1 + m then (c.ka : ℤ) * c.loN * c.rhoD * c.loD else 0) : ℤ) : ℝ) * (c.Sw : ℝ))
          + s * ((((-c.rhoN * (wCoord0 c.n c.loN c.loD m r.val * wCoord1 c.n c.dlN m col.val
                + wCoord1 c.n c.dlN m r.val * wCoord0 c.n c.loN c.loD m col.val)
              - c.rhoN * (2 * (m : ℤ) * c.dlN * ((m : ℤ) * c.loN + c.loD)) *
                (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℤ) else 0) *
                (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℤ) else 0)
              + (if r.val = 1 + m ∧ col.val = 1 + m then (c.ka : ℤ) * c.dlN * c.rhoD * c.loD else 0) : ℤ) : ℝ) * (c.Sw : ℝ)))
          + s ^ 2 * ((((-c.rhoN * wCoord1 c.n c.dlN m r.val * wCoord1 c.n c.dlN m col.val
              - c.rhoN * ((m : ℤ) * (m : ℤ) * c.dlN * c.dlN) *
                (if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℤ) else 0) *
                (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℤ) else 0) : ℤ) : ℝ) * (c.Sw : ℝ)))
          = (sBase * (c.Sw : ℝ)) * (if r.val = 0 ∧ col.val = 0 then (1 : ℝ) else 0)
            - (c.rhoN : ℝ) * (c.Sw : ℝ) *
                (((wCoord0 c.n c.loN c.loD m r.val : ℝ) + s * (wCoord1 c.n c.dlN m r.val : ℝ))
                  * ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ)))
            - (c.rhoN : ℝ) * (c.Sw : ℝ) *
                (((m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ))) * ((m : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) + 2 * (c.loD : ℝ))) *
                ((if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0)
                  * (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℝ) else 0))
            + ((c.ka : ℝ) * ((c.loN : ℝ) + s * (c.dlN : ℝ)) * (c.rhoD : ℝ) * (c.loD : ℝ) * (c.Sw : ℝ)) *
                (if r.val = 1 + m ∧ col.val = 1 + m then (1 : ℝ) else 0) := by
        dsimp only [sBase]
        simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat, hite]
        push_cast
        ring
      linarith [hrows_eq, htgt_eq]
    have hsum_Q : gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u
        = gramQuad (fun r col : Fin dim => Q0 r col + s * Q1 r col + s ^ 2 * Q2 r col) u := by
      unfold gramQuad gramQuadF
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun col _ => by ring
    rw [hsum_Q]
    unfold gramQuad gramQuadF
    have pull_const : ∀ (K : ℝ) (F : Fin dim → Fin dim → ℝ),
        (∑ r : Fin dim, ∑ col : Fin dim, K * F r col * inner ℝ (u r) (u col))
          = K * (∑ r : Fin dim, ∑ col : Fin dim, F r col * inner ℝ (u r) (u col)) := by
      intro K F
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ => by ring
    simp_rw [hentry, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, pull_const]
    have h1 : (∑ r : Fin dim, ∑ col : Fin dim, (if r.val = 0 ∧ col.val = 0 then (1 : ℝ) else 0) * inner ℝ (u r) (u col))
        = ‖C.w 0‖ ^ 2 := hw0_gram
    have h2 : (∑ r : Fin dim, ∑ col : Fin dim,
          ((wCoord0 c.n c.loN c.loD m r.val : ℝ) + s * (wCoord1 c.n c.dlN m r.val : ℝ))
          * ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ))
          * inner ℝ (u r) (u col))
        = ((2 * c.loD : ℤ) : ℝ) ^ 2 * ‖C.w m‖ ^ 2 := hwm_gram.symm
    have h3 : (∑ r : Fin dim, ∑ col : Fin dim,
          ((if r.val = 1 + m ∨ r.val = 1 + c.n + m then (1 : ℝ) else 0)
            * (if col.val = 1 + m ∨ col.val = 1 + c.n + m then (1 : ℝ) else 0)) * inner ℝ (u r) (u col))
        = 4 * ‖C.d m‖ ^ 2 := hdm_gram.symm
    have h4 : (∑ r : Fin dim, ∑ col : Fin dim,
          (if r.val = 1 + m ∧ col.val = 1 + m then (1 : ℝ) else 0) * inner ℝ (u r) (u col))
        = 4 * ‖C.a m‖ ^ 2 := ham_gram.symm
    have h5 : (∑ r : Fin dim, ∑ col : Fin dim,
          (∑ rIdx : Fin c.rows.size, rowW rIdx *
            ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
              + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)))) * inner ℝ (u r) (u col))
        = ∑ rIdx : Fin c.rows.size, rowW rIdx *
            ((c.loD : ℝ) * (∑ r : Fin dim, ∑ col : Fin dim, (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ) * inner ℝ (u r) (u col))
              + s * ((c.loD : ℝ) * (∑ r : Fin dim, ∑ col : Fin dim, (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ) * inner ℝ (u r) (u col)))) := by
      simp_rw [Finset.sum_mul]
      calc ∑ r : Fin dim, ∑ col : Fin dim, ∑ rIdx : Fin c.rows.size,
              rowW rIdx *
                ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                  + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) * inner ℝ (u r) (u col)
          = ∑ r : Fin dim, ∑ rIdx : Fin c.rows.size, ∑ col : Fin dim,
              rowW rIdx *
                ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                  + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) * inner ℝ (u r) (u col) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ rIdx : Fin c.rows.size, ∑ r : Fin dim, ∑ col : Fin dim,
              rowW rIdx *
                ((c.loD : ℝ) * (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)
                  + s * ((c.loD : ℝ) * (rowMat1 c.n c.dlN c.rhoN
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                    (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ))) * inner ℝ (u r) (u col) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun rIdx _ => ?_
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun col _ => by ring
    have h2_exp : (∑ r : Fin dim, ∑ col : Fin dim,
          ((wCoord0 c.n c.loN c.loD m r.val : ℝ) *
              ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ))
            + s * (wCoord1 c.n c.dlN m r.val : ℝ) *
              ((wCoord0 c.n c.loN c.loD m col.val : ℝ) + s * (wCoord1 c.n c.dlN m col.val : ℝ)))
          * inner ℝ (u r) (u col))
        = ((2 * c.loD : ℤ) : ℝ) ^ 2 * ‖C.w m‖ ^ 2 := by
      rw [← h2]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun col _ => by ring
    rw [h1, h2_exp, h3, h4, h5]
    rw [hlam, hr]; dsimp only [sBase]; push_cast
    field_simp [ne_of_gt hloD_pos, ne_of_gt hrhoN_pos, ne_of_gt hrhoD_pos]
    ring
  -- 6. Combine `hf_zero`, `hf_expand`, `hQ_expand`
  have hsum_slacks : (∑ rIdx : Fin c.rows.size, rowW rIdx * rowSlack rIdx)
      = (∑ rIdx : Fin c.rows.size, rowW rIdx *
          (sBase * (∑ j : Fin nv, (rowFvDiff c.n
            (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
            (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
            (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ j.val : ℝ) * fv j)))
        - ∑ rIdx : Fin c.rows.size, rowW rIdx *
            ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat0 c.n c.loN c.loD c.rhoN c.rhoD
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u
              + s * ((c.loD : ℝ) * gramQuad (fun r col : Fin dim => (rowMat1 c.n c.dlN c.rhoN
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).isF
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxI
                (c.rows.getD rIdx.val ⟨true, 0, 0, 0, 0⟩).idxJ r.val col.val : ℝ)) u)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun rIdx _ => by dsimp only [rowSlack]; ring
  have htotal : (sBase * (c.Sw : ℝ)) *
      (‖C.w 0‖ ^ 2
        - (‖C.w m‖ ^ 2
          + 2 * ((m : ℝ) * C.lam) * (C.f (C.x m) + C.g (C.y m))
          + ((m : ℝ) * C.lam) * ((m : ℝ) * C.lam + 2) * ‖C.d m‖ ^ 2
          - ((c.ka : ℝ) * C.lam / C.r) * ‖C.a m‖ ^ 2))
      = (∑ rIdx : Fin c.rows.size, rowW rIdx * rowSlack rIdx)
        + (gramQuad Q0 u + s * gramQuad Q1 u + s ^ 2 * gramQuad Q2 u) := by
    linarith [hf_zero, hf_expand, hQ_expand, hsum_slacks]
  have hprod_nn : 0 ≤ (sBase * (c.Sw : ℝ)) *
      (‖C.w 0‖ ^ 2
        - (‖C.w m‖ ^ 2
          + 2 * ((m : ℝ) * C.lam) * (C.f (C.x m) + C.g (C.y m))
          + ((m : ℝ) * C.lam) * ((m : ℝ) * C.lam + 2) * ‖C.d m‖ ^ 2
          - ((c.ka : ℝ) * C.lam / C.r) * ‖C.a m‖ ^ 2)) := by
    rw [htotal]; exact add_nonneg hslacks_nn hQ_nn
  have hrem_nn := nonneg_of_mul_nonneg_right hprod_nn (mul_pos hsBase_pos hSw_pos)
  linarith



/-- Three unscaled quadratic Bernstein controls, or one control at a singleton.
The original corrected-startup matrix slots are unused. -/
structure CorrectedBernsteinData where
  data : CorrectedCertData
  constant : Bool
  B0 : Array ℤ
  B1 : Array ℤ := #[]
  B2 : Array ℤ := #[]

def checkCorrectedBernstein (b : CorrectedBernsteinData) : Bool :=
  let c := b.data
  let dim := 2*c.n+1
  checkCorrectedRows c && bareissPsdCheck dim b.B0 &&
  if b.constant then
    allPairs dim fun i j =>
      decide (corrQEntry c 0 i j = matGet dim b.B0 i j) &&
      decide (corrQEntry c 1 i j = 0) && decide (corrQEntry c 2 i j = 0)
  else
    bareissPsdCheck dim b.B1 && bareissPsdCheck dim b.B2 &&
    allPairs dim fun i j =>
      let q0 := corrQEntry c 0 i j
      let q1 := corrQEntry c 1 i j
      decide (q0 = matGet dim b.B0 i j) &&
      decide (2*q0 + q1 = matGet dim b.B1 i j) &&
      decide (q0 + q1 + corrQEntry c 2 i j = matGet dim b.B2 i j)

theorem correctedBernstein_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : CorrectedBernsteinData) (hb : checkCorrectedBernstein b = true)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (u : Fin (2*b.data.n+1) → H) :
    0 ≤ gramQuad (fun i j => (corrQEntry b.data 0 i.val j.val : ℝ)) u
      + s * gramQuad (fun i j => (corrQEntry b.data 1 i.val j.val : ℝ)) u
      + s ^ 2 * gramQuad (fun i j => (corrQEntry b.data 2 i.val j.val : ℝ)) u := by
  simp only [checkCorrectedBernstein, Bool.and_eq_true] at hb
  have h0 := gramQuad_nonneg_of_bareissPsdCheck hb.1.2 u
  by_cases hconst : b.constant = true
  · rw [if_pos hconst, allPairs_iff] at hb
    have hentry (i j : Fin (2*b.data.n+1)) := hb.2 i j
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hentry
    have hq0 (i j : Fin (2*b.data.n+1)) :
        (corrQEntry b.data 0 i.val j.val : ℝ) = (matGet (2*b.data.n+1) b.B0 i.val j.val : ℝ) := by
      exact_mod_cast (hentry i j).1.1
    have hq1 (i j : Fin (2*b.data.n+1)) : (corrQEntry b.data 1 i.val j.val : ℝ) = 0 := by
      exact_mod_cast (hentry i j).1.2
    have hq2 (i j : Fin (2*b.data.n+1)) : (corrQEntry b.data 2 i.val j.val : ℝ) = 0 := by
      exact_mod_cast (hentry i j).2
    simpa only [gramQuad, gramQuadF, hq0, hq1, hq2, zero_mul, Finset.sum_const_zero,
      mul_zero, add_zero] using h0
  · rw [if_neg hconst] at hb
    simp only [Bool.and_eq_true, allPairs_iff, decide_eq_true_eq] at hb
    have h1 := gramQuad_nonneg_of_bareissPsdCheck hb.2.1.1 u
    have h2 := gramQuad_nonneg_of_bareissPsdCheck hb.2.1.2 u
    have heq :
        gramQuad (fun i j => (corrQEntry b.data 0 i.val j.val : ℝ)) u
          + s * gramQuad (fun i j => (corrQEntry b.data 1 i.val j.val : ℝ)) u
          + s ^ 2 * gramQuad (fun i j => (corrQEntry b.data 2 i.val j.val : ℝ)) u =
        (1-s)^2 * gramQuad (fun i j => (matGet (2*b.data.n+1) b.B0 i.val j.val : ℝ)) u
          + s*(1-s)*gramQuad (fun i j => (matGet (2*b.data.n+1) b.B1 i.val j.val : ℝ)) u
          + s^2*gramQuad (fun i j => (matGet (2*b.data.n+1) b.B2 i.val j.val : ℝ)) u := by
      unfold gramQuad gramQuadF
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h00 : (corrQEntry b.data 0 i.val j.val : ℝ) =
          (matGet (2*b.data.n+1) b.B0 i.val j.val : ℝ) := by exact_mod_cast (hb.2.2 i j).1.1
      have h01 : 2*(corrQEntry b.data 0 i.val j.val : ℝ) + (corrQEntry b.data 1 i.val j.val : ℝ) =
          (matGet (2*b.data.n+1) b.B1 i.val j.val : ℝ) := by exact_mod_cast (hb.2.2 i j).1.2
      have h02 : (corrQEntry b.data 0 i.val j.val : ℝ) + (corrQEntry b.data 1 i.val j.val : ℝ) +
          (corrQEntry b.data 2 i.val j.val : ℝ) =
          (matGet (2*b.data.n+1) b.B2 i.val j.val : ℝ) := by exact_mod_cast (hb.2.2 i j).2
      rw [← h00, ← h01, ← h02]
      ring
    rw [heq]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h0)
      (mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) h1)) (mul_nonneg (sq_nonneg _) h2)

/-- A Bernstein-certified corrected startup bounds the actual shifted energy
in every real Hilbert space. -/
theorem correctedBernstein_sound_W {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : CorrectedBernsteinData) (hb : checkCorrectedBernstein b = true)
    (hka : b.data.ka = b.data.n - 2) (C : CanonicalDrs H)
    (hr : C.r = (b.data.rhoN : ℝ) / (b.data.rhoD : ℝ))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : C.lam = ((b.data.loN : ℝ) + s * (b.data.dlN : ℝ)) / (b.data.loD : ℝ)) :
    W_pot C (b.data.n-1) ≤ ‖C.w 0‖^2 := by
  have hc : checkCorrectedRows b.data = true := by
    simp only [checkCorrectedBernstein, Bool.and_eq_true] at hb
    exact hb.1.1
  have hn2 : 2 ≤ b.data.n := by
    simp only [checkCorrectedRows, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1.1.1.1.1
  have h := correctedRows_sound b.data hc C hr s hs0 hs1 hlam
    (correctedBernstein_nonneg b hb s hs0 hs1)
  unfold W_pot E_pot
  have hxa : C.x (b.data.n-1) + C.a (b.data.n-1) = C.w (b.data.n-1) := by
    rw [C.hx_def]; abel
  have hkaR : (b.data.ka : ℝ) = ((b.data.n-1 : ℕ) : ℝ)-1 := by
    rw [hka]
    have hnat : b.data.n-2+1 = b.data.n-1 := by omega
    have hreal : ((b.data.n-2 : ℕ) : ℝ)+1 = ((b.data.n-1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  rw [hxa, ← hkaR]
  exact h

/-- Interval form of the Bernstein startup theorem for nonzero interval width. -/
theorem correctedBernstein_sound_W_interval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : CorrectedBernsteinData)
    (hb : checkCorrectedBernstein b = true) (hka : b.data.ka = b.data.n-2)
    (hdl : 0 < b.data.dlN) (C : CanonicalDrs H)
    (hr : C.r = (b.data.rhoN : ℝ) / (b.data.rhoD : ℝ))
    (hlo : (b.data.loN : ℝ) / (b.data.loD : ℝ) ≤ C.lam)
    (hhi : C.lam ≤ ((b.data.loN+b.data.dlN : ℤ) : ℝ) / (b.data.loD : ℝ)) :
    W_pot C (b.data.n-1) ≤ ‖C.w 0‖^2 := by
  have hden : 0 < b.data.loD := by
    simp only [checkCorrectedBernstein, checkCorrectedRows, Bool.and_eq_true,
      decide_eq_true_eq] at hb
    exact hb.1.1.1.1.1.1.1.2
  have hdenR : (0 : ℝ) < (b.data.loD : ℝ) := by exact_mod_cast hden
  have hdlR : (0 : ℝ) < (b.data.dlN : ℝ) := by exact_mod_cast hdl
  let s : ℝ := (C.lam*(b.data.loD : ℝ)-(b.data.loN : ℝ))/(b.data.dlN : ℝ)
  have hs0 : 0 ≤ s := by
    exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hdenR).mp hlo)) hdlR.le
  have hs1 : s ≤ 1 := by
    apply (div_le_one hdlR).mpr
    have h := (le_div_iff₀ hdenR).mp hhi
    push_cast at h
    linarith
  apply correctedBernstein_sound_W b hb hka C hr s hs0 hs1
  dsimp only [s]
  field_simp [ne_of_gt hdenR, ne_of_gt hdlR]
  ring

end DrsConjecture
