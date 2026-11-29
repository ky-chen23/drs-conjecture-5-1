import DrsConjecture.SmallPrefixDynamics

namespace DrsConjecture.SmallNumerics

def TriangularState.NumeratorNonneg (st : TriangularState) : Prop :=
  0 ≤ st.z ∧ 0 ≤ st.cap ∧ 0 ≤ st.zright

structure TriangularStateLE (a b : TriangularState) : Prop where
  diag : a.diag ≤ b.diag
  z : a.z ≤ b.z
  cap : a.cap ≤ b.cap
  zright : a.zright ≤ b.zright
  sb : a.sb ≤ b.sb
  sd : a.sd ≤ b.sd

theorem TriangularStateLE.refl (st : TriangularState) : TriangularStateLE st st :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem TriangularStateLE.trans {a b c : TriangularState}
    (hab : TriangularStateLE a b) (hbc : TriangularStateLE b c) : TriangularStateLE a c :=
  ⟨hab.diag.trans hbc.diag, hab.z.trans hbc.z, hab.cap.trans hbc.cap,
    hab.zright.trans hbc.zright, hab.sb.trans hbc.sb, hab.sd.trans hbc.sd⟩

theorem TriangularStateLE.nonneg {a b : TriangularState} (hab : TriangularStateLE a b)
    (ha : a.NumeratorNonneg) : b.NumeratorNonneg :=
  ⟨ha.1.trans hab.z, ha.2.1.trans hab.cap, ha.2.2.trans hab.zright⟩

theorem triangularNext_monotone (p : TriangularInput) (st : TriangularState)
    (w : TriangularWeights) (h0 : st.NumeratorNonneg) (hb : 0 < w.beta) (hp : 0 < w.p) :
    TriangularStateLE st (triangularNext p st w) := by
  let out := triangularNext p st w
  have hA : 0 ≤ gridAdd p w st.j := by unfold gridAdd; positivity
  have hAA : 0 ≤ gridAddActive p w st.j := by
    unfold gridAddActive
    split_ifs
    · exact le_rfl
    · exact hA
  have hz : st.z ≤ out.z :=
    (le_add_of_nonneg_right (div_nonneg hAA (sq_nonneg _))).trans (triangularNext_z_ge p st w)
  have hcap : st.cap ≤ out.cap :=
    (le_add_of_nonneg_right hAA).trans (triangularNext_cap_ge p st w)
  have hright : st.zright ≤ out.zright := by
    cases hr : p.right with
    | none => simp [out, triangularNext, hr]
    | some right =>
      exact (le_add_of_nonneg_right (div_nonneg hAA (sq_nonneg _))).trans
        (triangularNext_zright_ge p st w right hr)
  have hsb : st.sb ≤ out.sb := by
    change st.sb ≤ upper (st.sb + ((w.stop-st.j+1 : ℕ) : ℚ)*st.z / ((st.j : ℚ)*w.beta))
    apply le_trans _ (le_upper _)
    apply le_add_of_nonneg_right
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) h0.1)
      (mul_nonneg (Nat.cast_nonneg _) hb.le)
  let ratio : ℚ := match p.right with
    | none => out.cap
    | some right => min out.cap (out.zright * (gridRightDen p right st.j)^2)
  have hratio : 0 ≤ ratio := by
    cases hr : p.right with
    | none => simpa only [ratio, hr] using h0.2.1.trans hcap
    | some right =>
      simpa only [ratio, hr] using
        le_min (h0.2.1.trans hcap) (mul_nonneg (h0.2.2.trans hright)
          (sq_nonneg (gridRightDen p right st.j)))
  have hsd : st.sd ≤ out.sd := by
    change st.sd ≤ upper (st.sd + ((w.stop-st.j+1 : ℕ) : ℚ)*ratio / ((st.j : ℚ)*w.p))
    apply le_trans _ (le_upper _)
    apply le_add_of_nonneg_right
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hratio)
      (mul_nonneg (Nat.cast_nonneg _) hp.le)
  exact ⟨triangularNext_diag_ge p st w, hz, hcap, hright, hsb, hsd⟩

theorem triangularRun_monotone (p : TriangularInput) (st out : TriangularState)
    (hRun : TriangularRunValid p st out) (h0 : st.NumeratorNonneg) : TriangularStateLE st out := by
  induction hRun with
  | done => exact TriangularStateLE.refl _
  | step st out hactive hb hp htail ih =>
    have hstep := triangularNext_monotone p st _ h0 hb hp
    exact hstep.trans (ih (hstep.nonneg h0))

theorem prefixMajorizes_mono (p : TriangularInput) (right : ℚ) (K n : ℕ)
    (b q z h : ℕ → ℝ) (st out : TriangularState)
    (hm : PrefixMajorizes p right K b q z h n st) (hle : TriangularStateLE st out) :
    PrefixMajorizes p right K b q z h n {out with j := n+1} := by
  refine ⟨rfl, hm.n_le, hm.diag_nonneg.trans hle.diag, hm.b_pos, hm.p_pos,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (hm.diag i hi).trans (by exact_mod_cast hle.diag)
  · exact hm.zbound.trans (by exact_mod_cast hle.z)
  · exact hm.sb.trans (by exact_mod_cast hle.sb)
  · exact hm.sd.trans (by exact_mod_cast hle.sd)
  · intro m hnm hmK
    exact (hm.cap m hnm hmK).trans (by exact_mod_cast hle.cap)
  · intro m hnm hmK
    exact (hm.right_bound m hnm hmK).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hle.zright) (sq_nonneg _))

end DrsConjecture.SmallNumerics
