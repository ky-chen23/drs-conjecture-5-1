"""Export and check the four fixed-horizon certificates in bundle 06.

This module proves one-based horizons 1..5 only. Startup and infinite-tail
certificates are exported separately by potential_export_core.py.
"""
from fractions import Fraction as Q
from pathlib import Path
import json

from export_02 import export_fixed, REPO_ROOT, tk


def main():
    certs = json.loads((REPO_ROOT/'certificates'/'06_interval_6_5_to_7_5.json').read_text())
    blocks = ['import DrsConjecture.CertEngine', 'import DrsConjecture.OneStep', '',
              'namespace DrsConjecture', '',
              '/-! Bundle 06: fixed horizons only; no infinite-tail claim. -/', '']
    for n in range(2,6):
        tk.check_fixed(f'N{n}', certs[f'direct,11/6,6/5,7/5,{n}'], Q(6,5), Q(7,5), Q(11,6))
        blocks.append(export_fixed(f'cert_06_N{n}',certs[f'direct,11/6,6/5,7/5,{n}'],n,6,1,5,11,6))
        blocks.append(f'theorem cert_06_N{n}_ok : checkFixedCert cert_06_N{n} = true := by native_decide\n')
    blocks.append('''variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bundle 06 proves the canonical bound through zero-based horizon 4. -/
theorem canonical_bound_interval_6_5_to_7_5_finite (C : CanonicalDrs H)
    (hr : C.r ≤ 2 * Real.sqrt 2 - 1) (hlo : 6 / 5 ≤ C.lam) (hhi : C.lam ≤ 7 / 5)
    (N : ℕ) (hN : N ≤ 4) :
    4 * (1 + (N : ℝ) * C.lam) * (C.f (C.y N) + C.g (C.y N)) ≤ ‖C.w 0‖ ^ 2 := by
  have hr_cap : C.r ≤ 11 / 6 := by
    have hlt : 2 * Real.sqrt 2 - 1 < 11 / 6 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < (17 / 6 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact le_trans hr (le_of_lt hlt)
  let C' := C.widenSmooth hr_cap
  have hr' : C'.r = ((11 : ℤ) : ℝ) / ((6 : ℤ) : ℝ) := by
    norm_num [C', CanonicalDrs.widenSmooth]
  have hlo' : ((6 : ℤ) : ℝ) / ((5 : ℤ) : ℝ) ≤ C'.lam := by
    change (6 : ℝ) / 5 ≤ C.lam; exact hlo
  have hhi' : C'.lam ≤ (((6 + 1 : ℤ) : ℝ) / ((5 : ℤ) : ℝ)) := by
    change C.lam ≤ (7 : ℝ) / 5; exact hhi
  match N with
  | 0 => simpa using canonical_one_step_bound C hr
  | 1 =>
    have h := fixedCert_sound cert_06_N2 cert_06_N2_ok C' hr' hlo' hhi'
    simpa [cert_06_N2, C', CanonicalDrs.widenSmooth] using h
  | 2 =>
    have h := fixedCert_sound cert_06_N3 cert_06_N3_ok C' hr' hlo' hhi'
    simpa [cert_06_N3, C', CanonicalDrs.widenSmooth] using h
  | 3 =>
    have h := fixedCert_sound cert_06_N4 cert_06_N4_ok C' hr' hlo' hhi'
    simpa [cert_06_N4, C', CanonicalDrs.widenSmooth] using h
  | 4 =>
    have h := fixedCert_sound cert_06_N5 cert_06_N5_ok C' hr' hlo' hhi'
    simpa [cert_06_N5, C', CanonicalDrs.widenSmooth] using h
  | n + 5 => omega

/-- Conjecture 5.1 on λ ∈ [6/5, 7/5] for one-based horizons 1 through 5. -/
theorem drs_bound_interval_6_5_to_7_5_finite (O : DrsOrbit H)
    (hr : O.γ * O.L ≤ 2 * Real.sqrt 2 - 1)
    (hlo : 6 / 5 ≤ O.lam) (hhi : O.lam ≤ 7 / 5) (N : ℕ) (hN : N ≤ 4) :
    O.f (O.y N) + O.g (O.y N) - (O.f O.s + O.g O.s)
      ≤ ‖O.w 0 - O.wStar‖ ^ 2 / (4 * O.γ * (1 + (N : ℝ) * O.lam)) := by
  exact O.bound_of_canonical N
    (canonical_bound_interval_6_5_to_7_5_finite O.toCanonical hr hlo hhi N hN)

end DrsConjecture
''')
    out = REPO_ROOT/'lean'/'DrsConjecture'/'Certs'/'Interval_6_5_to_7_5_Finite.lean'
    out.write_text('\n'.join(blocks),encoding='utf-8')
    print('Wrote',out,out.stat().st_size,'bytes')


if __name__ == '__main__':
    main()

