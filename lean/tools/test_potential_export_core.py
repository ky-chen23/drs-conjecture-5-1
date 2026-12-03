"""Regression checks that corrupt proof-certificate data is rejected."""
from copy import deepcopy
import json
import unittest

from potential_export_core import REPO_ROOT, bareiss_psd_check, export_link, check_integer_link
from potential_tables import replay_tables, check_replay_tables
from verifier.rational_core import VerificationError
from verifier import overrelaxed_and_corner as over


class IntegerCertificateChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        certs = json.loads((REPO_ROOT/'certificates'/over.BUNDLE).read_text())
        cls.data = export_link(over.RHO, over.LOW, over.HIGH, 1, 'terminal', certs['terminal'],
                               include_g_minimum=True, potential=(over.potential_coefficients(), over.FVAL_ZERO))

    def test_psd_with_nonleading_pivot_and_kernel(self):
        self.assertTrue(bareiss_psd_check(3,[0,0,0,0,4,2,0,2,1]))

    def test_indefinite_zero_diagonal(self):
        self.assertFalse(bareiss_psd_check(2,[0,1,1,0]))

    def test_asymmetric_matrix(self):
        self.assertFalse(bareiss_psd_check(2,[1,0,1,1]))

    def reject_change(self, change):
        c = deepcopy(self.data)
        change(c)
        with self.assertRaises(VerificationError):
            check_integer_link(c)

    def test_negative_multiplier(self):
        self.reject_change(lambda c: c['weights'].__setitem__(0,-1))

    def test_changed_function_target(self):
        self.reject_change(lambda c: c['targetF'].__setitem__(0,c['targetF'][0]+1))

    def test_changed_gram_target(self):
        self.reject_change(lambda c: c['targetQ'].__setitem__(0,c['targetQ'][0]+1))

    def test_changed_matrix_scale(self):
        self.reject_change(lambda c: c['matrices']['M0'].__setitem__('scale',1))

    def test_truncated_row(self):
        self.reject_change(lambda c: c['rowQ'].pop())

    def test_missing_matrix(self):
        self.reject_change(lambda c: c['matrices'].pop('Mts'))

    def test_transposed_weight_layout_is_rejected(self):
        tables = replay_tables(self.data)
        # Source weights are time/endpoint/row; Lean expects row/time/endpoint.
        tables['weights'] = self.data['weights'][:]
        with self.assertRaises(VerificationError):
            check_replay_tables(self.data['nv']+self.data['dim']**2,
                                len(self.data['row_names']),tables)

    def test_changed_linear_time_target_is_rejected(self):
        tables = replay_tables(self.data)
        atoms = self.data['nv']+self.data['dim']**2
        tables['target'][3*atoms] += 1
        with self.assertRaises(VerificationError):
            check_replay_tables(atoms,len(self.data['row_names']),tables)


if __name__ == '__main__':
    unittest.main()
