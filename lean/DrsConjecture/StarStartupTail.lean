import DrsConjecture.TailDeterminant

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pure interval arithmetic for the 34 local star startups. -/
theorem star_startup_exists_of_local (C : CanonicalDrs H)
    (hlo : 1 / 14 ≤ C.lam) (hhi : C.lam ≤ 1 / 3)
    (hstart9 : C.lam = 1/3 → W_pot C 8 ≤ ‖C.w 0‖^2)
    (hstart : ∀ n : ℕ, 10 ≤ n → n ≤ 42 → 3/(n:ℝ) ≤ C.lam →
      C.lam ≤ 3/((n-1:ℕ):ℝ) → W_pot C (n-1) ≤ ‖C.w 0‖^2) :
    ∃ n : ℕ, 9 ≤ n ∧ n ≤ 42 ∧ 3 ≤ (n : ℝ) * C.lam ∧
      ((n-1 : ℕ) : ℝ) * C.lam < 3 ∧ W_pot C (n-1) ≤ ‖C.w 0‖^2 := by
  by_cases h9 : C.lam = 1 / 3
  · refine ⟨9, by omega, by omega, ?_, ?_, hstart9 h9⟩ <;> norm_num [h9]
  have hlt : C.lam < 1/3 := lt_of_le_of_ne hhi h9
  by_cases h10 : 3 / 10 ≤ C.lam
  · refine ⟨10, by omega, by omega, ?_, ?_, hstart 10 (by omega) (by omega) h10 (by norm_num; exact hhi)⟩
    · norm_num; nlinarith only [h10]
    · norm_num; nlinarith only [hlt]
  by_cases h11 : 3 / 11 ≤ C.lam
  · refine ⟨11, by omega, by omega, ?_, ?_, hstart 11 (by omega) (by omega) h11 (by exact le_of_lt (lt_of_not_ge h10))⟩
    · norm_num; nlinarith only [h11]
    · norm_num; nlinarith only [h10]
  by_cases h12 : 3 / 12 ≤ C.lam
  · refine ⟨12, by omega, by omega, ?_, ?_, hstart 12 (by omega) (by omega) h12 (by exact le_of_lt (lt_of_not_ge h11))⟩
    · norm_num; nlinarith only [h12]
    · norm_num; nlinarith only [h11]
  by_cases h13 : 3 / 13 ≤ C.lam
  · refine ⟨13, by omega, by omega, ?_, ?_, hstart 13 (by omega) (by omega) h13 (by exact le_of_lt (lt_of_not_ge h12))⟩
    · norm_num; nlinarith only [h13]
    · norm_num; nlinarith only [h12]
  by_cases h14 : 3 / 14 ≤ C.lam
  · refine ⟨14, by omega, by omega, ?_, ?_, hstart 14 (by omega) (by omega) h14 (by exact le_of_lt (lt_of_not_ge h13))⟩
    · norm_num; nlinarith only [h14]
    · norm_num; nlinarith only [h13]
  by_cases h15 : 3 / 15 ≤ C.lam
  · refine ⟨15, by omega, by omega, ?_, ?_, hstart 15 (by omega) (by omega) h15 (by exact le_of_lt (lt_of_not_ge h14))⟩
    · norm_num; nlinarith only [h15]
    · norm_num; nlinarith only [h14]
  by_cases h16 : 3 / 16 ≤ C.lam
  · refine ⟨16, by omega, by omega, ?_, ?_, hstart 16 (by omega) (by omega) h16 (by exact le_of_lt (lt_of_not_ge h15))⟩
    · norm_num; nlinarith only [h16]
    · norm_num; nlinarith only [h15]
  by_cases h17 : 3 / 17 ≤ C.lam
  · refine ⟨17, by omega, by omega, ?_, ?_, hstart 17 (by omega) (by omega) h17 (by exact le_of_lt (lt_of_not_ge h16))⟩
    · norm_num; nlinarith only [h17]
    · norm_num; nlinarith only [h16]
  by_cases h18 : 3 / 18 ≤ C.lam
  · refine ⟨18, by omega, by omega, ?_, ?_, hstart 18 (by omega) (by omega) h18 (by exact le_of_lt (lt_of_not_ge h17))⟩
    · norm_num; nlinarith only [h18]
    · norm_num; nlinarith only [h17]
  by_cases h19 : 3 / 19 ≤ C.lam
  · refine ⟨19, by omega, by omega, ?_, ?_, hstart 19 (by omega) (by omega) h19 (by exact le_of_lt (lt_of_not_ge h18))⟩
    · norm_num; nlinarith only [h19]
    · norm_num; nlinarith only [h18]
  by_cases h20 : 3 / 20 ≤ C.lam
  · refine ⟨20, by omega, by omega, ?_, ?_, hstart 20 (by omega) (by omega) h20 (by exact le_of_lt (lt_of_not_ge h19))⟩
    · norm_num; nlinarith only [h20]
    · norm_num; nlinarith only [h19]
  by_cases h21 : 3 / 21 ≤ C.lam
  · refine ⟨21, by omega, by omega, ?_, ?_, hstart 21 (by omega) (by omega) h21 (by exact le_of_lt (lt_of_not_ge h20))⟩
    · norm_num; nlinarith only [h21]
    · norm_num; nlinarith only [h20]
  by_cases h22 : 3 / 22 ≤ C.lam
  · refine ⟨22, by omega, by omega, ?_, ?_, hstart 22 (by omega) (by omega) h22 (by exact le_of_lt (lt_of_not_ge h21))⟩
    · norm_num; nlinarith only [h22]
    · norm_num; nlinarith only [h21]
  by_cases h23 : 3 / 23 ≤ C.lam
  · refine ⟨23, by omega, by omega, ?_, ?_, hstart 23 (by omega) (by omega) h23 (by exact le_of_lt (lt_of_not_ge h22))⟩
    · norm_num; nlinarith only [h23]
    · norm_num; nlinarith only [h22]
  by_cases h24 : 3 / 24 ≤ C.lam
  · refine ⟨24, by omega, by omega, ?_, ?_, hstart 24 (by omega) (by omega) h24 (by exact le_of_lt (lt_of_not_ge h23))⟩
    · norm_num; nlinarith only [h24]
    · norm_num; nlinarith only [h23]
  by_cases h25 : 3 / 25 ≤ C.lam
  · refine ⟨25, by omega, by omega, ?_, ?_, hstart 25 (by omega) (by omega) h25 (by exact le_of_lt (lt_of_not_ge h24))⟩
    · norm_num; nlinarith only [h25]
    · norm_num; nlinarith only [h24]
  by_cases h26 : 3 / 26 ≤ C.lam
  · refine ⟨26, by omega, by omega, ?_, ?_, hstart 26 (by omega) (by omega) h26 (by exact le_of_lt (lt_of_not_ge h25))⟩
    · norm_num; nlinarith only [h26]
    · norm_num; nlinarith only [h25]
  by_cases h27 : 3 / 27 ≤ C.lam
  · refine ⟨27, by omega, by omega, ?_, ?_, hstart 27 (by omega) (by omega) h27 (by exact le_of_lt (lt_of_not_ge h26))⟩
    · norm_num; nlinarith only [h27]
    · norm_num; nlinarith only [h26]
  by_cases h28 : 3 / 28 ≤ C.lam
  · refine ⟨28, by omega, by omega, ?_, ?_, hstart 28 (by omega) (by omega) h28 (by exact le_of_lt (lt_of_not_ge h27))⟩
    · norm_num; nlinarith only [h28]
    · norm_num; nlinarith only [h27]
  by_cases h29 : 3 / 29 ≤ C.lam
  · refine ⟨29, by omega, by omega, ?_, ?_, hstart 29 (by omega) (by omega) h29 (by exact le_of_lt (lt_of_not_ge h28))⟩
    · norm_num; nlinarith only [h29]
    · norm_num; nlinarith only [h28]
  by_cases h30 : 3 / 30 ≤ C.lam
  · refine ⟨30, by omega, by omega, ?_, ?_, hstart 30 (by omega) (by omega) h30 (by exact le_of_lt (lt_of_not_ge h29))⟩
    · norm_num; nlinarith only [h30]
    · norm_num; nlinarith only [h29]
  by_cases h31 : 3 / 31 ≤ C.lam
  · refine ⟨31, by omega, by omega, ?_, ?_, hstart 31 (by omega) (by omega) h31 (by exact le_of_lt (lt_of_not_ge h30))⟩
    · norm_num; nlinarith only [h31]
    · norm_num; nlinarith only [h30]
  by_cases h32 : 3 / 32 ≤ C.lam
  · refine ⟨32, by omega, by omega, ?_, ?_, hstart 32 (by omega) (by omega) h32 (by exact le_of_lt (lt_of_not_ge h31))⟩
    · norm_num; nlinarith only [h32]
    · norm_num; nlinarith only [h31]
  by_cases h33 : 3 / 33 ≤ C.lam
  · refine ⟨33, by omega, by omega, ?_, ?_, hstart 33 (by omega) (by omega) h33 (by exact le_of_lt (lt_of_not_ge h32))⟩
    · norm_num; nlinarith only [h33]
    · norm_num; nlinarith only [h32]
  by_cases h34 : 3 / 34 ≤ C.lam
  · refine ⟨34, by omega, by omega, ?_, ?_, hstart 34 (by omega) (by omega) h34 (by exact le_of_lt (lt_of_not_ge h33))⟩
    · norm_num; nlinarith only [h34]
    · norm_num; nlinarith only [h33]
  by_cases h35 : 3 / 35 ≤ C.lam
  · refine ⟨35, by omega, by omega, ?_, ?_, hstart 35 (by omega) (by omega) h35 (by exact le_of_lt (lt_of_not_ge h34))⟩
    · norm_num; nlinarith only [h35]
    · norm_num; nlinarith only [h34]
  by_cases h36 : 3 / 36 ≤ C.lam
  · refine ⟨36, by omega, by omega, ?_, ?_, hstart 36 (by omega) (by omega) h36 (by exact le_of_lt (lt_of_not_ge h35))⟩
    · norm_num; nlinarith only [h36]
    · norm_num; nlinarith only [h35]
  by_cases h37 : 3 / 37 ≤ C.lam
  · refine ⟨37, by omega, by omega, ?_, ?_, hstart 37 (by omega) (by omega) h37 (by exact le_of_lt (lt_of_not_ge h36))⟩
    · norm_num; nlinarith only [h37]
    · norm_num; nlinarith only [h36]
  by_cases h38 : 3 / 38 ≤ C.lam
  · refine ⟨38, by omega, by omega, ?_, ?_, hstart 38 (by omega) (by omega) h38 (by exact le_of_lt (lt_of_not_ge h37))⟩
    · norm_num; nlinarith only [h38]
    · norm_num; nlinarith only [h37]
  by_cases h39 : 3 / 39 ≤ C.lam
  · refine ⟨39, by omega, by omega, ?_, ?_, hstart 39 (by omega) (by omega) h39 (by exact le_of_lt (lt_of_not_ge h38))⟩
    · norm_num; nlinarith only [h39]
    · norm_num; nlinarith only [h38]
  by_cases h40 : 3 / 40 ≤ C.lam
  · refine ⟨40, by omega, by omega, ?_, ?_, hstart 40 (by omega) (by omega) h40 (by exact le_of_lt (lt_of_not_ge h39))⟩
    · norm_num; nlinarith only [h40]
    · norm_num; nlinarith only [h39]
  by_cases h41 : 3 / 41 ≤ C.lam
  · refine ⟨41, by omega, by omega, ?_, ?_, hstart 41 (by omega) (by omega) h41 (by exact le_of_lt (lt_of_not_ge h40))⟩
    · norm_num; nlinarith only [h41]
    · norm_num; nlinarith only [h40]
  refine ⟨42, by omega, by omega, ?_, ?_, hstart 42 (by omega) (by omega)
    (by norm_num; exact hlo) (by exact le_of_lt (lt_of_not_ge h41))⟩
  · norm_num; nlinarith only [hlo]
  · norm_num; nlinarith only [h41]

/-- Pure induction from a star startup at the first index crossing 3/λ. -/
theorem canonical_star_tail_of_startup (C : CanonicalDrs H) (hr : C.r = 64 / 35)
    (hhi : C.lam ≤ 1 / 3) (n : ℕ) (hn9 : 9 ≤ n)
    (hnlam : 3 ≤ (n:ℝ)*C.lam) (hprev : ((n-1:ℕ):ℝ)*C.lam < 3)
    (hstart : W_pot C (n-1) ≤ ‖C.w 0‖^2) (N : ℕ)
    (hN : 3 ≤ ((N:ℝ)+1)*C.lam) :
    4*(1+(N:ℝ)*C.lam)*(C.f (C.y N)+C.g (C.y N)) ≤ ‖C.w 0‖^2 := by
  have hnreal : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  have hstep : ∀ k ≥ n-1, W_pot C (k+1) ≤ W_pot C k := by
    intro k hk
    apply shifted_tail_descent_small_at_startup C hr hhi
    have hkR : ((n-1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [C.hlam]
  have hterm : 1 ≤ ((n-1 : ℕ) : ℝ)*C.lam := by nlinarith
  have hmN : n-1 ≤ N := by
    by_contra h
    have hnat : N+1 ≤ n-1 := by omega
    have hcast : (N : ℝ)+1 ≤ ((n-1 : ℕ) : ℝ) := by exact_mod_cast hnat
    nlinarith [C.hlam]
  exact tail_induction_W C (Or.inr hr) hstart hstep hterm hmN

end DrsConjecture
