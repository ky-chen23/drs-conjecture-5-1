import DrsConjecture.SmallEndpointCap

namespace DrsConjecture

noncomputable def smallClip (a b x : ℝ) : ℝ := max a (min b x)

noncomputable def smallOverlap (a b x y : ℝ) : ℝ := max 0 (min b y-max a x)

theorem smallOverlap_nonneg (a b x y : ℝ) : 0 ≤ smallOverlap a b x y := le_max_left _ _

theorem smallOverlap_comm (a b x y : ℝ) : smallOverlap a b x y = smallOverlap x y a b := by
  simp only [smallOverlap, min_comm, max_comm]

theorem smallOverlap_eq_clip {a b x y : ℝ} (hab : a ≤ b) (hxy : x ≤ y) :
    smallOverlap a b x y = smallClip x y b-smallClip x y a := by
  unfold smallOverlap smallClip
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Exact overlap accounting for an arbitrary ordered finite partition. -/
theorem small_overlap_sum (t : ℕ → ℝ) (n : ℕ)
    (ht : ∀ i < n, t i ≤ t (i+1)) {x y : ℝ} (hxy : x ≤ y) :
    (∑ i ∈ Finset.range n, smallOverlap (t i) (t (i+1)) x y) =
      smallClip x y (t n)-smallClip x y (t 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => ht i (by omega)), smallOverlap_eq_clip (ht n (by omega)) hxy]
    ring

theorem smallClip_bounds {a b x : ℝ} (hab : a ≤ b) :
    a ≤ smallClip a b x ∧ smallClip a b x ≤ b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- A finite mesh bounds all uniform-step rectangles, even when a step
crosses several mesh boundaries. Only intersection lengths are used. -/
theorem endpoint_mesh_rectangles (K M : ℕ) (l : ℝ) (mesh density : ℕ → ℝ)
    (value : ℕ → ℝ) (hl : 0 ≤ l) (hfirst : mesh 0 = 0)
    (hlast : (K:ℝ)*l ≤ mesh M)
    (hmesh : ∀ i < M, mesh i ≤ mesh (i+1))
    (hdensity : ∀ i < M, 0 ≤ density i)
    (hbound : ∀ j < K, ∀ i < M,
      0 < smallOverlap (mesh i) (mesh (i+1)) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) →
      value j ≤ density i) :
    l*(∑ j ∈ Finset.range K, value j) ≤
      ∑ i ∈ Finset.range M, (mesh (i+1)-mesh i)*density i := by
  let mass (i j : ℕ) := smallOverlap (mesh i) (mesh (i+1)) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l)
  have hrow (j : ℕ) (hj : j < K) : (∑ i ∈ Finset.range M, mass i j) = l := by
    have htime : ((j+1:ℕ):ℝ)*l ≤ (K:ℝ)*l :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hl
    have ht0 : 0 ≤ (j:ℝ)*l := mul_nonneg (Nat.cast_nonneg _) hl
    have htstep : (j:ℝ)*l ≤ ((j+1:ℕ):ℝ)*l := by push_cast; nlinarith
    rw [show (∑ i ∈ Finset.range M, mass i j) =
        smallClip ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) (mesh M)-
          smallClip ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) (mesh 0) from
        small_overlap_sum mesh M hmesh htstep, hfirst]
    rw [smallClip, smallClip, min_eq_left (htime.trans hlast), max_eq_right htstep,
      min_eq_right (ht0.trans htstep), max_eq_left ht0]
    push_cast
    ring
  have hcol (i : ℕ) (hi : i < M) :
      (∑ j ∈ Finset.range K, mass i j) ≤ mesh (i+1)-mesh i := by
    have hgrid : ∀ j < K, (j:ℝ)*l ≤ ((j+1:ℕ):ℝ)*l := by intro j _; push_cast; nlinarith
    have hid : (∑ j ∈ Finset.range K, mass i j) =
        smallClip (mesh i) (mesh (i+1)) ((K:ℝ)*l)-
          smallClip (mesh i) (mesh (i+1)) 0 := by
      dsimp only [mass]
      trans ∑ j ∈ Finset.range K,
        smallOverlap ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) (mesh i) (mesh (i+1))
      · apply Finset.sum_congr rfl
        intro j _
        exact smallOverlap_comm _ _ _ _
      · simpa using small_overlap_sum (fun j : ℕ => (j:ℝ)*l) K hgrid (hmesh i hi)
    rw [hid]
    linarith only [(smallClip_bounds (x := (K:ℝ)*l) (hmesh i hi)).2,
      (smallClip_bounds (x := 0) (hmesh i hi)).1]
  calc
    _ = ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range M, mass i j*value j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_mul, hrow j (Finset.mem_range.mp hj)]
    _ ≤ ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range M, mass i j*density i := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro i hi
      by_cases hm : 0 < mass i j
      · exact mul_le_mul_of_nonneg_left
          (hbound j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi) hm) hm.le
      · have heq : mass i j = 0 := le_antisymm (le_of_not_gt hm) (smallOverlap_nonneg _ _ _ _)
        simp [heq]
    _ = ∑ i ∈ Finset.range M, (∑ j ∈ Finset.range K, mass i j)*density i := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (hcol i (Finset.mem_range.mp hi)) (hdensity i (Finset.mem_range.mp hi)))

theorem endpoint_discrete_density_overlap {c δ τ l a b : ℝ}
    (hl : 0 < l) (hlδ : l ≤ δ) (hτ : 0 < τ) (ha : 0 ≤ a) (j : ℕ)
    (ho : 0 < smallOverlap a b ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l)) :
    endpointDiscreteCap c τ l (j+1) / (((j+1:ℕ):ℝ)*l) ≤ endpointDensityReal c δ τ a b := by
  have ho' : max a ((j:ℝ)*l) < min b (((j+1:ℕ):ℝ)*l) := by
    unfold smallOverlap at ho
    have hh : 0 < min b (((j+1:ℕ):ℝ)*l)-max a ((j:ℝ)*l) := (lt_max_iff.mp ho).resolve_left (by simp)
    linarith
  apply endpoint_discrete_density hl hlδ hτ ha (j+1) (by omega)
    (x := max a ((j:ℝ)*l))
  · have hh := le_max_right a ((j:ℝ)*l)
    push_cast
    nlinarith only [hh]
  · exact ho'.le.trans (min_le_right _ _)
  · exact le_max_left _ _
  · exact ho'.le.trans (min_le_left _ _)

/-- The numerical mesh bounds the exact discrete prefix-cap sum; no
continuum limit or quadrature approximation appears in the conclusion. -/
theorem endpoint_cap_mesh_bound (K M : ℕ) (l c δ τ : ℝ) (mesh density : ℕ → ℝ)
    (hl : 0 < l) (hlδ : l ≤ δ) (hτ : 0 < τ) (hfirst : mesh 0 = 0)
    (hlast : (K:ℝ)*l ≤ mesh M) (hmesh : ∀ i < M, mesh i ≤ mesh (i+1))
    (hm0 : ∀ i < M, 0 ≤ mesh i) (hdensity : ∀ i < M, 0 ≤ density i)
    (hd : ∀ i < M, endpointDensityReal c δ τ (mesh i) (mesh (i+1)) ≤ density i) :
    l*(∑ j ∈ Finset.range K,
      endpointDiscreteCap c τ l (j+1)/(((j+1:ℕ):ℝ)*l)) ≤
      ∑ i ∈ Finset.range M, (mesh (i+1)-mesh i)*density i := by
  apply endpoint_mesh_rectangles K M l mesh density _ hl.le hfirst hlast hmesh hdensity
  intro j _ i hi ho
  exact (endpoint_discrete_density_overlap hl hlδ hτ (hm0 i hi) j ho).trans (hd i hi)

theorem endpoint_cap_weighted_mesh_bound (K M : ℕ) (l c δ τ : ℝ)
    (mesh density weight dissipation : ℕ → ℝ)
    (hl : 0 < l) (hlδ : l ≤ δ) (hτ : 0 < τ) (hfirst : mesh 0 = 0)
    (hlast : (K:ℝ)*l ≤ mesh M) (hmesh : ∀ i < M, mesh i ≤ mesh (i+1))
    (hm0 : ∀ i < M, 0 ≤ mesh i) (hdensity : ∀ i < M, 0 ≤ density i)
    (hweight : ∀ i < M, 0 < weight i)
    (hd : ∀ i < M, endpointDensityReal c δ τ (mesh i) (mesh (i+1)) ≤ density i)
    (hdis : ∀ j < K, ∀ i < M,
      0 < smallOverlap (mesh i) (mesh (i+1)) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) →
      weight i ≤ dissipation j) :
    l*(∑ j ∈ Finset.range K,
      endpointDiscreteCap c τ l (j+1)/((((j+1:ℕ):ℝ)*l)*dissipation j)) ≤
      ∑ i ∈ Finset.range M, (mesh (i+1)-mesh i)*density i/weight i := by
  have hsum : (∑ i ∈ Finset.range M, (mesh (i+1)-mesh i)*density i/weight i) =
      ∑ i ∈ Finset.range M, (mesh (i+1)-mesh i)*(density i/weight i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  apply endpoint_mesh_rectangles K M l mesh (fun i => density i/weight i) _ hl.le hfirst hlast hmesh
    (fun i hi => div_nonneg (hdensity i hi) (hweight i hi).le)
  intro j hj i hi ho
  have hc := (endpoint_discrete_density_overlap hl hlδ hτ (hm0 i hi) j ho).trans (hd i hi)
  have hdis' := hdis j hj i hi ho
  have hp := (hweight i hi).trans_le hdis'
  rw [← div_div]
  exact (div_le_div_of_nonneg_right hc hp.le).trans
    (div_le_div_of_nonneg_left (hdensity i hi) (hweight i hi) hdis')

noncomputable def smallTailMass (E a b : ℝ) : ℝ := max 0 (b-max E a)

theorem smallClip_add_tail {E a b : ℝ} (hab : a ≤ b) :
    smallClip a b E + smallTailMass E a b = b := by
  unfold smallClip smallTailMass
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem endpoint_mesh_split (K M : ℕ) (l : ℝ) (mesh density value : ℕ → ℝ)
    (hl : 0 ≤ l) (hfirst : mesh 0 = 0)
    (hmesh : ∀ i < M, mesh i ≤ mesh (i+1)) (hdensity : ∀ i < M, 0 ≤ density i)
    (hbound : ∀ j < K, ∀ i < M,
      0 < smallOverlap (mesh i) (mesh (i+1)) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) →
      value j ≤ density i) :
    l*(∑ j ∈ Finset.range K, value j) ≤
      (∑ i ∈ Finset.range M, (mesh (i+1)-mesh i)*density i) +
        ∑ j ∈ Finset.range K, smallTailMass (mesh M) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l)*value j := by
  let mass (i j : ℕ) := smallOverlap (mesh i) (mesh (i+1)) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l)
  let tail (j : ℕ) := smallTailMass (mesh M) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l)
  have hrow (j : ℕ) : (∑ i ∈ Finset.range M, mass i j) + tail j = l := by
    have ht0 : 0 ≤ (j:ℝ)*l := mul_nonneg (Nat.cast_nonneg _) hl
    have htstep : (j:ℝ)*l ≤ ((j+1:ℕ):ℝ)*l := by push_cast; nlinarith
    have hs := small_overlap_sum mesh M hmesh htstep
    change (∑ i ∈ Finset.range M, mass i j) = _ at hs
    rw [hs, hfirst]
    have hzero : smallClip ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) 0 = (j:ℝ)*l := by
      rw [smallClip, min_eq_right (ht0.trans htstep), max_eq_left ht0]
    rw [hzero]
    have h := smallClip_add_tail (E := mesh M) htstep
    dsimp only [tail]
    push_cast at h ⊢
    linarith
  have hcol (i : ℕ) (hi : i < M) :
      (∑ j ∈ Finset.range K, mass i j) ≤ mesh (i+1)-mesh i := by
    have hgrid : ∀ j < K, (j:ℝ)*l ≤ ((j+1:ℕ):ℝ)*l := by intro j _; push_cast; nlinarith
    have hid : (∑ j ∈ Finset.range K, mass i j) =
        smallClip (mesh i) (mesh (i+1)) ((K:ℝ)*l)-smallClip (mesh i) (mesh (i+1)) 0 := by
      dsimp only [mass]
      trans ∑ j ∈ Finset.range K,
        smallOverlap ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) (mesh i) (mesh (i+1))
      · apply Finset.sum_congr rfl
        intro j _
        exact smallOverlap_comm _ _ _ _
      · simpa using small_overlap_sum (fun j : ℕ => (j:ℝ)*l) K hgrid (hmesh i hi)
    rw [hid]
    linarith only [(smallClip_bounds (x := (K:ℝ)*l) (hmesh i hi)).2,
      (smallClip_bounds (x := 0) (hmesh i hi)).1]
  have hrows : l*(∑ j ∈ Finset.range K, value j) =
      (∑ j ∈ Finset.range K, ∑ i ∈ Finset.range M, mass i j*value j) +
        ∑ j ∈ Finset.range K, tail j*value j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, ← add_mul, hrow j]
  rw [hrows]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ j ∈ Finset.range K, ∑ i ∈ Finset.range M, mass i j*density i := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro i hi
      by_cases hm : 0 < mass i j
      · exact mul_le_mul_of_nonneg_left
          (hbound j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi) hm) hm.le
      · have heq : mass i j = 0 := le_antisymm (le_of_not_gt hm) (smallOverlap_nonneg _ _ _ _)
        simp [heq]
    _ = ∑ i ∈ Finset.range M, (∑ j ∈ Finset.range K, mass i j)*density i := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (hcol i (Finset.mem_range.mp hi)) (hdensity i (Finset.mem_range.mp hi)))

/-- A reciprocal primitive pays exactly for all step pieces beyond the
last mesh boundary, including the one step that straddles that boundary. -/
theorem endpoint_tail_rectangle {E a b : ℝ} (hE : 0 < E) (hab : a ≤ b) (hb : 0 < b) :
    smallTailMass E a b / b^2 ≤ 1/max E a-1/max E b := by
  by_cases hbE : b ≤ E
  · rw [smallTailMass, max_eq_left (by linarith [le_max_left E a]),
      max_eq_left (hab.trans hbE), max_eq_left hbE]
    simp
  · have hEb : E ≤ b := le_of_not_ge hbE
    have hma : 0 < max E a := hE.trans_le (le_max_left _ _)
    have hmab : max E a ≤ b := max_le hEb hab
    rw [smallTailMass, max_eq_right (sub_nonneg.mpr hmab), max_eq_right hEb]
    apply (div_le_iff₀ (sq_pos_of_pos hb)).mpr
    have heq : (1/max E a-1/b)*b^2-(b-max E a) = (b-max E a)^2/max E a := by
      field_simp [hma.ne', hb.ne']
    have hn := div_nonneg (sq_nonneg (b-max E a)) hma.le
    linarith only [heq, hn]

theorem endpoint_tail_sum (K : ℕ) {E l C : ℝ} (hE : 0 < E) (hl : 0 < l)
    (hC : 0 ≤ C) (value : ℕ → ℝ)
    (hv : ∀ j < K, 0 < smallTailMass E ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) →
      value j ≤ C/(((j+1:ℕ):ℝ)*l)^2) :
    (∑ j ∈ Finset.range K, smallTailMass E ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l)*value j) ≤ C/E := by
  calc
    _ ≤ ∑ j ∈ Finset.range K,
        C*(1/max E ((j:ℝ)*l)-1/max E (((j+1:ℕ):ℝ)*l)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hab : (j:ℝ)*l ≤ ((j+1:ℕ):ℝ)*l := by push_cast; nlinarith
      have hb : 0 < ((j+1:ℕ):ℝ)*l := mul_pos (by positivity) hl
      have hr := mul_le_mul_of_nonneg_left (endpoint_tail_rectangle hE hab hb) hC
      by_cases hm : 0 < smallTailMass E ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l)
      · have hh := mul_le_mul_of_nonneg_left (hv j (Finset.mem_range.mp hj) hm) hm.le
        exact hh.trans (by convert hr using 1; ring)
      · have heq : smallTailMass E ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) = 0 :=
          le_antisymm (le_of_not_gt hm) (le_max_left _ _)
        rw [heq, zero_mul]
        simpa only [heq, zero_div, mul_zero] using hr
    _ = C*(1/E-1/max E ((K:ℝ)*l)) := by
      rw [← Finset.mul_sum]
      have hs := Finset.sum_range_sub (fun j : ℕ => 1/max E ((j:ℝ)*l)) K
      have hsneg := congrArg (fun x : ℝ => -x) hs
      simp only [← Finset.sum_neg_distrib, neg_sub] at hsneg
      simpa only [Nat.cast_zero, zero_mul, max_eq_left hE.le] using
        congrArg (fun x : ℝ => C*x) hsneg
    _ ≤ C/E := by
      have hn := mul_nonneg hC (div_nonneg (by norm_num : (0:ℝ) ≤ 1)
        (hE.le.trans (le_max_left E ((K:ℝ)*l))))
      calc
        _ = C/E-C*(1/max E ((K:ℝ)*l)) := by ring
        _ ≤ C/E := sub_le_self _ hn

theorem endpoint_mesh_locate (mesh : ℕ → ℝ) (M : ℕ) (hfirst : mesh 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) (hxM : x < mesh M) :
    ∃ i < M, mesh i ≤ x ∧ x ≤ mesh (i+1) := by
  induction M with
  | zero => rw [hfirst] at hxM; linarith
  | succ M ih =>
    by_cases h : x < mesh M
    · obtain ⟨i, hi, hlo, hhi⟩ := ih h
      exact ⟨i, by omega, hlo, hhi⟩
    · exact ⟨M, by omega, le_of_not_gt h, hxM.le⟩

theorem endpoint_cap_tail_density {c δ τ E : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ) (hE : 0 < E) :
    endpointCapReal c δ τ E/E ≤ endpointDensityReal c δ τ E (E+δ) := by
  unfold endpointDensityReal
  rw [if_neg hE.ne']
  apply le_min
  · apply (div_le_iff₀ hE).mpr
    apply (min_le_right (c^2*endpointCapArea δ τ E) (c^2*E*(E+δ)/2)).trans
    have hm := mul_nonneg (mul_nonneg (sq_nonneg c) hE.le) hδ
    nlinarith only [hm]
  · exact div_le_div_of_nonneg_right
      (endpointCapReal_mono hδ hτ hE.le (by linarith)) hE.le

/-- Global density controls every individual discrete prefix, including
prefixes beyond the last mesh cell once the cap has saturated. -/
theorem endpoint_global_cap_ratio (M : ℕ) (mesh : ℕ → ℝ) {c δ τ l G : ℝ}
    (hl : 0 < l) (hlδ : l ≤ δ) (hτ : 0 < τ) (hfirst : mesh 0 = 0)
    (hE : 0 < mesh M) (hm0 : ∀ i < M, 0 ≤ mesh i)
    (hd : ∀ i < M, endpointDensityReal c δ τ (mesh i) (mesh (i+1)) ≤ G)
    (hsat : ∀ u, mesh M ≤ u → endpointCapReal c δ τ u ≤ endpointCapReal c δ τ (mesh M))
    (htail : endpointDensityReal c δ τ (mesh M) (mesh M+δ) ≤ G) (n : ℕ) (hn : 0 < n) :
    endpointDiscreteCap c τ l n / ((n:ℝ)*l) ≤ G := by
  have hu : 0 < (n:ℝ)*l := mul_pos (by exact_mod_cast hn) hl
  have hδ := hl.le.trans hlδ
  have hx : 0 ≤ (n:ℝ)*l-l := by
    have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith [hl.le]
  by_cases hxE : (n:ℝ)*l-l < mesh M
  · obtain ⟨i, hi, hlo, hhi⟩ := endpoint_mesh_locate mesh M hfirst hx hxE
    apply (endpoint_discrete_density hl hlδ hτ (hm0 i hi) n hn le_rfl
      (by linarith) hlo hhi).trans (hd i hi)
  · have hEu : mesh M ≤ (n:ℝ)*l := by linarith [le_of_not_gt hxE]
    have hc := (endpoint_discrete_cap_bound (c := c) hl.le hlδ hτ n).trans (hsat _ hEu)
    have hcap0 := endpointCapReal_nonneg (c := c) hδ hτ hE.le
    exact (div_le_div_of_nonneg_right hc hu.le).trans
      ((div_le_div_of_nonneg_left hcap0 hE hEu).trans
        ((endpoint_cap_tail_density hδ hτ hE).trans htail))

theorem endpoint_root_sum_global (K : ℕ) {c τ l G : ℝ} (hl : 0 ≤ l)
    (hcap : ∀ n, 0 < n → endpointDiscreteCap c τ l n / ((n:ℝ)*l) ≤ G) :
    l*(∑ j ∈ Finset.range K, endpointDiscreteCap c τ l (j+1)/(((j+1:ℕ):ℝ)*l)) ≤ G*((K:ℝ)*l) := by
  have hs := Finset.sum_le_sum (s := Finset.range K)
    (fun j _ => hcap (j+1) (by omega))
  have hm := mul_le_mul_of_nonneg_left hs hl
  calc
    _ ≤ l*((K:ℝ)*G) := by simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hm
    _ = G*((K:ℝ)*l) := by ring


theorem endpoint_mesh_overlap_exists (M : ℕ) (mesh : ℕ → ℝ)
    (hfirst : mesh 0 = 0) {l : ℝ} (hl : 0 < l) (j : ℕ)
    (htE : (j:ℝ)*l < mesh M) :
    ∃ i < M, 0 < smallOverlap (mesh i) (mesh (i+1)) ((j:ℝ)*l) (((j+1:ℕ):ℝ)*l) := by
  let a := (j:ℝ)*l
  let b := ((j+1:ℕ):ℝ)*l
  let x := (a+min b (mesh M))/2
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hl.le
  have hab : a < b := by dsimp [a,b]; push_cast; nlinarith
  have haend : a < min b (mesh M) := lt_min hab htE
  have hax : a < x := by dsimp only [x]; linarith
  have hxe : x < mesh M := by dsimp only [x]; linarith [min_le_right b (mesh M)]
  have hxb : x < b := by dsimp only [x]; linarith [min_le_left b (mesh M)]
  have locate (m : ℕ) (hx : x < mesh m) : ∃ i < m, mesh i ≤ x ∧ x < mesh (i+1) := by
    induction m with
    | zero => rw [hfirst] at hx; linarith
    | succ m ih =>
      by_cases h : x < mesh m
      · obtain ⟨i, hi, hlo, hhi⟩ := ih h
        exact ⟨i, by omega, hlo, hhi⟩
      · exact ⟨m, by omega, le_of_not_gt h, hx⟩
  obtain ⟨i, hi, hlo, hhi⟩ := locate M hxe
  refine ⟨i, hi, ?_⟩
  unfold smallOverlap
  apply lt_max_of_lt_right
  have hmin : a < min (mesh (i+1)) b := lt_min (hax.trans hhi) hab
  have hcell : mesh i < min (mesh (i+1)) b := lt_min (hlo.trans_lt hhi) (hlo.trans_lt hxb)
  have hh : max (mesh i) a < min (mesh (i+1)) b := max_lt hcell hmin
  dsimp only [a,b] at hh
  linarith

end DrsConjecture
