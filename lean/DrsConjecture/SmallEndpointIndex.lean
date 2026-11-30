import DrsConjecture.SmallEndpointReplay

namespace DrsConjecture.SmallNumerics

/-- A chunk checks the actual budget and the length of its actual mesh prefix
for each index. The finite quantifier is executed only on a concrete chunk. -/
def checkEndpointChunk (mesh : List ℚ) (times : List (ℚ × Option ℚ))
    (bound : ℚ) (counts : Array ℕ) (chunk : ℕ) : Bool :=
  (List.range 10).all fun offset =>
    let i := 10*chunk+offset
    let tc := times[i]!
    let p : EndpointInput := ⟨⟨11/6,1/64⟩,mesh,tc.1,tc.2⟩
    checkEndpointLe p bound && checkEndpointPrefix p (counts.getD i 0)

theorem checkEndpointChunk_sound (mesh : List ℚ) (times : List (ℚ × Option ℚ))
    (bound : ℚ) (counts : Array ℕ) (chunk offset : ℕ) (hoff : offset < 10)
    (hc : checkEndpointChunk mesh times bound counts chunk = true) :
    let tc := times[10*chunk+offset]!
    let p : EndpointInput := ⟨⟨11/6,1/64⟩,mesh,tc.1,tc.2⟩
    checkEndpointLe p bound = true ∧ ∃ n, checkEndpointPrefix p n = true := by
  have h := List.all_eq_true.mp hc offset (List.mem_range.mpr hoff)
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, _, h.2⟩

theorem endpointChecks_of_chunks {mesh : List ℚ} {times : List (ℚ × Option ℚ)}
    {bound : ℚ} {counts : Array ℕ} {chunks : ℕ} (hlen : times.length = 10*chunks)
    (hc : ∀ i : Fin chunks, checkEndpointChunk mesh times bound counts i = true)
    {tc : ℚ × Option ℚ} (ht : tc ∈ times) :
    let p : EndpointInput := ⟨⟨11/6,1/64⟩,mesh,tc.1,tc.2⟩
    checkEndpointLe p bound = true ∧ ∃ n, checkEndpointPrefix p n = true := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem ht
  have h := checkEndpointChunk_sound mesh times bound counts (i/10) (i%10) (by omega)
    (hc ⟨i/10, by omega⟩)
  simpa only [Nat.div_add_mod, getElem!_pos times i hi, he] using h

end DrsConjecture.SmallNumerics
