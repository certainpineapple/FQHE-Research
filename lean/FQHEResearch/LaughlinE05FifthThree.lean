import FQHEResearch.LaughlinE05Fifth

namespace FQHEResearch.LaughlinE05
noncomputable section

variable {L flux : ℕ}

theorem finite_contracts (hf : L ≤ flux) (x : Ket 3 L) :
    (∀ i, InSpace (windowSupport 2 5 L (show 5+1=2*3 by decide)) (remove flux i x)) ↔
    (∀ t, contract 2 L t x.1 ∈ windowSupport 2 5 L (show 5+1=2*3 by decide)) ∧
    (∀ t, contract 2 L t x.2 ∈ windowSupport 2 5 L (show 5+1=2*3 by decide)) := by
  constructor
  · intro h
    have h' (t : ℕ) : contract 2 L t x.1 ∈ windowSupport 2 5 L (show 5+1=2*3 by decide) ∧
        contract 2 L t x.2 ∈ windowSupport 2 5 L (show 5+1=2*3 by decide) := by
      by_cases ht : t ≤ L
      · exact (remove_mem hf ⟨t,by omega⟩ x _).mp (h ⟨t,by omega⟩)
      · rw [contract_high _ (by omega),contract_high _ (by omega)]
        exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
    exact ⟨fun t => (h' t).1,fun t => (h' t).2⟩
  · rintro ⟨h,h'⟩ i
    rw [remove_mem hf]
    exact ⟨h _,h' _⟩

theorem fifth_three (hf : L ≤ flux) (hL : 5 ≤ L) (x : Ket 3 L) :
    (Kills (fifthTerms L 3) x ∧
      ∀ i, InSpace (windowSupport 2 5 L (show 5+1=2*3 by decide)) (remove flux i x)) ↔
    InSpace (windowSupport 3 5 L (show 5+1=2*3 by decide)) x := by
  change (Kills (squareFamily (tripleFamily L)) x ∧ _) ↔ _
  rw [squareFamily_kills,finite_contracts hf]
  constructor
  · rintro ⟨ht,hc,hc'⟩
    have ht1 := (tripleFamily_zero x.1).mp (fun i => (ht i).1)
    have ht2 := (tripleFamily_zero x.2).mp (fun i => (ht i).2)
    exact ⟨(triplePass_iff hL x.1).mpr ⟨hc,ht1⟩,
      (triplePass_iff hL x.2).mpr ⟨hc',ht2⟩⟩
  · rintro ⟨h,h'⟩
    obtain ⟨hc,ht⟩ := (triplePass_iff hL _).mp h
    obtain ⟨hc',ht'⟩ := (triplePass_iff hL _).mp h'
    exact ⟨fun i => ⟨(tripleFamily_zero x.1).mpr ht i,(tripleFamily_zero x.2).mpr ht' i⟩,
      hc,hc'⟩

end
end FQHEResearch.LaughlinE05
