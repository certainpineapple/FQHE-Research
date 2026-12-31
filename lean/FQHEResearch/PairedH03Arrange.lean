import FQHEResearch.PairedH03Bins

/-! Canonical representatives of the four classes of labels. -/
noncomputable section
namespace FQHEResearch.PairedH03
open Finset MvPolynomial

variable {k s : ℕ} {I : Type} [DecidableEq I] [Fintype I]
  {u : Fin k → I} {a : Fin s → I}

theorem Good.cover (h : Good u a) (x : I) (hx : x ∈ Set.range u ∨ x ∈ Set.range a) :
    ∃ y, entry u a y = x := by
  have hp (r : ℕ × ℕ) (hr : bin u a x = r) :
      ∃ i, (listBin u a r i).val = x := by
    obtain ⟨i,hi⟩ := (listBin u a r).surjective ⟨x,hr⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  by_cases hu : x ∈ Set.range u
  · obtain ⟨i,rfl⟩ := hu
    have he := mult_inj h.inj i
    have hc := h.center i
    interval_cases ha : multiplicityAt a (u i)
    · obtain ⟨j,hj⟩ := hp (1,0) (Prod.ext he ha)
      exact ⟨.inl (.inl j),hj⟩
    · obtain ⟨j,hj⟩ := hp (1,1) (Prod.ext he ha)
      exact ⟨.inr (.inl j),hj⟩
    · obtain ⟨j,hj⟩ := hp (1,2) (Prod.ext he ha)
      exact ⟨.inl (.inr j),hj⟩
  have h0 := (mult_zero_iff u x).mpr hu
  have h1 : multiplicityAt a x = 1 := by
    have hn : multiplicityAt a x ≠ 0 := fun h => (mult_zero_iff a x).mp h (hx.resolve_left hu)
    have := h.free _ hu
    omega
  obtain ⟨j,hj⟩ := hp (0,1) (Prod.ext h0 h1)
  exact ⟨.inr (.inr j),hj⟩

omit [Fintype I] in
theorem mult_comp {J : Type} [DecidableEq J] {f : I → J} (hf : Function.Injective f)
    (u : Fin k → I) (i : I) :
    multiplicityAt (f ∘ u) (f i) = multiplicityAt u i := by
  simp [multiplicityAt,hf.eq_iff]

theorem Good.arrange (h : Good u a) :
    ∃ (w : Fin k → Labels (profile u a)) (b : Fin s → Labels (profile u a)),
      Layout _ w b ∧ entry u a ∘ w = u ∧ entry u a ∘ b = a := by
  choose w hw using fun i => h.cover (u i) (Or.inl ⟨i,rfl⟩)
  choose b hb using fun i => h.cover (a i) (Or.inr ⟨i,rfl⟩)
  have hu : entry u a ∘ w = u := funext hw
  have ha : entry u a ∘ b = a := funext hb
  refine ⟨w,b,?_,hu,ha⟩
  intro i
  rw [← entry_bin,bin,bin,← mult_comp (entry_inj u a) w,← mult_comp (entry_inj u a) b,hu,ha]

end FQHEResearch.PairedH03
