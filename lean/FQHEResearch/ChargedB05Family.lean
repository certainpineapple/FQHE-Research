import FQHEResearch.ChargedB05Ladder

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA02PhysicalHilbert JainA02UnitaryHighestSpan

variable {q p m J K : ℕ} {v w : H q (p*q+m)}

abbrev PairIndex (J K : ℕ) := Fin (J+1) ⊕ Fin (K+1)

noncomputable def family (p m J K : ℕ) (v w : H q (p*q+m)) :
    PairIndex J K → H q (p*q+m) :=
  Sum.elim (ladder (p:=p) (m:=m) v) (ladder (p:=p) (m:=m) w)

theorem family_independent (h : Peak p m J v) (h' : Peak p m K w) (hne : J ≠ K) :
    LinearIndependent ℂ (family p m J K v w) := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro i
    cases i with
    | inl i => exact h.terminates.2 i
    | inr j => exact h'.terminates.2 j
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact h.orthogonal i j (fun e=>hij (congrArg Sum.inl e))
      | inr j => exact h.disjoint h' hne i j
    | inr i =>
      cases j with
      | inl j => exact h'.disjoint h (Ne.symm hne) i j
      | inr j => exact h'.orthogonal i j (fun e=>hij (congrArg Sum.inr e))

theorem family_extra (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (h : Peak p m J v) (h' : Peak p m K w) (i : PairIndex J K) :
    family p m J K v w i ∈ (sector p m q)ᗮ := by
  have hl := (sector_orthogonal hp hm).2.1
  cases i with
  | inl j => exact descent_mem _ _ hl v h.extra j.val
  | inr j => exact descent_mem _ _ hl w h'.extra j.val

theorem family_admitted (h : Peak p m J v) (h' : Peak p m K w) (i : PairIndex J K) :
    family p m J K v w i ∈ admitted p m q := by
  have hl := (physical_stable _ (U_axis p m q)).2.1
  cases i with
  | inl j => exact descent_mem _ _ hl v h.mem j.val
  | inr j => exact descent_mem _ _ hl w h'.mem j.val

theorem family_mod_independent (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (h : Peak p m J v) (h' : Peak p m K w) (hne : J ≠ K) :
    LinearIndependent ℂ ((sector p m q).mkQ ∘ family p m J K v w) := by
  have he : Submodule.span ℂ (Set.range (family p m J K v w)) ≤ (sector p m q)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact family_extra hp hm h h' i
  apply (family_independent h h' hne).map
  rw [Submodule.ker_mkQ]
  exact disjoint_iff_inf_le.mpr fun x hx=>sector_zero x hx.2 (he hx.1)

theorem family_dimension (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (h : Peak p m J v) (h' : Peak p m K w) (hne : J ≠ K) :
    Module.finrank ℂ (Submodule.span ℂ
      (Set.range ((sector p m q).mkQ ∘ family p m J K v w))) = J+1+(K+1) := by
  rw [finrank_span_eq_card (family_mod_independent hp hm h h' hne),
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

end FQHEResearch.Exciton
