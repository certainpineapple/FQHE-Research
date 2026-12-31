import FQHEResearch.PairedH03BlueStarts

/-! Exact factorization at a collection of unshifted unlike pairs.
The compulsory arrows are removed before reading the displaced rows. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {m n : ℕ} {A B D S : Finset I}
  {F G : ℂ[X]}

theorem forced_product {R : Type} [CommRing R] {x : I → R} {g : I → I}
    (z : R) (hs : S ⊆ B) (h : ∀ i ∈ S, g i ∉ B ∧ x i = x (g i)) :
    blue z x univ B B =
      (∏ i ∈ S, blueRow z x univ B i (g i)) * blue z x univ B (B \ S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨hiB,hS⟩ := insert_subset_iff.mp hs
    obtain ⟨hg,hx⟩ := h i (mem_insert_self _ _)
    have he : i ≠ g i := by intro he; exact hg (he ▸ hiB)
    let D := B \ insert i S
    have hu : B \ S = insert i D := by
      ext j
      by_cases hj : j = i
      · simp [hj,hiB,hi]
      simp [D,hj]
    have hr := blue_force (x:=x) z B (D:=D) (U:=univ) (i:=i) (j:=g i)
      (by simp [D]) (by simp [D,hg]) (by simp [he.symm]) hx
    rw [ih hS (fun j hj => h j (mem_insert_of_mem hj)),hu,hr,prod_insert hi]
    unfold D
    ring

def shift {n : ℕ} (z : Fin n → ℂ) (a : Fin n × Bool) : ℂ[X] :=
  C (z a.1) + if a.2 then X else 0

theorem shift_coeff (z : Fin n → ℂ) (a : Fin n × Bool) :
    (shift z a).coeff 0 = z a.1 := by
  unfold shift
  split <;> simp

theorem shift_distinct {z : Fin n → ℂ} (hz : Function.Injective z)
    {i j : Fin n × Bool} (h : i.1 ≠ j.1) :
    Starts 0 (shift z i - shift z j) := by
  apply starts_zero
  rw [coeff_sub,shift_coeff,shift_coeff]
  exact sub_ne_zero.mpr (hz.ne h)

theorem shift_same (z : Fin n → ℂ) {i j : Fin n × Bool}
    (h : i.1 = j.1) (he : i ≠ j) : Starts 1 (shift z i - shift z j) := by
  rcases i with ⟨a,u⟩
  rcases j with ⟨b,v⟩
  change a = b at h
  subst b
  cases u <;> cases v
  · contradiction
  · exact ⟨-1,by simp [shift],by simp⟩
  · exact ⟨1,by simp [shift],by simp⟩
  · contradiction

omit [Fintype I] in
theorem row_starts {z : Fin n → ℂ} (hz : Function.Injective z) (u : I → Fin n × Bool)
    {i : I} (hu : ∀ j ∈ S, u i ≠ u j) :
    Starts (S.filter fun j => (u i).1 = (u j).1).card (rowProd (shift z ∘ u) S i) := by
  rw [card_filter]
  apply prod_starts
  intro j hj
  split
  · exact shift_same z (by assumption) (hu j hj)
  exact shift_distinct hz (by assumption)

end FQHEResearch.PairedH03.Graph
