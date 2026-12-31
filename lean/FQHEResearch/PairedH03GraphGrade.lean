import FQHEResearch.PairedH03Internal
import FQHEResearch.PairedH03Average

/-! Exact homogeneous degrees of the directed ordinary lift. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

open MvPolynomial JainA02RelativeIdeal

variable {N : ℕ} {x : I → P N}

omit [Fintype I] [DecidableEq I] in
theorem row_grade (hx : ∀ i, IsHomogeneous (x i) 1) (S : Finset I) (i : I) :
    IsHomogeneous (rowProd x S i) S.card := by
  simpa using IsHomogeneous.prod S (fun j => x i-x j) (fun _ => 1)
    (fun j _ => (hx i).sub (hx j))

omit [Fintype I] in
theorem red_grade (hx : ∀ i, IsHomogeneous (x i) 1) (A : Finset I) :
    IsHomogeneous (red x A) (A.card*(A.card-1)) := by
  simpa using IsHomogeneous.prod A (fun i => rowProd x (A.erase i) i)
    (fun _ => A.card-1) (fun i hi => by
      rw [← card_erase_of_mem hi]; exact row_grade hx _ _)

omit [Fintype I] in
theorem blue_grade (hx : ∀ i, IsHomogeneous (x i) 1) (z : ℂ) (hb : B ⊆ U)
    (hp : admissible B U p) : IsHomogeneous (blueTerm (C z) x U B B p) (B.card*(U.card-2)) := by
  have hg (i) (hi : i ∈ B) : IsHomogeneous (blueRow (C z) x U B i (p i)) (U.card-2) := by
    obtain ⟨h₁,h₂,_⟩ := hp.1 _ hi
    have h := row_grade hx ((U.erase i).erase (p i)) i
    rw [card_erase_of_mem (mem_erase.mpr ⟨h₂,h₁⟩),card_erase_of_mem (hb hi)] at h
    unfold blueRow
    split
    · simpa using (isHomogeneous_C (Fin (N+1)) z).mul h
    rw [one_mul]
    exact h
  simpa using IsHomogeneous.prod B (fun i => blueRow (C z) x U B i (p i))
    (fun _ => U.card-2) hg

theorem paint_grade (hx : ∀ i, IsHomogeneous (x i) 1) (z : ℂ) (hb : B ⊆ U) :
    IsHomogeneous (paint (C z) x U B) (cost U.card B.card) := by
  have hr := red_grade hx (U \ B)
  have he := card_inter_add_card_sdiff U B
  rw [inter_eq_right.mpr hb] at he
  rw [show (U \ B).card = U.card-B.card by omega] at hr
  rw [paint_eq]
  exact homog_sum _ _ fun p hp => hr.mul (blue_grade hx z hb (arrows_iff.mp hp))

theorem cost_eq_degree (a b : ℕ) (hb : 2 ≤ a+b) :
    (cost (a+b) b : ℤ) = degree (a+b) + neutral ((b:ℤ)-a) := by
  have he : a*(a-1)+a = a*a := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (by nlinarith)]
  have h₁ : (a:ℤ)*↑(a-1 : ℕ)+a = a*a := by exact_mod_cast he
  have h₂ : (↑(a+b:ℕ) : ℤ)%2 = ((b:ℤ)-a)%2 := by omega
  have h₃ := degree_four (a+b)
  unfold cost
  rw [Nat.add_sub_cancel]
  push_cast [Nat.cast_sub hb] at *
  linarith [neutral_four ((b:ℤ)-a)]

end FQHEResearch.PairedH03.Graph
