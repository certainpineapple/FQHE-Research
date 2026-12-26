import FQHEResearch.JainA02RelativeOrderExact
import Mathlib.Algebra.BigOperators.Ring.Finset

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02RelativeSpecialization
open FQHEResearch.JainA02RelativeIdeal

variable {R : Type*} [CommRing R]

/-- A literal physical substitution maps every product of c
relative differences to a multiple of D^c whenever all chosen
particle differences map to multiples of D. -/
theorem specialization_generator_dvd {N c : ℕ}
    (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (F : P N→+*R) (D : R)
    (hD : ∀ i∈S,D∣F (diff o i))
    (w : Fin c→{i // i∈S}) :
    D^c∣F (relativeGenerator o S w) := by
  classical
  unfold relativeGenerator
  rw [map_prod]
  have he : (∏ _j : Fin c,D)=D^c := by simp
  rw [← he]
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  exact hD (w j).val (w j).prop

/-- Exact cluster-order transfer under any actual ring-hom.
This is the algebra step producing Eq14's pair-center powers
after variable identification, not a separate assumption of
divisibility of the specialized polynomial. -/
theorem specialization_order_dvd {N c : ℕ}
    (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (F : P N→+*R) (D : R) (hD : ∀ i∈S,D∣F (diff o i))
    (P₀ : P N) (hP : P₀∈relativeIdeal o S c) :
    D^c∣F P₀ := by
  classical
  unfold relativeIdeal at hP
  induction hP using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    exact specialization_generator_dvd S o F D hD w
  | zero => rw [map_zero]; exact dvd_zero _
  | add f g hf hg hF hG => rw [map_add]; exact dvd_add hF hG
  | smul r f hf hF =>
    change D^c∣F (r*f)
    rw [map_mul,mul_comm]
    exact dvd_mul_of_dvd_left hF _

/-- Actual specialization where source particle labels are
mapped to either of two grouped variables. All relative
differences become zero or ±(W−Z), hence the genuine
output is divisible by (W−Z)^c. -/
theorem two_group_rename_dvd {N : ℕ} {J : Type*} [DecidableEq J]
    (ρ : Fin (N+1)→J) (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (a b : J) (ho : ρ o=a∨ρ o=b)
    (hS : ∀ i∈S,ρ i=a∨ρ i=b)
    (c : ℕ) (P₀ : P N) (hP : P₀∈relativeIdeal o S c) :
    ((X b-X a : MvPolynomial J ℂ)^c)∣MvPolynomial.rename ρ P₀ := by
  classical
  refine specialization_order_dvd S o (MvPolynomial.rename ρ).toRingHom (X b-X a) ?_ P₀ hP
  intro i hi
  unfold diff
  rw [map_sub]
  change (X b-X a : MvPolynomial J ℂ) ∣ MvPolynomial.rename ρ (X i)-MvPolynomial.rename ρ (X o)
  rw [MvPolynomial.rename_X,MvPolynomial.rename_X]
  rcases ho with ho|ho <;> rcases hS i hi with h|h
  · simp [ho,h]
  · rw [ho,h]
  · rw [ho,h]
    exact ⟨-1,by ring⟩
  · simp [ho,h]

/-- The literal Eq14 center-center power from the physical
four-particle lower relative-order constraint 6. -/
theorem Eq14_center_center {N : ℕ} {J : Type*} [DecidableEq J]
    (ρ : Fin (N+1)→J) (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (a b : J) (ho : ρ o=a∨ρ o=b) (hS : ∀ i∈S,ρ i=a∨ρ i=b)
    (P₀ : P N) (hP : P₀∈relativeIdeal o S 6) :
    ((X b-X a : MvPolynomial J ℂ)^6)∣MvPolynomial.rename ρ P₀ :=
  two_group_rename_dvd ρ S o a b ho hS 6 P₀ hP

/-- The literal Eq14 center-singleton power from the physical
three-particle lower relative-order constraint 2. -/
theorem Eq14_center_singleton {N : ℕ} {J : Type*} [DecidableEq J]
    (ρ : Fin (N+1)→J) (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (a b : J) (ho : ρ o=a∨ρ o=b) (hS : ∀ i∈S,ρ i=a∨ρ i=b)
    (P₀ : P N) (hP : P₀∈relativeIdeal o S 2) :
    ((X b-X a : MvPolynomial J ℂ)^2)∣MvPolynomial.rename ρ P₀ :=
  two_group_rename_dvd ρ S o a b ho hS 2 P₀ hP

end FQHEResearch.JainA02RelativeSpecialization
