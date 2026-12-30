import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/-! Paper II, C02. Algebraic functions on a common branch at infinity.
R can be the domain generated over ℂ[X] by the chosen algebraic germs.
Evaluation is required only eventually for each identity. Poles and
exceptional small fluxes are allowed. -/

open Polynomial Filter
namespace FQHEResearch.ChargedC02

variable (R : Type) [CommRing R] [Algebra ℂ[X] R]

structure Branch where
  algebraic : ∀ a : R, ∃ g : Polynomial ℂ[X], g ≠ 0 ∧ aeval a g = 0
  value : ℕ → R → ℂ
  poly : ∀ f : ℂ[X], ∀ᶠ F in atTop, value F (algebraMap ℂ[X] R f) = f.eval (F : ℂ)
  add : ∀ a b, ∀ᶠ F in atTop, value F (a+b) = value F a + value F b
  mul : ∀ a b, ∀ᶠ F in atTop, value F (a*b) = value F a * value F b

namespace Branch
variable {R} (B : Branch R)

theorem zero : ∀ᶠ F in atTop, B.value F 0 = 0 := by
  simpa using B.poly 0

theorem smul (c : ℂ) (a : R) :
    ∀ᶠ F in atTop, B.value F (algebraMap ℂ[X] R (C c) * a) = c * B.value F a := by
  filter_upwards [B.poly (C c), B.mul (algebraMap ℂ[X] R (C c)) a] with F h h'
  rw [h',h,eval_C]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    ∀ᶠ F in atTop, B.value F (∑ i ∈ s, f i) = ∑ i ∈ s, B.value F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using B.zero
  | @insert i s hi ih =>
    filter_upwards [B.add (f i) (∑ j ∈ s, f j),ih] with F h h'
    rw [Finset.sum_insert hi,Finset.sum_insert hi,h,h']

variable [IsDomain R]

/-- After removing all powers of the indeterminate, the remaining
constant coefficient gives a nonzero polynomial divisible by a. -/
theorem divides_poly (B : Branch R) (a : R) (ha : a ≠ 0) :
    ∃ f : ℂ[X], f ≠ 0 ∧ a ∣ algebraMap ℂ[X] R f := by
  obtain ⟨g,hg,he⟩ := B.algebraic a
  obtain ⟨u,hu,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg 0
  simp only [C_0,sub_zero,X_dvd_iff] at hu hn
  rw [hu,map_mul,map_pow,aeval_X] at he
  have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)
  have hd := map_dvd (aeval a) (X_dvd_sub_C (p:=u))
  rw [map_sub,hz,zero_sub,dvd_neg,aeval_X,aeval_C] at hd
  exact ⟨u.coeff 0,hn,hd⟩

theorem eq_zero_of_cofinal {a : R} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hz : ∀ᶠ k in atTop, B.value (φ k) a = 0) : a = 0 := by
  by_contra ha
  obtain ⟨f,hf,b,hb⟩ := B.divides_poly a ha
  have he : ∀ᶠ k in atTop, f.eval (φ k : ℂ) = 0 := by
    filter_upwards [hz,hφ.eventually (B.mul a b),hφ.eventually (B.poly f)] with k h h₁ h₂
    rw [← h₂,hb,h₁,h,zero_mul]
  apply hf
  apply Polynomial.eq_zero_of_infinite_isRoot
  intro hfin
  have hs : {n : ℕ | f.IsRoot (n : ℂ)}.Finite :=
    hfin.preimage (Set.injOn_of_injective (Nat.cast_injective (R:=ℂ)))
  obtain ⟨m,hm⟩ := hs.bddAbove
  obtain ⟨k,hk,hgt⟩ := (he.and (hφ.eventually (eventually_gt_atTop m))).exists
  exact not_le_of_gt hgt (hm (show φ k ∈ {n : ℕ | f.IsRoot (n : ℂ)} from hk))

end Branch
end FQHEResearch.ChargedC02
