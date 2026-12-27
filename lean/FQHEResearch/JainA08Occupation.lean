import FQHEResearch.JainA08SqueezeForward
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-! Paper I, §21. Exchange character and labelled Slater coefficients. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Occupation
open FQHEResearch.JainA08Squeeze

variable {n : ℕ}

def Statistics (p : ℕ) (f : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), rename σ f =
    (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℂ)^(p-1))*f

/-- A labelled coefficient is allowed when its occupation lies in the
squeezing closure. The permutation records the particle labels. -/
def Allowed (p : ℕ) (r : Fin n → ℕ) (d : Fin n →₀ ℕ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), Legal (Even p) (d ∘ σ) ∧ Reachable (Even p) r (d ∘ σ)

def Supported (p : ℕ) (r : Fin n → ℕ) (f : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ d, MvPolynomial.coeff d f ≠ 0 → Allowed p r d

theorem mapDomain_swap {d : Fin n →₀ ℕ} {i j : Fin n} (h : d i = d j) :
    Finsupp.mapDomain (Equiv.swap i j) d = d := by
  ext k
  obtain ⟨l,rfl⟩ := (Equiv.swap i j).surjective k
  rw [Finsupp.mapDomain_apply (Equiv.swap i j).injective]
  by_cases hi : l = i
  · rw [hi,Equiv.swap_apply_left,h]
  by_cases hj : l = j
  · rw [hj,Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Repeated powers cannot occur for the fermionic exchange character.
The vanishing is deduced from relabelling, not built into the coefficients. -/
theorem fermion_injective {p : ℕ} (hp : 0 < p) (he : Even p)
    {f : MvPolynomial (Fin n) ℂ} (hf : Statistics p f)
    {d : Fin n →₀ ℕ} (hd : MvPolynomial.coeff d f ≠ 0) :
    Function.Injective d := by
  intro i j h
  by_contra hij
  have ho : Odd (p-1) := Nat.odd_iff.mpr (by rw [Nat.even_iff] at he; omega)
  have hx := coeff_rename_mapDomain _ (Equiv.swap i j).injective f d
  rw [mapDomain_swap h, hf, Equiv.Perm.sign_swap hij] at hx
  have hc : ((((-1 : ℤˣ) : ℤ) : MvPolynomial (Fin n) ℂ)^(p-1)) = C (-1 : ℂ) := by
    simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,ho.neg_one_pow,map_neg,map_one]
  rw [hc, MvPolynomial.coeff_C_mul, neg_one_mul] at hx
  have hz : (2 : ℂ)*MvPolynomial.coeff d f = 0 := by
    rw [two_mul, ← neg_eq_iff_add_eq_zero]
    exact hx
  exact (mul_ne_zero (by norm_num) hd) hz

theorem sorted_legal {p : ℕ} (hp : 0 < p)
    {f : MvPolynomial (Fin n) ℂ} (hf : Statistics p f)
    {d : Fin n →₀ ℕ} (hd : MvPolynomial.coeff d f ≠ 0) :
    Legal (Even p) (d ∘ Tuple.sort d) :=
  ⟨Tuple.monotone_sort d, fun he => (Tuple.monotone_sort d).strictMono_of_injective
    ((fermion_injective hp he hf hd).comp (Tuple.sort d).injective)⟩

theorem Allowed.mapDomain {p : ℕ} {r : Fin n → ℕ} {d : Fin n →₀ ℕ}
    (h : Allowed p r d) (σ : Equiv.Perm (Fin n)) :
    Allowed p r (Finsupp.mapDomain σ d) := by
  obtain ⟨τ,ha,hr⟩ := h
  refine ⟨τ.trans σ, ?_⟩
  have he : (Finsupp.mapDomain σ d) ∘ (τ.trans σ) = d ∘ τ := by
    funext i
    exact Finsupp.mapDomain_apply σ.injective d (τ i)
  rw [he]
  exact ⟨ha,hr⟩

end FQHEResearch.JainA08Occupation
