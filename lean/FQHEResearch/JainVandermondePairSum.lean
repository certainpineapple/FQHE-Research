import FQHEResearch.JainSlaterGroups
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Ring.Finset

open Equiv Equiv.Perm
open scoped BigOperators

namespace FQHEResearch.JainVandermondePairSum

open FQHEResearch.JainSlaterGroups

abbrev PairPreserving (n : ℕ) :=
  {π : Equiv.Perm (Fin n × Bool) // ∀ j b,(π (j,b)).1=j}

/-- Actual pair-preserving Vandermonde permutations are in bijection
with independent permutations of the two labels in every pair. -/
noncomputable def pairPermEquiv (n : ℕ) :
    (Fin n → Equiv.Perm Bool) ≃ PairPreserving n := by
  classical
  let f : (Fin n → Equiv.Perm Bool) → PairPreserving n :=
    fun u => ⟨prodCongrRight u,by intros; rfl⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v h
    have he := congrArg Subtype.val h
    funext j
    ext b
    exact congrArg Prod.snd (congrArg (fun π : Equiv.Perm (Fin n × Bool) => π (j,b)) he)
  · intro π
    obtain ⟨u,h,_⟩ := pairPreserving_decomposition π.val π.prop
    exact ⟨u,Subtype.ext h.symm⟩

private theorem bool_perm_one_or_swap (u : Equiv.Perm Bool) :
    u=1 ∨ u=Equiv.swap false true := by
  cases h₀ : u false <;> cases h₁ : u true
  · exact False.elim (Bool.false_ne_true (u.injective (h₀.trans h₁.symm)))
  · left
    ext b
    cases b <;> simp [h₀,h₁]
  · right
    ext b
    cases b <;> simp [h₀,h₁,Equiv.swap_apply_def]
  · exact False.elim (Bool.false_ne_true (u.injective (h₀.trans h₁.symm)))

noncomputable def boolPermEquiv : Bool ≃ Equiv.Perm Bool := by
  let f : Bool → Equiv.Perm Bool := fun b => if b then Equiv.swap false true else 1
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    cases a <;> cases b
    · rfl
    · have h := congrArg (fun e : Equiv.Perm Bool => e false) hab
      simp [f,Equiv.swap_apply_left] at h
    · have h := congrArg (fun e : Equiv.Perm Bool => e false) hab
      simp [f,Equiv.swap_apply_left] at h
    · rfl
  · intro u
    rcases bool_perm_one_or_swap u with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

/-- Signed residual monomial of one actual saturated Vandermonde pair.
After dehomogenizing the later particle and removing the common
base exponent, the exponent of X is 0 or 1 depending on the swap. -/
noncomputable def pairTerm {n : ℕ} (j : Fin n) (u : Equiv.Perm Bool) :
    MvPolynomial (Fin n) ℝ :=
  ((sign u : ℤ) : MvPolynomial (Fin n) ℝ)*
    (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)^(if u false then 1 else 0 : ℕ)

theorem pairTerm_sum {n : ℕ} (j : Fin n) :
    (∑ u : Equiv.Perm Bool,pairTerm j u)=1-(MvPolynomial.X j : MvPolynomial (Fin n) ℝ) := by
  classical
  rw [← boolPermEquiv.sum_comp,Fintype.sum_bool]
  change pairTerm j (Equiv.swap false true)+pairTerm j 1=_
  simp [pairTerm,Equiv.swap_apply_left,sign_swap Bool.false_ne_true,sub_eq_add_neg] <;> ring

/-- Whole-copy residual monomial with the actual global sign
of the pair-preserving permutation. -/
noncomputable def saturatedMonomial {n : ℕ} (π : PairPreserving n) :
    MvPolynomial (Fin n) ℝ :=
  ((sign π.val : ℤ) : MvPolynomial (Fin n) ℝ)*
    ∏ j : Fin n,(MvPolynomial.X j : MvPolynomial (Fin n) ℝ)^(if (π.val (j,false)).2 then 1 else 0 : ℕ)

theorem saturatedMonomial_product {n : ℕ} (u : Fin n → Equiv.Perm Bool) :
    saturatedMonomial (pairPermEquiv n u)=∏ j,pairTerm j (u j) := by
  classical
  change ((sign (prodCongrRight u) : ℤ) : MvPolynomial (Fin n) ℝ)*
    (∏ j : Fin n,(MvPolynomial.X j : MvPolynomial (Fin n) ℝ)^(if u j false then 1 else 0 : ℕ))=_
  simp only [sign_prodCongrRight,Units.coe_prod,Int.cast_prod]
  rw [← Finset.prod_mul_distrib] <;> rfl

/-- Exact sum over *all* actual saturated Vandermonde permutations,
with signs. This is a polynomial identity, not just a support count. -/
theorem saturatedVandermonde_sum (n : ℕ) :
    (∑ π : PairPreserving n,saturatedMonomial π)=(∏ j : Fin n, ((1 : MvPolynomial (Fin n) ℝ)-(MvPolynomial.X j : MvPolynomial (Fin n) ℝ))) := by
  classical
  rw [← (pairPermEquiv n).sum_comp]
  simp only [saturatedMonomial_product]
  rw [← Fintype.prod_sum (fun j u => pairTerm j u)]
  exact Finset.prod_congr rfl (fun j _ => pairTerm_sum j)

/-- Dehomogenization of the actual Vandermonde permutation monomial:
all 2n particle variables, each actual exponent 2j+b, late-pair
variables set to one. -/
noncomputable def dehomVandermondeTerm {n : ℕ} (π : PairPreserving n) :
    MvPolynomial (Fin n) ℝ :=
  ((sign π.val : ℤ) : MvPolynomial (Fin n) ℝ)*
    ∏ i : Fin n × Bool,
      (if i.2 then 1 else (MvPolynomial.X i.1 : MvPolynomial (Fin n) ℝ))^
        (2*(π.val i).1.val+(if (π.val i).2 then 1 else 0))

theorem dehomVandermonde_factor {n : ℕ} (π : PairPreserving n) :
    dehomVandermondeTerm π =
      (∏ j : Fin n,(MvPolynomial.X j : MvPolynomial (Fin n) ℝ)^(2*j.val))*saturatedMonomial π := by
  classical
  unfold dehomVandermondeTerm saturatedMonomial
  rw [Fintype.prod_prod_type]
  have he : (∏ j : Fin n, ∏ b : Bool, (if b then 1 else (MvPolynomial.X j : MvPolynomial (Fin n) ℝ))^(2*(π.val (j,b)).1.val+(if (π.val (j,b)).2 then 1 else 0))) =
      ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ)^(2*j.val)*(MvPolynomial.X j : MvPolynomial (Fin n) ℝ)^(if (π.val (j,false)).2 then 1 else 0 : ℕ) := by
    apply Finset.prod_congr rfl
    intro j _
    simp only [Fintype.prod_bool]
    simp [π.prop,pow_add] <;> ring
  rw [he,Finset.prod_mul_distrib]
  ring

/-- Every independent Vandermonde copy contributes the same exact
saturated polynomial. Summing all q actual pair-preserving
permutations per copy raises each local pair factor to q. -/
theorem saturatedVandermonde_copies (n q : ℕ) :
    (∑ f : Fin q → PairPreserving n,∏ i,saturatedMonomial (f i)) =
      ∏ j : Fin n,(1-(MvPolynomial.X j : MvPolynomial (Fin n) ℝ))^q := by
  classical
  rw [← Fintype.prod_sum (fun _i : Fin q => fun π : PairPreserving n => saturatedMonomial π)]
  simp only [saturatedVandermonde_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← Finset.prod_pow]

end FQHEResearch.JainVandermondePairSum
