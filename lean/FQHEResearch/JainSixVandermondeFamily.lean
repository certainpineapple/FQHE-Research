import FQHEResearch.JainSixVandermondeSplit

open Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixVandermondeFamily
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixVandermondeSplit

abbrev Preserving (n : ℕ) :=
  {π : Equiv.Perm (Part n) // ∀ i,sixCols (π i)=sixCols i}

def assemble {n : ℕ} (a : Equiv.Perm (Block n true))
    (b : Equiv.Perm (Block n false)) : Equiv.Perm (Part n) :=
  (partition n).trans ((Equiv.sumCongr a b).trans (partition n).symm)

theorem assemble_preserves {n : ℕ} (a : Equiv.Perm (Block n true))
    (b : Equiv.Perm (Block n false)) :
    ∀ i,sixCols (assemble a b i)=sixCols i := by
  intro i
  cases h : sixCols i with
  | false =>
    simp [assemble,FQHEResearch.JainSixVandermondeSplit.partition,h]
    exact (b ⟨i,h⟩).prop
  | true =>
    simp [assemble,FQHEResearch.JainSixVandermondeSplit.partition,h]
    exact (a ⟨i,h⟩).prop

/-- Exact equivalence, not just an injection, between every
partition-preserving permutation and independent internal/external
permutations. No pair-preserving restriction inside either block. -/
def blockPermEquiv (n : ℕ) :
    Preserving n ≃ (Equiv.Perm (Block n true) × Equiv.Perm (Block n false)) where
  toFun p := (restrictBlock p.val p.prop true,restrictBlock p.val p.prop false)
  invFun a := ⟨assemble a.1 a.2,assemble_preserves a.1 a.2⟩
  left_inv p := by
    apply Subtype.ext
    exact (partition_perm p.val p.prop).symm
  right_inv a := by
    apply Prod.ext
    · apply Equiv.ext
      intro i
      apply Subtype.ext
      simp [assemble,FQHEResearch.JainSixVandermondeSplit.partition,restrictBlock,i.prop]
    · apply Equiv.ext
      intro i
      apply Subtype.ext
      simp [assemble,FQHEResearch.JainSixVandermondeSplit.partition,restrictBlock,i.prop]

/-- Every Vandermonde copy can be selected independently on
each block; equivalence covers the entire q-copy finite sum. -/
def familyBlockEquiv (n q : ℕ) :
    (Fin q→Preserving n) ≃
      (Fin q→Equiv.Perm (Block n true)) × (Fin q→Equiv.Perm (Block n false)) where
  toFun p := (fun f=>(blockPermEquiv n (p f)).1,
    fun f=>(blockPermEquiv n (p f)).2)
  invFun a f := (blockPermEquiv n).symm (a.1 f,a.2 f)
  left_inv p := by
    funext f
    exact (blockPermEquiv n).symm_apply_apply (p f)
  right_inv a := by
    apply Prod.ext <;> funext f
    · exact congrArg Prod.fst ((blockPermEquiv n).apply_symm_apply (a.1 f,a.2 f))
    · exact congrArg Prod.snd ((blockPermEquiv n).apply_symm_apply (a.1 f,a.2 f))

/-- The exact finite-sum algebra: once an actual term is proved
to be a product of its internal/external factors, summing ALL
q-copy assignments is the product of both independent sums. -/
theorem independent_family_sum (n q : ℕ)
    (F : (Fin q→Equiv.Perm (Block n true))→ℝ)
    (G : (Fin q→Equiv.Perm (Block n false))→ℝ) :
    (∑ p : Fin q→Preserving n,
      F (fun f=>(blockPermEquiv n (p f)).1)*G (fun f=>(blockPermEquiv n (p f)).2))=
      (∑ a,F a)*(∑ b,G b) := by
  classical
  rw [← (familyBlockEquiv n q).symm.sum_comp]
  change (∑ z : (Fin q→Equiv.Perm (Block n true))×(Fin q→Equiv.Perm (Block n false)),
    F ((familyBlockEquiv n q) ((familyBlockEquiv n q).symm z)).1*
      G ((familyBlockEquiv n q) ((familyBlockEquiv n q).symm z)).2)=_
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]

end FQHEResearch.JainSixVandermondeFamily
