import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import FQHEResearch.JainOrderedParticle
import FQHEResearch.JainCrossLeading
import FQHEResearch.JainMixedPairOffsets

open scoped BigOperators
namespace FQHEResearch.JainVandermondeFactorization
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainCrossVandermonde
open FQHEResearch.JainCrossLeading
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainMixedPairOffsets
open FQHEResearch.JainPairPowerRemultiply

abbrev FullEdge (n : ℕ) :=
  {e : (Fin n × Bool) × (Fin n × Bool) // exponentLabel e.1<exponentLabel e.2}

noncomputable def fullEdgeFactor {n : ℕ} (e : FullEdge n) : MvPolynomial (Fin n × Bool) ℝ :=
  MvPolynomial.X e.val.2-MvPolynomial.X e.val.1

/-- Partition all ordered particle differences into genuine
cross-pair edges and the n within-pair edges, bijectively. -/
def fullEdgeSplit (n : ℕ) : (CrossEdge n ⊕ Fin n) ≃ FullEdge n where
  toFun x := match x with
    | Sum.inl e => ⟨e.val,by
        rcases h : e.val with ⟨⟨i,b⟩,⟨j,c⟩⟩
        have he := e.prop
        rw [h] at he
        change i.val<j.val at he
        change exponentLabel (i,b)<exponentLabel (j,c)
        cases b <;> cases c <;> simp [exponentLabel] <;> omega⟩
    | Sum.inr i => ⟨((i,false),(i,true)),by
        change 2*i.val+0<2*i.val+1
        omega⟩
  invFun e :=
    if h : e.val.1.1<e.val.2.1 then Sum.inl ⟨e.val,h⟩ else Sum.inr e.val.1.1
  left_inv x := by
    cases x with
    | inl e =>
      simp [e.prop]
    | inr i =>
      simp
  right_inv e := by
    by_cases h : e.val.1.1<e.val.2.1
    · simp [h]
    · rcases hE : e.val with ⟨⟨i,b⟩,⟨j,c⟩⟩
      have he := e.prop
      rw [hE] at he h
      change ¬ i.val<j.val at h
      have hij : i=j := by
        apply Fin.ext
        cases b <;> cases c <;> simp [exponentLabel] at he <;> omega
      subst j
      have hb : b=false := by cases b <;> cases c <;> simp [exponentLabel] at he ⊢ <;> omega
      have hc : c=true := by cases b <;> cases c <;> simp [exponentLabel] at he ⊢ <;> omega
      subst b
      subst c
      apply Subtype.ext
      simp [hE]

/-- Ordered index edges, using actual exponent label bijection. -/
def orderedEdgeEquiv (n : ℕ) : (Σ j : Fin (2*n), Fin j.val) ≃ FullEdge n where
  toFun e := ⟨(particleAt (Fin.castLE (Nat.le_of_lt e.1.isLt) e.2),particleAt e.1),by
    have hi := e.2.isLt
    have h1 := congrArg Fin.val (particleIndex_at (Fin.castLE (Nat.le_of_lt e.1.isLt) e.2))
    have h2 := congrArg Fin.val (particleIndex_at e.1)
    change exponentLabel (particleAt (Fin.castLE (Nat.le_of_lt e.1.isLt) e.2))=e.2.val at h1
    change exponentLabel (particleAt e.1)=e.1.val at h2
    rw [h1,h2]
    exact hi⟩
  invFun e := ⟨particleIndex e.val.2,⟨(particleIndex e.val.1).val,e.prop⟩⟩
  left_inv e := by
    rcases e with ⟨j,i⟩
    have h := particleIndex_at j
    refine Sigma.ext h ?_
    have hs := congrArg (fun z : Fin (2*n)=>z.val) h
    apply (Fin.heq_ext_iff hs).2
    exact congrArg (fun z : Fin (2*n)=>z.val) (particleIndex_at (Fin.castLE (Nat.le_of_lt j.isLt) i))
  right_inv e := by
    apply Subtype.ext
    apply Prod.ext
    · change particleAt (particleIndex e.val.1)=e.val.1
      exact particleAt_index _
    · exact particleAt_index _

/-- Actual ordered Δ is exactly the cross factors times within
pair factors, with the sign convention z_later-z_earlier. -/
theorem orderedVandermonde_factor (n : ℕ) :
    orderedVandermonde n=crossVandermonde n 1*wordPairProduct (fun _ : Fin n => 1) := by
  classical
  have hfull : orderedVandermonde n=∏ e : FullEdge n,fullEdgeFactor e := by
    rw [← (orderedEdgeEquiv n).prod_comp,Fintype.prod_sigma]
    rfl
  rw [hfull,← (fullEdgeSplit n).prod_comp,Fintype.prod_sum_type]
  unfold crossVandermonde wordPairProduct
  rw [Fintype.prod_prod_type]
  simp [fullEdgeSplit,fullEdgeFactor,earlier,later,pairDifference]

/-- Actual powers split into independently powered cross and pair
differences, preserving all signs. -/
theorem orderedVandermonde_power_factor (n k : ℕ) :
    orderedVandermonde n^k=crossVandermonde n k*wordPairProduct (fun _ : Fin n => k) := by
  rw [orderedVandermonde_factor,mul_pow]
  unfold wordPairProduct
  simp only [pow_one,Finset.prod_pow]
  unfold crossVandermonde
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp [earlier,later,Finset.prod_const]

end FQHEResearch.JainVandermondeFactorization
