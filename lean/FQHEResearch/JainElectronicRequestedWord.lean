import FQHEResearch.JainElectronicExactGlobalCount
import FQHEResearch.JainElectronicLocalAggregation

open Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainElectronicExactGlobalCount
open FQHEResearch.JainElectronicLocalAggregation
open FQHEResearch.JainElectronicLocalChoices
open FQHEResearch.JainElectronicBooleanFrame
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainSaturatedDegree
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainElectronicSignedCounts
open FQHEResearch.JainElectronicCountRegroup

/-- Actual shifted output exponent vector of Eq7. Both physical
endpoint pairs are S-type here; R/S choices inside arbitrary. -/
def requestedExponent {n : ℕ} (q : ℕ) (s : Fin n → Bool) (c : Fin n × Bool) : ℕ :=
  q*(2*c.1.val)+c.1.val+
    if c.2 then q+(if s c.1 then 0 else 1) else if s c.1 then 1 else 0

theorem requested_pair_degree {n : ℕ} (q : ℕ) (hq : 1≤q)
    (s : Fin n → Bool) (i : Fin n) :
    requestedExponent q s (i,false)+requestedExponent q s (i,true)=rootPairAdjusted q i.val := by
  rw [rootPairAdjusted_formula q i.val hq]
  have he : q*(2*i.val)+i.val=(2*q+1)*i.val := by ring
  cases h : s i <;> simp [requestedExponent,h] <;> ring

/-- Every Eq7 word, including fixed endpoints, satisfies exactly
the even-prefix root-degree hypothesis of the global enumeration. -/
theorem requested_prefix_degree {n : ℕ} (q : ℕ) (hq : 1≤q)
    (s : Fin n → Bool) (j : ℕ) (hj : j≤n) :
    (∑ c : Fin j × Bool,requestedExponent q s (prefixEmbed hj c))=rootAdjusted q j := by
  rw [Fintype.sum_prod_type]
  have he (i : Fin j) :
      (∑ b : Bool,requestedExponent q s (prefixEmbed hj (i,b)))=rootPairAdjusted q i.val := by
    rw [Fintype.sum_bool,add_comm]
    exact requested_pair_degree q hq s (Fin.castLE hj i)
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range]
  rfl

theorem bitPerm_true (b : Bool) : bitPerm b true=(!b) := by
  cases b <;> simp [bitPerm,Equiv.swap_apply_right]

/-- Match the global determinant's actual column labels to the
explicit allowed local supports from Eq7, with no assumption of
the desired matching in either direction. -/
theorem countMatches_requested {n q : ℕ} (k : Fin n → Fin (q+1))
    (s b : Fin n → Bool) :
    countMatches k (requestedExponent q s) (fun i => bitPerm (b i)) ↔
      ∀ i,allowed q (s i) (k i) (b i) := by
  unfold countMatches
  have he (i : Fin n) :
      (requestedExponent q s (i,false)=countInput k (i,false)+
        (columnLabel (fun j => bitPerm (b j)) (i,false)).val ∧
       requestedExponent q s (i,true)=countInput k (i,true)+
        (columnLabel (fun j => bitPerm (b j)) (i,true)).val) ↔
      allowed q (s i) (k i) (b i) := by
    have hk : (k i).val≤q := Nat.le_of_lt_succ (k i).isLt
    have hz : (0 : Fin (q+1)).val=0 := rfl
    have hi := i.isLt
    cases hs : s i <;> cases hb : b i <;>
      simp [requestedExponent,countInput,columnLabel,rowLabel,allowed,hs,hb,
        bitPerm_false,bitPerm_true] <;> omega
  constructor
  · intro h i
    exact (he i).mp ⟨h (i,false),h (i,true)⟩
  · intro h c
    rcases c with ⟨i,d⟩
    cases d
    · exact ((he i).mpr (h i)).1
    · exact ((he i).mpr (h i)).2

/-- Every count vector genuinely comes from q Boolean choices in
each pair. This permits use of the actual physical input-coordinate
lemma even in the regrouped count sum. -/
def realizeCount {n q : ℕ} (k : Fin n → Fin (q+1)) : Fin n → Fin q → Bool :=
  fun i f => decide (f.val<(k i).val)

theorem realizeCount_exact {n q : ℕ} (k : Fin n → Fin (q+1)) :
    countVector (realizeCount k)=k := by
  classical
  funext i
  apply Fin.ext
  have hk : (k i).val≤q := Nat.le_of_lt_succ (k i).isLt
  let e : Fin (k i).val ↪ Fin q :=
    ⟨Fin.castLE hk,fun a b h => Fin.ext (congrArg (fun z : Fin q => z.val) h)⟩
  have he : trueSet (realizeCount k i)=Finset.univ.map e := by
    ext f
    simp only [trueSet,realizeCount,Finset.mem_filter,Finset.mem_univ,true_and,
      decide_eq_true_eq,Finset.mem_map]
    constructor
    · intro hf
      exact ⟨⟨f.val,hf⟩,rfl⟩
    · rintro ⟨a,ha⟩
      have hh := congrArg (fun z : Fin q => z.val) ha
      have hlt := a.isLt
      change a.val=f.val at hh
      omega
  change (trueSet (realizeCount k i)).card=(k i).val
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

end FQHEResearch.JainElectronicRequestedWord
