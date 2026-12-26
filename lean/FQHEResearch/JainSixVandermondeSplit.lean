import FQHEResearch.JainSixCanonicalFrame

open Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient

abbrev Block (n : ℕ) (b : Bool) := {i : Part n // sixCols i=b}

theorem exponent_six_iff {n : ℕ} (c : Part n) :
    exponentLabel c<6 ↔ c.1.val<3 := by
  rcases c with ⟨i,b⟩
  cases b
  · change 2*i.val+0<6 ↔ i.val<3
    omega
  · change 2*i.val+1<6 ↔ i.val<3
    omega

/-- Saturated actual Vandermonde permutation preserves the
six-internal/external partition in both directions, not the
stronger pair-preserving assumption used for all-even probes. -/
theorem prefix_preserves_six {n : ℕ} (hn : 3≤n) (π : Equiv.Perm (Part n))
    (hπ : exponentPrefixSet hn π=Finset.range 6) :
    ∀ i,sixCols (π i)=sixCols i := by
  intro i
  have hiff : (π i).1.val<3 ↔ i.1.val<3 := by
    constructor
    · intro hi
      have hm : exponentLabel (π i)∈exponentPrefixSet hn π := by
        rw [hπ]
        exact Finset.mem_range.mpr ((exponent_six_iff (π i)).2 hi)
      unfold exponentPrefixSet at hm
      obtain ⟨c,_,hc⟩ := Finset.mem_map.mp hm
      have he : prefixEmbed hn c=i :=
        π.injective (exponentLabel_injective n hc)
      have hv := congrArg (fun z : Part n=>z.1.val) he
      change c.1.val=i.1.val at hv
      have hj := c.1.isLt
      omega
    · intro hi
      let c : Fin 3×Bool := (⟨i.1.val,hi⟩,i.2)
      have he : prefixEmbed hn c=i := by apply Prod.ext <;> rfl
      have hm : exponentLabel (π i)∈exponentPrefixSet hn π := by
        unfold exponentPrefixSet
        apply Finset.mem_map.mpr
        refine ⟨c,Finset.mem_univ _,?_⟩
        change exponentLabel (π (prefixEmbed hn c))=exponentLabel (π i)
        rw [he]
      rw [hπ] at hm
      exact (exponent_six_iff (π i)).1 (Finset.mem_range.mp hm)
  unfold sixCols
  simp [hiff]

/-- Explicit internal/external disjoint-union encoding of actual
particle labels. It works also for empty external block at n=3. -/
def partition (n : ℕ) : Part n ≃ Block n true ⊕ Block n false where
  toFun i := if h : sixCols i=true then Sum.inl ⟨i,h⟩
    else Sum.inr ⟨i,by cases hi:sixCols i <;> simp_all⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i := by
    by_cases h : sixCols i=true <;> simp [h]
  right_inv := by
    rintro (i|i)
    · simp [i.prop]
    · simp [i.prop]

/-- Genuine restriction of a partition-preserving permutation to
one block, including its inverse (no hypothetical bijection). -/
def restrictBlock {n : ℕ} (π : Equiv.Perm (Part n))
    (hp : ∀ i,sixCols (π i)=sixCols i) (b : Bool) : Equiv.Perm (Block n b) where
  toFun i := ⟨π i.val,(hp i.val).trans i.prop⟩
  invFun i := ⟨π.symm i.val,by
    have h := hp (π.symm i.val)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans i.prop⟩
  left_inv i := Subtype.ext (π.symm_apply_apply i.val)
  right_inv i := Subtype.ext (π.apply_symm_apply i.val)

/-- Exact signed block decomposition of the actual permutation
under the fixed six/external frame. -/
theorem partition_perm {n : ℕ} (π : Equiv.Perm (Part n))
    (hp : ∀ i,sixCols (π i)=sixCols i) :
    π=(partition n).trans
      ((Equiv.sumCongr (restrictBlock π hp true) (restrictBlock π hp false)).trans
        (partition n).symm) := by
  apply Equiv.ext
  intro i
  cases h : sixCols i <;> simp [partition,restrictBlock,h,hp]

theorem partition_sign {n : ℕ} (π : Equiv.Perm (Part n))
    (hp : ∀ i,sixCols (π i)=sixCols i) :
    sign π=sign (restrictBlock π hp true)*sign (restrictBlock π hp false) := by
  calc
    sign π = sign ((partition n).trans ((Equiv.sumCongr (restrictBlock π hp true) (restrictBlock π hp false)).trans (partition n).symm)) :=
      congrArg sign (partition_perm π hp)
    _ = _ := by
      rw [← Equiv.trans_assoc]
      change sign ((((partition n).symm).symm.trans (Equiv.sumCongr (restrictBlock π hp true) (restrictBlock π hp false))).trans (partition n).symm) = _
      rw [sign_symm_trans_trans,sign_sumCongr]

/-- Every native Vandermonde copy at six-degree saturation has
exact sign splitting into internal and external permutations. -/
theorem six_family_sign {n q : ℕ} (hn : 3≤n)
    (π : Fin q→Equiv.Perm (Part n))
    (hπ : ∀ f,exponentPrefixSet hn (π f)=Finset.range 6) :
    vandermondeSign π =
      (∏ f,((sign (restrictBlock (π f) (prefix_preserves_six hn (π f) (hπ f)) true):ℤ):ℝ))*
      (∏ f,((sign (restrictBlock (π f) (prefix_preserves_six hn (π f) (hπ f)) false):ℤ):ℝ)) := by
  unfold vandermondeSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro f _
  rw [partition_sign (π f) (prefix_preserves_six hn (π f) (hπ f))]
  simp

end FQHEResearch.JainSixVandermondeSplit
