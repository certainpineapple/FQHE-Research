import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace FQHEResearch.JainRowSaturation

/-- Any monotone sequence of nonnegative row weights has minimum
k-index weight on the first k indices. At equality, any replaced
or omitted index has exactly the cutoff weight. This permits the
duplicated displacements of the two-level Jain Slater determinant. -/
theorem cutoff_swap (w : ℕ → ℕ) (hw : Monotone w)
    (S : Finset ℕ) (k : ℕ) (hcard : S.card=k) :
    (∑ i ∈ Finset.range k,w i) ≤ (∑ i ∈ S,w i) ∧
    ((∑ i ∈ Finset.range k,w i) = (∑ i ∈ S,w i) →
      (∀ i ∈ S, k ≤ i → w i=w k) ∧
      (∀ i < k, i ∉ S → w i=w k)) := by
  classical
  let T := S∩Finset.range k
  let A := S\T
  let B := Finset.range k\T
  have hTS : T⊆S := Finset.inter_subset_left
  have hTR : T⊆Finset.range k := Finset.inter_subset_right
  have hcA : A.card+T.card=k :=
    (Finset.card_sdiff_add_card_eq_card hTS).trans hcard
  have hcB : B.card+T.card=k := by
    simpa [B] using Finset.card_sdiff_add_card_eq_card hTR
  have hc : A.card=B.card := by omega
  have hSA : (∑ i ∈ A,w i)+(∑ i ∈ T,w i)=(∑ i ∈ S,w i) :=
    Finset.sum_sdiff hTS (f := w)
  have hRB : (∑ i ∈ B,w i)+(∑ i ∈ T,w i)=(∑ i ∈ Finset.range k,w i) :=
    Finset.sum_sdiff hTR (f := w)
  have hA (i : ℕ) (hi : i∈A) : w k ≤ w i := by
    have hiS : i∈S := (Finset.mem_sdiff.mp hi).1
    have hiT : i∉T := (Finset.mem_sdiff.mp hi).2
    apply hw
    apply Nat.le_of_not_gt
    intro hlt
    exact hiT (Finset.mem_inter.mpr ⟨hiS,Finset.mem_range.mpr hlt⟩)
  have hB (i : ℕ) (hi : i∈B) : w i≤w k :=
    hw (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1).le
  have hsumA : (∑ _i ∈ A,w k) ≤ (∑ i ∈ A,w i) := Finset.sum_le_sum hA
  have hsumB : (∑ i ∈ B,w i) ≤ (∑ _i ∈ B,w k) := Finset.sum_le_sum hB
  have hconst : (∑ _i ∈ A,w k)=(∑ _i ∈ B,w k) := by simp [hc]
  constructor
  · omega
  · intro heq
    constructor
    · intro i hi hik
      have hiA : i∈A := by
        refine Finset.mem_sdiff.mpr ⟨hi,?_⟩
        intro ht
        exact (Nat.not_lt_of_ge hik) (Finset.mem_range.mp (Finset.mem_inter.mp ht).2)
      by_contra hn
      have hlt : w k<w i := lt_of_le_of_ne (hA i hiA) (Ne.symm hn)
      have hstrict : (∑ _i ∈ A,w k)<(∑ i ∈ A,w i) :=
        Finset.sum_lt_sum hA ⟨i,hiA,hlt⟩
      omega
    · intro i hik hin
      have hiB : i∈B := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hik,?_⟩
        intro ht
        exact hin (Finset.mem_inter.mp ht).1
      by_contra hn
      have hlt : w i<w k := lt_of_le_of_ne (hB i hiB) hn
      have hstrict : (∑ i ∈ B,w i)<(∑ _i ∈ B,w k) :=
        Finset.sum_lt_sum hB ⟨i,hiB,hlt⟩
      omega

/-- Shifted displacement row degree for -1,0,0,1,1,...:
the physical displacement is shiftedRow i - 1, in ℤ. -/
def shiftedRow (i : ℕ) : ℕ := (i+1)/2

theorem shiftedRow_monotone : Monotone shiftedRow := by
  intro i j hij
  unfold shiftedRow
  omega

/-- The row-weight part of an even saturated prefix includes all rows
strictly below the duplicated boundary and none above it. -/
theorem even_prefix_rows (j : ℕ) (hj : 0<j) (S : Finset ℕ)
    (hcard : S.card=2*j)
    (hsum : (∑ i ∈ Finset.range (2*j),shiftedRow i) =
      ∑ i ∈ S,shiftedRow i) :
    (∀ i < 2*j-1, i∈S) ∧ (∀ i ∈ S, i≤2*j) := by
  have hcut := (cutoff_swap shiftedRow shiftedRow_monotone S (2*j) hcard).2 hsum
  constructor
  · intro i hi
    by_contra hn
    have he := hcut.2 i (by omega) hn
    unfold shiftedRow at he
    omega
  · intro i hi
    by_contra hn
    have he := hcut.1 i hi (by omega)
    unfold shiftedRow at he
    omega

theorem even_prefix_boundary (j : ℕ) (hj : 0<j) (S : Finset ℕ)
    (hcard : S.card=2*j)
    (hsum : (∑ i ∈ Finset.range (2*j),shiftedRow i) =
      ∑ i ∈ S,shiftedRow i) :
    (S\Finset.range (2*j-1)).card=1 ∧
      ∀ i ∈ S\Finset.range (2*j-1), i=2*j-1∨i=2*j := by
  have h := even_prefix_rows j hj S hcard hsum
  have hsub : Finset.range (2*j-1)⊆S :=
    fun i hi => h.1 i (Finset.mem_range.mp hi)
  constructor
  · rw [Finset.card_sdiff hsub,hcard,Finset.card_range]
    omega
  · intro i hi
    have hp := Finset.mem_sdiff.mp hi
    have hu := h.2 i hp.1
    have hl : 2*j-1 ≤ i := Nat.le_of_not_gt (fun hlt =>
      hp.2 (Finset.mem_range.mpr hlt))
    omega

/-- Actual row labels of an internal pair between two nested
saturated even prefixes: one has physical shift j-1, the other j.
The two choices in a duplicated row level remain free, as required
for the physical 2x2 determinants in line 141. -/
theorem saturated_internal_pair (j : ℕ) (hj : 0<j) (S U : Finset ℕ)
    (hcardS : S.card=2*j) (hcardU : U.card=2*(j+1))
    (hsumS : (∑ i ∈ Finset.range (2*j),shiftedRow i) =
      ∑ i ∈ S,shiftedRow i)
    (hsumU : (∑ i ∈ Finset.range (2*(j+1)),shiftedRow i) =
      ∑ i ∈ U,shiftedRow i) :
    ∃ a b : ℕ, a∈U\S ∧ b∈U\S ∧ a≠b ∧
      shiftedRow a=j ∧ shiftedRow b=j+1 ∧ U\S={a,b} := by
  classical
  let L := Finset.range (2*j+1)
  have hS := even_prefix_rows j hj S hcardS hsumS
  have hU := even_prefix_rows (j+1) (by omega) U hcardU hsumU
  have hSL : S⊆L := by
    intro i hi
    apply Finset.mem_range.mpr
    have h := hS.2 i hi
    omega
  have hLU : L⊆U := by
    intro i hi
    apply hU.1
    have h := Finset.mem_range.mp hi
    omega
  have hca : (L\S).card=1 := by
    rw [Finset.card_sdiff hSL,hcardS]
    simp [L] <;> omega
  have hcb : (U\L).card=1 := by
    rw [Finset.card_sdiff hLU,hcardU]
    simp [L] <;> omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(L\S).card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(U\L).card by omega)
  have haL := (Finset.mem_sdiff.mp ha).1
  have haNS := (Finset.mem_sdiff.mp ha).2
  have hbU := (Finset.mem_sdiff.mp hb).1
  have hbNL := (Finset.mem_sdiff.mp hb).2
  have haT : a∈U\S := Finset.mem_sdiff.mpr ⟨hLU haL,haNS⟩
  have hbT : b∈U\S := Finset.mem_sdiff.mpr ⟨hbU,fun x => hbNL (hSL x)⟩
  have hab : a≠b := by
    intro h
    exact hbNL (h ▸ haL)
  have haLo : 2*j-1≤a := by
    apply Nat.le_of_not_gt
    intro h
    exact haNS (hS.1 a h)
  have haHi : a<2*j+1 := Finset.mem_range.mp haL
  have hbLo : 2*j+1≤b := by
    apply Nat.le_of_not_gt
    intro h
    exact hbNL (Finset.mem_range.mpr h)
  have hbHi := hU.2 b hbU
  have hra : shiftedRow a=j := by unfold shiftedRow; omega
  have hrb : shiftedRow b=j+1 := by unfold shiftedRow; omega
  have hSU : S⊆U := hSL.trans hLU
  have hct : (U\S).card=2 := by rw [Finset.card_sdiff hSU,hcardU,hcardS]; omega
  have hsub : ({a,b} : Finset ℕ)⊆U\S := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact haT
    · exact hbT
  have he := Finset.eq_of_subset_of_card_le hsub (by simp [hct,hab])
  exact ⟨a,b,haT,hbT,hab,hra,hrb,he.symm⟩

end FQHEResearch.JainRowSaturation
