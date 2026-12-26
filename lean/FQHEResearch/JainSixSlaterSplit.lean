import FQHEResearch.JainSixLeadingRows
import FQHEResearch.JainSlaterGroups

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixLeadingRows
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterGroups

abbrev Part (n : ℕ) := Fin n×Bool

def sixCols {n : ℕ} (c : Part n) : Bool := decide (c.1.val < 3)
def sixRows {n : ℕ} (S : Finset ℕ) (r : Part n) : Bool := decide (sortedRowIndex r∈S)

def S0 : Finset ℕ := Finset.range 6
def S1 : Finset ℕ := insert 6 (Finset.range 5)

theorem S0_card : S0.card=6 := by simp [S0]
theorem S1_card : S1.card=6 := by simp [S1]
theorem S0_ne_S1 : S0≠S1 := by
  intro h
  have h0 : 5∈S0 := by simp [S0]
  rw [h] at h0
  simp [S1] at h0

/-- The actual Slater prefix set obtained from a permutation
contains precisely the assigned rows of its first six columns. -/
theorem rowPrefix_mem_iff {n : ℕ} (hn : 3≤n) (σ : Equiv.Perm (Part n))
    (i : Part n) :
    sortedRowIndex (σ i)∈rowPrefixSet hn σ ↔ i.1.val < 3 := by
  classical
  unfold rowPrefixSet
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c,_,hc⟩
    have he : prefixEmbed hn c=i :=
      σ.injective (sortedRowIndex_injective n hc)
    have hv := congrArg (fun z : Part n=>z.1.val) he
    change c.1.val=i.1.val at hv
    exact hv ▸ c.1.isLt
  · intro hi
    let c : Fin 3×Bool := (⟨i.1.val,hi⟩,i.2)
    refine ⟨c,Finset.mem_univ _,?_⟩
    have he : prefixEmbed hn c=i := by
      apply Prod.ext
      · apply Fin.ext
        rfl
      · rfl
    change sortedRowIndex (σ (prefixEmbed hn c))=sortedRowIndex (σ i)
    rw [he]

/-- Exactly the intended two row sets, not an assumed two-row
boundary ansatz. This follows from actual six-particle saturation. -/
theorem actual_six_row_cases {n q : ℕ} (hq : 1≤q) (hn : 3≤n)
    (π : Fin q→Equiv.Perm (Part n)) (σ : Equiv.Perm (Part n))
    (m : Part n→ℕ) (hm : ∀ c,shiftedOutput π σ c=m c)
    (hdeg : (∑ c : Fin 3×Bool,m (prefixEmbed hn c))=15*q+9) :
    rowPrefixSet hn σ=S0 ∨ rowPrefixSet hn σ=S1 := by
  classical
  obtain ⟨_,h5,hcard,hboundary⟩ := six_actual_saturation hq hn π σ m hm hdeg
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
  have ham : a∈rowPrefixSet hn σ\Finset.range 5 := by rw [ha]; simp
  have hA := hboundary a ham
  have he : rowPrefixSet hn σ=insert a (Finset.range 5) := by
    ext i
    constructor
    · intro hi
      by_cases hlt : i<5
      · exact Finset.mem_insert_of_mem (Finset.mem_range.mpr hlt)
      · have hm' : i∈rowPrefixSet hn σ\Finset.range 5 :=
          Finset.mem_sdiff.mpr ⟨hi,fun h=>hlt (Finset.mem_range.mp h)⟩
        rw [ha,Finset.mem_singleton] at hm'
        exact Finset.mem_insert.mpr (Or.inl hm')
    · intro hi
      rcases Finset.mem_insert.mp hi with h|h
      · subst i
        exact (Finset.mem_sdiff.mp ham).1
      · exact h5 i (Finset.mem_range.mp h)
  rcases hA with rfl|rfl
  · left
    rw [he]
    ext i
    simp [S0]
    omega
  · right
    exact he

/-- For any row set of cardinal six, matching the row/column
internal/external flags is equivalent to exactly that actual
Slater prefix set. The size excludes spurious unavailable rows. -/
theorem six_alignment_iff {n : ℕ} (hn : 3≤n) (σ : Equiv.Perm (Part n))
    (S : Finset ℕ) (hcard : S.card=6) :
    (∀ c,sixRows S (σ c)=sixCols c) ↔ rowPrefixSet hn σ=S := by
  classical
  constructor
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      unfold rowPrefixSet at ha
      obtain ⟨c,_,hc⟩ := Finset.mem_map.mp ha
      have he := h (prefixEmbed hn c)
      have hi : (prefixEmbed hn c).1.val<3 := c.1.isLt
      unfold sixRows sixCols at he
      have hmem : sortedRowIndex (σ (prefixEmbed hn c))∈S := by simpa [hi] using he
      change sortedRowIndex (σ (prefixEmbed hn c))=a at hc
      rwa [hc] at hmem
    · rw [hcard,rowPrefixSet_card]
  · intro h c
    rw [← h]
    unfold sixRows sixCols
    simp [rowPrefix_mem_iff hn σ c]

/-- Actual restricted row-product for a fixed Slater permutation:
exactly the selected six-row assignment survives. -/
theorem six_restricted_product {n : ℕ} (hn : 3≤n) (A : Matrix (Part n) (Part n) ℝ)
    (σ : Equiv.Perm (Part n)) (S : Finset ℕ) (hcard : S.card=6) :
    (∏ i,restrictedSlater A (sixRows S) sixCols (σ i) i)=
      if rowPrefixSet hn σ=S then ∏ i,A (σ i) i else 0 := by
  classical
  by_cases hs : rowPrefixSet hn σ=S
  · rw [if_pos hs]
    have hm := (six_alignment_iff hn σ S hcard).2 hs
    apply Finset.prod_congr rfl
    intro i _
    simp [restrictedSlater,hm i]
  · rw [if_neg hs]
    have hnot : ¬ ∀ i,sixRows S (σ i)=sixCols i :=
      fun h=>hs ((six_alignment_iff hn σ S hcard).1 h)
    obtain ⟨i,hi⟩ := not_forall.mp hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [restrictedSlater,hi])

/-- Literal actual output-restricted Slater determinant splits
as the sum of exactly its two six-row blocks at the lowest
degree. Every permutation and its sign are kept. -/
theorem actual_six_determinant_split {n q : ℕ} (hq : 1≤q) (hn : 3≤n)
    (M : ℝ) (π : Fin q→Equiv.Perm (Part n)) (m : Part n→ℕ)
    (hdeg : (∑ c : Fin 3×Bool,m (prefixEmbed hn c))=15*q+9) :
    let A := outputRestrictedMatrix M π m
    A.det=(restrictedSlater A (sixRows S0) sixCols).det+
      (restrictedSlater A (sixRows S1) sixCols).det := by
  classical
  dsimp only
  rw [Matrix.det_apply,Matrix.det_apply,Matrix.det_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [six_restricted_product hn _ σ S0 S0_card,
    six_restricted_product hn _ σ S1 S1_card]
  by_cases hm : ∀ c,shiftedOutput π σ c=m c
  · rcases actual_six_row_cases hq hn π σ m hm hdeg with hs|hs
    · simp [hs,S0_ne_S1]
    · simp [hs,Ne.symm S0_ne_S1]
  · obtain ⟨i,hi⟩ := not_forall.mp hm
    have hz : (∏ j,outputRestrictedMatrix M π m (σ j) j)=0 := by
      have hi' : inputExponent π i+(FQHEResearch.JainSlaterFrame.rowLabel (σ i)).val ≠ m i := by simpa [shiftedOutput] using hi
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [outputRestrictedMatrix,hi']
    simp [hz]

/-- Each of the two restricted actual Slater determinants is the
signed product of its internal-six and external principal blocks.
The aligning frame may be chosen from any contributing permutation;
no physical upper-bound hypothesis occurs. -/
theorem actual_six_block_factor {n : ℕ} (A : Matrix (Part n) (Part n) ℝ)
    (S : Finset ℕ) (base : Equiv.Perm (Part n))
    (halign : ∀ i,sixCols (base i)=sixRows S i) :
    ((sign base : ℤ):ℝ)*(restrictedSlater A (sixRows S) sixCols).det=
      (displacementFiber ((restrictedSlater A (sixRows S) sixCols).submatrix id base) (sixRows S) false).det*
      (displacementFiber ((restrictedSlater A (sixRows S) sixCols).submatrix id base) (sixRows S) true).det := by
  rw [alignedSlater_product A (sixRows S) sixCols base halign,Fintype.prod_bool]
  ring

end FQHEResearch.JainSixSlaterSplit
