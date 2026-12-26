import FQHEResearch.JainA02RestrictionOrbit
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Pi

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02MaximalPairs

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Pair assignment into a fixed finite label type; empty
target fibers allowed, every nonempty fiber has one or two
particles. This represents every actual disjoint pairing. -/
def pairFiber (ρ : I→I) (a : I) : Finset I := Finset.univ.filter (fun i=>ρ i=a)
def pairSize (ρ : I→I) (a : I) : ℕ := (pairFiber ρ a).card
def validPairing (ρ : I→I) : Prop := ∀ a,pairSize ρ a≤2
def pairCount (ρ : I→I) : ℕ :=
  (Finset.univ.filter (fun a=>pairSize ρ a=2)).card
def singleCount (ρ : I→I) : ℕ :=
  (Finset.univ.filter (fun a=>pairSize ρ a=1)).card

theorem valid_identity : validPairing (id : I→I) := by
  intro a
  have he : pairFiber id a={a} := by ext i; simp [pairFiber]
  simp [pairSize,he]

/-- Actual maximum paired restriction, exists because identity
restriction is nonzero, and finitely many assignment maps.
No postulate of maximal k or zero upon merging. -/
theorem maximal_pairing_exists (P : MvPolynomial I ℂ) (hP : P≠0) :
    ∃ ρ : I→I,validPairing ρ ∧ MvPolynomial.rename ρ P≠0 ∧
      ∀ τ,validPairing τ→MvPolynomial.rename τ P≠0→pairCount τ≤pairCount ρ := by
  classical
  let T := (Finset.univ : Finset (I→I)).filter (fun ρ=>validPairing ρ∧MvPolynomial.rename ρ P≠0)
  have hT : T.Nonempty := ⟨id,by simp [T,valid_identity,MvPolynomial.rename_id,hP]⟩
  obtain ⟨ρ,hρ,hmax⟩ := Finset.exists_max_image T pairCount hT
  have h := (Finset.mem_filter.mp hρ).2
  exact ⟨ρ,h.1,h.2,fun τ hτ hn=>hmax τ (by simp [T,hτ,hn])⟩

/-- Merge exactly two target singleton labels. -/
def mergeLabels (a b : I) : I→I := fun i=>if i=b then a else i

theorem merge_fiber_a (ρ : I→I) (a b : I) (hne : a≠b) :
    pairFiber (mergeLabels a b ∘ ρ) a=pairFiber ρ a∪pairFiber ρ b := by
  classical
  ext i
  by_cases h : ρ i=b <;> simp [pairFiber,mergeLabels,Function.comp_apply,h]

theorem merge_fiber_b (ρ : I→I) (a b : I) (hne : a≠b) :
    pairFiber (mergeLabels a b ∘ ρ) b=∅ := by
  classical
  ext i
  by_cases h : ρ i=b <;> simp [pairFiber,mergeLabels,Function.comp_apply,h,hne]

theorem merge_fiber_other (ρ : I→I) (a b c : I) (ha : c≠a) (hb : c≠b) :
    pairFiber (mergeLabels a b ∘ ρ) c=pairFiber ρ c := by
  classical
  ext i
  by_cases h : ρ i=b <;> simp [pairFiber,mergeLabels,Function.comp_apply,h,ha,Ne.symm ha,hb,Ne.symm hb]

theorem pairFibers_disjoint (ρ : I→I) (a b : I) (hne : a≠b) :
    Disjoint (pairFiber ρ a) (pairFiber ρ b) := by
  classical
  rw [Finset.disjoint_left]
  intro i ha hb
  exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

theorem merge_size_a (ρ : I→I) (a b : I) (hne : a≠b) :
    pairSize (mergeLabels a b ∘ ρ) a=pairSize ρ a+pairSize ρ b := by
  unfold pairSize
  rw [merge_fiber_a ρ a b hne,Finset.card_union_of_disjoint (pairFibers_disjoint ρ a b hne)]

theorem merge_size_b (ρ : I→I) (a b : I) (hne : a≠b) :
    pairSize (mergeLabels a b ∘ ρ) b=0 := by simp [pairSize,merge_fiber_b ρ a b hne]

theorem merge_pair_count (ρ : I→I) (a b : I) (hne : a≠b)
    (ha : pairSize ρ a=1) (hb : pairSize ρ b=1) :
    pairCount (mergeLabels a b ∘ ρ)=pairCount ρ+1 := by
  classical
  have he : Finset.univ.filter (fun c=>pairSize (mergeLabels a b ∘ ρ) c=2)=
      insert a (Finset.univ.filter (fun c=>pairSize ρ c=2)) := by
    ext c
    by_cases hca:c=a
    · subst c
      simp [merge_size_a ρ a b hne,ha,hb]
    · by_cases hcb:c=b
      · subst c
        simp [merge_size_b ρ a b hne,hb,hne,Ne.symm hne]
      · have h := merge_fiber_other ρ a b c hca hcb
        simp [pairSize,h,hca]
  unfold pairCount
  rw [he,Finset.card_insert_of_not_mem]
  simp [ha]

theorem merge_valid (ρ : I→I) (hρ : validPairing ρ) (a b : I) (hne : a≠b)
    (ha : pairSize ρ a=1) (hb : pairSize ρ b=1) :
    validPairing (mergeLabels a b ∘ ρ) := by
  intro i
  by_cases hi:i=a
  · subst i
    rw [merge_size_a ρ a b hne,ha,hb]
  · by_cases hj:i=b
    · subst i
      rw [merge_size_b ρ a b hne]
      omega
    · have he := merge_fiber_other ρ a b i hi hj
      simpa [pairSize,he] using hρ i

/-- The actual maximal first pairing restriction necessarily
vanishes upon coinciding any two leftover singleton variables.
This is the source of Δ(z)^2 in Eq14. -/
theorem maximal_singletons_zero (P : MvPolynomial I ℂ) (ρ : I→I) (hρ : validPairing ρ)
    (hmax : ∀ τ,validPairing τ→MvPolynomial.rename τ P≠0→pairCount τ≤pairCount ρ)
    (a b : I) (hne : a≠b) (ha : pairSize ρ a=1) (hb : pairSize ρ b=1) :
    MvPolynomial.rename (mergeLabels a b) (MvPolynomial.rename ρ P)=0 := by
  rw [MvPolynomial.rename_rename]
  by_contra h
  have he := hmax _ (merge_valid ρ hρ a b hne ha hb) h
  rw [merge_pair_count ρ a b hne ha hb] at he
  omega

/-- Pair and singleton counts exhaust actual particles:
2k+2h=N, including unused labels. -/
theorem pairing_count_total (ρ : I→I) (hρ : validPairing ρ) :
    2*pairCount ρ+singleCount ρ=Fintype.card I := by
  classical
  have hs : ∑ a,pairSize ρ a=Fintype.card I := by
    unfold pairSize pairFiber
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have he (i : I) : (∑ a : I,if ρ i=a then 1 else 0)=1 := by
      rw [Finset.sum_eq_single (ρ i)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · exact fun h=>False.elim (h (Finset.mem_univ _))
    simp_rw [he]
    simp
  rw [← hs]
  unfold pairCount singleCount
  simp only [Finset.card_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have h := hρ a
  interval_cases h' : pairSize ρ a <;> simp [h']

end FQHEResearch.JainA02MaximalPairs
