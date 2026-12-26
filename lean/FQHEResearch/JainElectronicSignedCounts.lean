import FQHEResearch.JainElectronicLocalChoices
import FQHEResearch.JainPairPrefix

open scoped BigOperators
namespace FQHEResearch.JainElectronicSignedCounts
open FQHEResearch.JainPairPrefix

def trueSet {q : ℕ} (f : Fin q → Bool) : Finset (Fin q) :=
  Finset.univ.filter (fun i => f i=true)

def count {q : ℕ} (f : Fin q → Bool) : ℕ := (trueSet f).card

def singleTrue {q : ℕ} (i : Fin q) : Fin q → Bool := fun j => decide (j=i)

noncomputable def boolSign {q : ℕ} (f : Fin q → Bool) : ℝ :=
  ∏ i,if f i then (-1 : ℝ) else 1

theorem trueSet_single {q : ℕ} (i : Fin q) : trueSet (singleTrue i)={i} := by
  ext j
  simp [trueSet,singleTrue]

theorem count_eq_zero_iff {q : ℕ} (f : Fin q → Bool) :
    count f=0 ↔ f=(fun _ => false) := by
  constructor
  · intro h
    have he : trueSet f=∅ := Finset.card_eq_zero.mp h
    funext i
    cases hi : f i
    · rfl
    · have hm : i∈trueSet f := by simp [trueSet,hi]
      rw [he] at hm
      exact (Finset.not_mem_empty _ hm).elim
  · rintro rfl
    simp [count,trueSet]

theorem count_eq_one_iff {q : ℕ} (f : Fin q → Bool) :
    count f=1 ↔ ∃ i : Fin q,f=singleTrue i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    refine ⟨i,?_⟩
    funext j
    by_cases hj : j=i
    · subst j
      have hm : i∈trueSet f := by simp [hi]
      simpa [trueSet,singleTrue] using hm
    · cases hf : f j
      · simp [singleTrue,hj]
      · have hm : j∈trueSet f := by simp [trueSet,hf]
        rw [hi] at hm
        exact (hj (Finset.mem_singleton.mp hm)).elim
  · rintro ⟨i,rfl⟩
    simp [count,trueSet_single]

theorem singleTrue_injective (q : ℕ) : Function.Injective (singleTrue (q:=q)) := by
  intro i j h
  have he := congrArg trueSet h
  simpa only [trueSet_single,Finset.singleton_inj] using he

theorem boolSign_zero {q : ℕ} : boolSign (q:=q) (fun _ => false)=1 := by
  simp [boolSign]

theorem boolSign_single {q : ℕ} (i : Fin q) : boolSign (singleTrue i)=(-1 : ℝ) := by
  unfold boolSign
  rw [Finset.prod_eq_single i]
  · simp [singleTrue]
  · intro j _ hj
    simp [singleTrue,hj]
  · simp

/-- Signed count of the all-unswapped q-copy assignment. -/
theorem signedCount_zero (q : ℕ) :
    (∑ f : Fin q → Bool,if count f=0 then boolSign f else 0)=1 := by
  classical
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [count_eq_zero_iff,boolSign_zero]
  · intro f _ hf
    exact if_neg (fun h => hf ((count_eq_zero_iff f).mp h))
  · simp

/-- Signed count of all single-swapped q-copy assignments, exactly
-q and not a combinatorial multiplicity introduced by hand. -/
theorem signedCount_one (q : ℕ) :
    (∑ f : Fin q → Bool,if count f=1 then boolSign f else 0)=-(q : ℝ) := by
  classical
  have h (f : Fin q → Bool) :
      (if count f=1 then boolSign f else 0)=
      ∑ i : Fin q,if f=singleTrue i then boolSign f else 0 := by
    by_cases hf : count f=1
    · obtain ⟨i,hi⟩ := (count_eq_one_iff f).mp hf
      rw [if_pos hf,Finset.sum_eq_single i]
      · rw [if_pos hi]
      · intro j _ hj
        exact if_neg (fun he => hj (singleTrue_injective q (he.symm.trans hi)))
      · simp
    · rw [if_neg hf]
      symm
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun he => hf ((count_eq_one_iff f).mpr ⟨i,he⟩))
  simp_rw [h]
  rw [Finset.sum_comm]
  have he (i : Fin q) :
      (∑ f : Fin q → Bool,if f=singleTrue i then boolSign f else 0)=(-1 : ℝ) := by
    rw [Finset.sum_eq_single (singleTrue i)]
    · simp [boolSign_single]
    · intro f _ hf
      exact if_neg hf
    · simp
  simp_rw [he]
  simp

end FQHEResearch.JainElectronicSignedCounts
