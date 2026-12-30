import FQHEResearch.ChargedB03Levels

/-! The span with a prescribed number of lower-level electrons.
The orbital order and the choice of one-electron bases are free. -/

namespace FQHEResearch.SingleHole
open Exciton JainA05LocalRows JainA02RelativeIdeal JainA02PhysicalHilbert
open JainA09Invariant
open SingleQP hiding Row

variable {q m p l u : ℕ}

def occupation (t : Fin (q+1) → Bool) : ℕ :=
  ∑ i, if t i then 1 else 0

def levelTag (d : Fin (q+1) ≃ Fin l ⊕ Fin u) (i : Fin (q+1)) := (d i).isLeft

theorem tag_count (d : Fin (q+1) ≃ Fin l ⊕ Fin u) : occupation (levelTag d) = l := by
  rw [occupation,← d.symm.sum_comp,Fintype.sum_sum_type]
  simp [levelTag]

def Filled (p m l : ℕ) (R : Fin (q+1) → Row) : Prop :=
  (∀ i, R i ∈ Shell p m q) ∧
    ∃ t, occupation t = l ∧ ∀ i, InLevel (slope (p*q) m) (t i) (R i)

noncomputable def filled (q p m l : ℕ) : Submodule ℂ (P q) :=
  Submodule.span ℂ {f | ∃ R : Fin (q+1) → Row, Filled p m l R ∧ localDet p R = f}

noncomputable def occupationSpace (q p m l : ℕ) : Submodule ℂ (H q (p*q+m)) :=
  (filled q p m l).comap (polynomial q (p*q+m))

theorem block_filled (p : ℕ) (d : Fin (q+1) ≃ Fin l ⊕ Fin u)
    (hl : l ≤ m+1) (hu : u ≤ m+3) :
    localDet p (block d (slope (p*q) m)) ∈ filled q p m l := by
  apply Submodule.subset_span
  refine ⟨_,⟨block_low d (p*q) hl hu,levelTag d,tag_count d,?_⟩,rfl⟩
  intro i
  unfold levelTag block
  cases d i <;> rfl

theorem occupation_le (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    occupationSpace q p m l ≤ sector p m q := by
  have h : filled q p m l ≤ ordinary p m q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨R,hR,rfl⟩
    exact ordinary_mem hp hm R hR.1
  exact fun _ hx => h hx

theorem filled_generator (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (a : Axis)
    (R : Fin (q+1) → Row) (hR : Filled p m l R) :
    electron a (p*q+m) (localDet p R) ∈ filled q p m l := by
  obtain ⟨hR,t,ht,hr⟩ := hR
  rw [electron_det]
  unfold filled
  apply Submodule.sum_mem
  intro i _
  apply Submodule.subset_span
  refine ⟨Function.update R i (rotateLow a (p*q) m (R i)), ?_, rfl⟩
  change (∀ j, Function.update R i (rotateLow a (p*q) m (R i)) j ∈ Shell p m q) ∧ _
  have hpq : 0 < p*q := Nat.mul_pos hp (by omega)
  have hrot : rotateLow a (p*q) m (R i) ∈ Shell p m q :=
    rotateLow_shell a hpq _ (hR i)
  have hU : ∀ j, Function.update R i (rotateLow a (p*q) m (R i)) j ∈ Shell p m q := by
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using hrot
    · simpa only [Function.update_of_ne h] using hR j
  refine ⟨hU,t,ht,?_⟩
  intro j
  by_cases h : j = i
  · subst j; rw [Function.update_self]; exact (hr i).rotate a
  rw [Function.update_of_ne h]
  exact hr j

theorem filled_axis (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (a : Axis) :
    filled q p m l ≤ (filled q p m l).comap (electron a (p*q+m)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨R,hR,rfl⟩
  exact Submodule.mem_comap.mpr (filled_generator hp hm a R hR)

theorem occupation_invariant (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    Invariant Finset.univ (occupationSpace q p m l) := by
  have h := physical_stable _ (filled_axis (l:=l) hp hm)
  exact ⟨h.1,h.2.1,h.2.2⟩

end FQHEResearch.SingleHole
