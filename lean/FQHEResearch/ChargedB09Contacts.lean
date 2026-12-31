import FQHEResearch.ChargedB09States
import FQHEResearch.ChargedB09Touches
import FQHEResearch.ChargedB09Dot

/-! The same double-promotion combination passes every retained
contact at spin zero. -/

namespace FQHEResearch.ChargedB09
open States Touches

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def Passes {K : Type*} [CommRing K] (f : Probe → List Term) (x : ℕ → K) :=
  ∀ t ∈ contacts, pairing (liftRows x) (f t) = 0

theorem double_passes {K : Type*} [CommRing K] : Passes double (ket K d) := by
  intro t ht
  rw [← dot_eq]
  suffices dot (double t) d = 0 by rw [this, Int.cast_zero]
  simp only [contacts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [read0]; decide +kernel
  · rw [read1]; decide +kernel
  · rw [read2]; decide +kernel
  · rw [read3]; decide +kernel
  · rw [read4]; decide +kernel
  · rw [read5]; decide +kernel
  · rw [read6]; decide +kernel
  · rw [read7]; decide +kernel

theorem ordinary_passes {K : Type*} [CommRing K] (x : ℕ → K) : Passes ordinary x := by
  intro t ht
  suffices ordinary t = [] by rw [this]; rfl
  simp only [contacts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem single_passes {K : Type*} [CommRing K] (x : ℕ → K) : Passes (single 2) x := by
  intro t ht
  suffices single 2 t = [] by rw [this]; rfl
  simp only [contacts,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end FQHEResearch.ChargedB09
