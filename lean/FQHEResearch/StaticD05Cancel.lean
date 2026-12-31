import FQHEResearch.JainA02Eq14Factors
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Associated

/-! Cancellation along a thickened line. The retraction is substitution
on the reduced line. Products of transverse factors may have repetitions. -/

namespace FQHEResearch.StaticD05
open JainPrimePowersProduct
noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R] {A B u : R}

def Cancels (A B : R) : Prop := ∀ x, B ∣ A*x → B ∣ x

theorem cancels_prod {I : Type*} (s t : Finset I) (f : I → R) (r : ℕ)
    (hp : ∀ i ∈ t, Prime (f i)) (hn : ∀ i ∈ t, ∀ j ∈ s, ¬f i ∣ f j) :
    Cancels (∏ j ∈ s, f j ^ r) (∏ i ∈ t, f i ^ r) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Cancels]
  | @insert i t hi ih =>
    have h := hp i (Finset.mem_insert_self _ _)
    have hnot : ¬ f i ∣ ∏ j ∈ s, f j ^ r := by
      intro hd
      obtain ⟨j,hj,he⟩ := (h.dvd_finset_prod_iff _).mp hd
      exact prime_not_dvd_power _ _ _ h (hn i (Finset.mem_insert_self _ _) j hj) he
    rw [Finset.prod_insert hi]
    intro x hx
    obtain ⟨y,rfl⟩ := prime_power_cancel _ _ _ r h hnot ((dvd_mul_right _ _).trans hx)
    rw [mul_left_comm] at hx
    exact mul_dvd_mul (dvd_refl _) (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (fun j hj => hn j (Finset.mem_insert_of_mem hj)) y
      ((mul_dvd_mul_iff_left (pow_ne_zero r h.ne_zero)).mp hx))

/-- If B divides A x modulo u^r, cancel A without ever inverting a
polynomial. This works also at the common vertex of the planes. -/
theorem cancel_thick (φ : R →+* R) (hφ : ∀ x, φ (φ x) = φ x)
    (hker : ∀ x, φ x = 0 ↔ u ∣ x) (hu : Prime u) (hB : ¬u ∣ B)
    (hc : Cancels (φ A) (φ B)) (r : ℕ) (x y : R) (h : u^r ∣ A*x - B*y) :
    ∃ z, u^r ∣ x - B*z := by
  induction r generalizing x y with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    have he := (hker _).mpr ((dvd_pow_self _ (Nat.succ_ne_zero r)).trans h)
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at he
    obtain ⟨z,hz⟩ := hc _ ⟨φ y,he⟩
    obtain ⟨t,ht⟩ := (hker (x-B*z)).mp (by
      rw [map_sub,map_mul,sub_eq_zero]
      simpa only [map_mul,hφ] using congrArg φ hz)
    have hv : u ∣ B*(y-A*z) := by
      have hd := dvd_sub (dvd_mul_of_dvd_right (show u ∣ x-B*z from ⟨t,ht⟩) A)
        ((dvd_pow_self _ (Nat.succ_ne_zero r)).trans h)
      convert hd using 1; ring
    obtain ⟨w,hw⟩ := (hu.dvd_or_dvd hv).resolve_left hB
    have ht' : u^r ∣ A*t-B*w := by
      apply (mul_dvd_mul_iff_left hu.ne_zero).mp
      rw [← pow_succ',show u*(A*t-B*w) = A*x-B*y by linear_combination -A*ht + B*hw]
      exact h
    obtain ⟨v,hv'⟩ := ih t w ht'
    exact ⟨z+u*v,by
      rw [pow_succ',show x-B*(z+u*v) = u*(t-B*v) by linear_combination ht]
      exact mul_dvd_mul (dvd_refl _) hv'⟩

end
end FQHEResearch.StaticD05
