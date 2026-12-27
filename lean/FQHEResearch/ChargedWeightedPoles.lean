import FQHEResearch.ChargedCenters
import Mathlib.Algebra.Polynomial.BigOperators

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPoleNumerator (S : Finset ℂ) (weights : ℂ→ℝ) : ℂ[X] :=
  ∑ w ∈ S, (C (weights w : ℂ)*chargedCenterProduct (S.erase w))

theorem chargedPoleNumerator_eval (S : Finset ℂ) (weights : ℂ→ℝ)
    (w : ℂ) (hw : w∈S) :
    (chargedPoleNumerator S weights).eval w =
      (weights w : ℂ)*(chargedCenterProduct (S.erase w)).eval w := by
  classical
  simp only [chargedPoleNumerator,eval_finset_sum,eval_mul,eval_C]
  rw [Finset.sum_eq_single w]
  · intro z hz hne
    have hmem : w∈S.erase z := Finset.mem_erase.mpr ⟨Ne.symm hne,hw⟩
    rw [chargedCenterProduct_eval_eq_zero _ _ hmem,mul_zero]
  · exact fun h=>False.elim (h hw)

theorem chargedPoleNumerator_ne_zero_at_center (S : Finset ℂ) (weights : ℂ→ℝ)
    (w : ℂ) (hw : w∈S) (hp : 0<weights w) :
    (chargedPoleNumerator S weights).eval w≠0 := by
  classical
  rw [chargedPoleNumerator_eval S weights w hw]
  apply mul_ne_zero
  · exact_mod_cast hp.ne'
  · rw [chargedCenterProduct_eval]
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hz).1)

theorem chargedPoleNumerator_shift_existing (S : Finset ℂ) (weights : ℂ→ℝ)
    (w : ℂ) (hw : w∈S) (δ : ℝ) :
    chargedPoleNumerator S (fun z=>weights z+if z=w then δ else 0) =
      chargedPoleNumerator S weights+C (δ:ℂ)*chargedCenterProduct (S.erase w) := by
  classical
  simp only [chargedPoleNumerator, Complex.ofReal_add, C_add, add_mul,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single w]
  · simp
  · intro z hz hne
    simp [hne]
  · exact fun h=>False.elim (h hw)

theorem chargedPoleNumerator_shift_fresh (S : Finset ℂ) (weights : ℂ→ℝ)
    (w : ℂ) (hw : w∉S) (δ : ℝ) :
    chargedPoleNumerator (insert w S) (fun z=>if z=w then δ else weights z) =
      (X-C w)*chargedPoleNumerator S weights+C (δ:ℂ)*chargedCenterProduct S := by
  classical
  rw [chargedPoleNumerator,Finset.sum_insert hw]
  have he : (insert w S).erase w=S := Finset.erase_insert hw
  simp only [if_pos rfl,he]
  rw [add_comm,chargedPoleNumerator,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hne : z≠w := fun e=>hw (e ▸ hz)
  have hs : (insert w S).erase z=insert w (S.erase z) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hn, hwx|hm⟩
      · exact Or.inl hwx
      · exact Or.inr ⟨hn,hm⟩
    · rintro (hwx|⟨hn,hm⟩)
      · refine ⟨?_,Or.inl hwx⟩
        intro h
        exact hne (h.symm.trans hwx)
      · exact ⟨hn,Or.inr hm⟩
  have hw' : w∉S.erase z := fun h=>hw (Finset.mem_erase.mp h).2
  rw [if_neg hne,hs,chargedCenterProduct_insert _ _ hw']
  ring

theorem chargedPoleWeights_shift_existing (S : Finset ℂ) (weights : ℂ→ℝ)
    (w : ℂ) (δ : ℝ) (hweights : ∀ z∈S,0<weights z) (hδ : 0≤δ) :
    ∀ z∈S,0<weights z+(if z=w then δ else 0) := by
  intro z hz
  split
  · exact add_pos_of_pos_of_nonneg (hweights z hz) hδ
  · simpa using hweights z hz

theorem chargedPoleWeights_shift_fresh (S : Finset ℂ) (weights : ℂ→ℝ)
    (w : ℂ) (δ : ℝ) (hweights : ∀ z∈S,0<weights z) (hδ : 0<δ) :
    ∀ z∈insert w S,0<(if z=w then δ else weights z) := by
  classical
  intro z hz
  by_cases h : z=w
  · simp [h,hδ]
  · exact (if_neg h).symm ▸ hweights z ((Finset.mem_insert.mp hz).resolve_left h)

end FQHEResearch
