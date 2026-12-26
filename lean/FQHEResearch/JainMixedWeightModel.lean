import Mathlib.Data.Fintype.Pi
import FQHEResearch.JainElectronicEndpointContraction
import FQHEResearch.JainWordUpdateTransport

open scoped BigOperators
namespace FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicEndpointContraction
open FQHEResearch.JainElectronicSequentialSweep
open FQHEResearch.JainWordUpdateTransport

noncomputable def weightedSum {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (W : I → A → ℝ) (H : (I → A) → ℝ) : ℝ :=
  ∑ a,(∏ i,W i (a i))*H a

/-- Finite full chain sum is exactly linear in a single local
weight function even when H couples adjacent variables. -/
theorem weightedSum_update {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (W : I → A → ℝ) (H : (I → A) → ℝ) (i : I) (c : ℝ) (R : A → ℝ) :
    weightedSum (Function.update W i (fun a => W i a+c*R a)) H =
      weightedSum W H+c*weightedSum (Function.update W i R) H := by
  classical
  have hp (a : I → A) :
      (∏ j,Function.update W i (fun b => W i b+c*R b) j (a j)) =
        (∏ j,W j (a j))+c*(∏ j,Function.update W i R j (a j)) := by
    let T := ∏ j∈Finset.univ.erase i,W j (a j)
    have hbase : (∏ j,W j (a j))=W i (a i)*T := by
      exact (Finset.mul_prod_erase Finset.univ (fun j => W j (a j)) (Finset.mem_univ i)).symm
    have hu (G : A → ℝ) :
        (∏ j,Function.update W i G j (a j))=G (a i)*T := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      unfold T
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hu,hu,hbase]
    ring
  unfold weightedSum
  simp only [hp,add_mul,mul_assoc]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]

/-- Fixed physical endpoints are inactive and always use native
S-type endpoint weight. Interior bits use actual mixed offset
correction (q-1)-offset relative to native q. -/
noncomputable def mixedWeight {n : ℕ} (q : ℕ) (active : Fin n → Bool)
    (offset : Fin n → ℕ) (s : Fin n → Bool) (i : Fin n) (a : LocalChoice q) : ℝ :=
  if active i then
    signedLocalWeight q (s i) a+
      (if s i then (((q-1 : ℕ) : ℝ)-(offset i : ℝ))*signedLocalWeight q false a else 0)
  else signedLocalWeight q true a

def validWord {n : ℕ} (active s : Fin n → Bool) : Prop :=
  ∀ i,active i=false → s i=false

theorem validWord_update {n : ℕ} (active s : Fin n → Bool) (i : Fin n)
    (h : validWord active s) : validWord active (Function.update s i false) := by
  intro j hj
  by_cases he : j=i
  · subst j; simp
  · simpa [Function.update_of_ne he] using h j hj

noncomputable def mixedModel {n : ℕ} (q : ℕ) (active : Fin n → Bool)
    (H : (Fin n → LocalChoice q) → ℝ)
    (offset : Fin n → ℕ) (s : Fin n → Bool) : ℝ :=
  weightedSum (mixedWeight q active offset s) H

/-- The target finite chain model obeys EXACTLY the same update
as the actual global multivariate mixed coefficient. This is the
last algebraic transport step, for arbitrary H (actual chain). -/
theorem mixedModel_update {n : ℕ} (q : ℕ) (active : Fin n → Bool)
    (H : (Fin n → LocalChoice q) → ℝ)
    (offset : Fin n → ℕ) (s : Fin n → Bool) (i : Fin n) (p : ℕ)
    (hs : validWord active s) :
    mixedModel q active H (Function.update offset i p) s=
      mixedModel q active H offset s+
        if s i then ((offset i : ℝ)-(p : ℝ))*
          mixedModel q active H offset (Function.update s i false) else 0 := by
  classical
  cases hsi : s i
  · have he : mixedWeight q active (Function.update offset i p) s=mixedWeight q active offset s := by
      funext j a
      by_cases hji : j=i
      · subst j
        simp [mixedWeight,hsi]
      · simp [mixedWeight,Function.update_of_ne hji]
    unfold mixedModel
    rw [he]
    simp [hsi]
  · have hai : active i=true := by
      cases h : active i
      · have hh := hs i h
        rw [hsi] at hh
        contradiction
      · rfl
    let W := mixedWeight q active offset s
    let R := signedLocalWeight q false
    have he : mixedWeight q active (Function.update offset i p) s=
        Function.update W i (fun a => W i a+((offset i : ℝ)-(p : ℝ))*R a) := by
      funext j a
      by_cases hji : j=i
      · subst j
        simp [mixedWeight,hsi,hai,W,R] <;> ring
      · simp [mixedWeight,W,Function.update_of_ne hji]
    have hr : mixedWeight q active offset (Function.update s i false)=Function.update W i R := by
      funext j a
      by_cases hji : j=i
      · subst j
        simp [mixedWeight,hai,W,R]
      · simp [mixedWeight,W,Function.update_of_ne hji]
    unfold mixedModel
    rw [he,weightedSum_update,hr]
    simp [hsi,W]

end FQHEResearch.JainMixedWeightModel
