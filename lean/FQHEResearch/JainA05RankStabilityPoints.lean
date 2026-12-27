import FQHEResearch.ChargedB02DistinctCenterNonzero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Paper I, §12. A finite set of admissible probe centres suffices.
The excluded coincidences and zero coordinates are removed algebraically. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability

variable {k : ℕ}

/-- Allowed centres for the planar probe. -/
def Regular (w : Fin k → ℂ) : Prop :=
  (∑ i, w i) = 0 ∧ Function.Injective w ∧ ∀ i, w i ≠ 0

def TranslationInvariant (f : MvPolynomial (Fin k) ℂ) : Prop :=
  ∀ (z : Fin k → ℂ) (t : ℂ), eval (fun i => z i - t) f = eval z f

private noncomputable def excluded (k : ℕ) : MvPolynomial (Fin k) ℂ :=
  chargedVandermonde * ∏ i, (C (k : ℂ) * X i - ∑ j, X j)

private theorem excluded_ne_zero (hk : 2 ≤ k) : excluded k ≠ 0 := by
  letI : NoZeroDivisors (MvPolynomial (Fin k) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ k
  refine mul_ne_zero (chargedB02Delta_nonzero k) (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _ hi
  have he := congrArg (eval (fun j => if j = i then (1 : ℂ) else 0)) hi
  have hk' : (k : ℂ) ≠ 1 := by exact_mod_cast (show k ≠ 1 by omega)
  apply sub_ne_zero.mpr hk'
  simpa using he

/-- A translation-invariant polynomial vanishing on all admissible
centres vanishes identically, including on the excluded hyperplanes. -/
theorem eq_zero_of_regular (hk : 2 ≤ k) {f : MvPolynomial (Fin k) ℂ}
    (ht : TranslationInvariant f) (h : ∀ w, Regular w → eval w f = 0) :
    f = 0 := by
  letI : NoZeroDivisors (MvPolynomial (Fin k) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ k
  suffices he : excluded k * f = 0 from (mul_eq_zero.mp he).resolve_left (excluded_ne_zero hk)
  apply chargedMv_eval_zero
  intro z
  rw [map_mul]
  by_cases hz : eval z (excluded k) = 0
  · rw [hz, zero_mul]
  rw [excluded, map_mul, map_prod] at hz
  have hinj := (chargedB02Delta_eval_ne_zero_iff z).mp (left_ne_zero_of_mul hz)
  have hnon := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz)
  let t : ℂ := (∑ i, z i) / (k : ℂ)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkt : (k : ℂ)*t = ∑ i, z i := mul_div_cancel₀ _ hk'
  have hw : Regular (fun i => z i - t) := by
    refine ⟨?_, fun i j he => hinj (sub_left_inj.mp he), ?_⟩
    · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin, hkt, sub_self]
    · intro i hi
      have hi' : z i = t := sub_eq_zero.mp hi
      apply hnon i (Finset.mem_univ _)
      simp only [map_sub, map_sum, map_mul, eval_C, eval_X, hi', hkt, sub_self]
  rw [← ht z t, h _ hw, mul_zero]

section Finite

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- Minimize the dimension of the common kernel over finite subsets.
Adding any single remaining functional cannot decrease it further. -/
theorem finite_separation {W : Type*} (L : W → E →ₗ[ℂ] ℂ)
    (h : ∀ x, (∀ w, L w x = 0) → x = 0) :
    ∃ s : Finset W, ∀ x, (∀ w ∈ s, L w x = 0) → x = 0 := by
  classical
  let K (s : Finset W) := ⨅ w ∈ s, LinearMap.ker (L w)
  have mem (s : Finset W) (x : E) : x ∈ K s ↔ ∀ w ∈ s, L w x = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  have hex : ∃ d : ℕ, ∃ s, Module.finrank ℂ (K s) = d := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  refine ⟨s, fun x hx => h x fun w => ?_⟩
  have hle : K (insert w s) ≤ K s := by
    intro y hy
    exact (mem s y).mpr fun v hv => (mem _ y).mp hy v (Finset.mem_insert_of_mem hv)
  have heq : K (insert w s) = K s := by
    by_contra hne
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
    rw [hs] at hlt
    exact Nat.find_min hex hlt ⟨_, rfl⟩
  have hx' : x ∈ K (insert w s) := heq.symm ▸ (mem s x).mpr hx
  exact (mem _ x).mp hx' w (Finset.mem_insert_self w s)

theorem finite_regular_tests (hk : 2 ≤ k) (P : E →ₗ[ℂ] MvPolynomial (Fin k) ℂ)
    (hP : Function.Injective P) (ht : ∀ x, TranslationInvariant (P x)) :
    ∃ s : Finset {w : Fin k → ℂ // Regular w},
      ∀ x, (∀ w ∈ s, eval w.val (P x) = 0) → x = 0 := by
  let L (w : {w : Fin k → ℂ // Regular w}) :=
    (MvPolynomial.aeval w.val : MvPolynomial (Fin k) ℂ →ₐ[ℂ] ℂ).toLinearMap.comp P
  apply finite_separation L
  intro x hx
  apply hP
  rw [map_zero]
  exact eq_zero_of_regular hk (ht x) fun w hw => hx ⟨w, hw⟩

end Finite

/-- One finite set of centres separates every output column of every
channel. W indexes the allowed inputs and V the full highest-weight
output space, even when the latter is larger. -/
theorem finite_channel_tests {M : Type*} [Fintype M] {V : M → Type*} [∀ m, Fintype (V m)]
    (hk : 2 ≤ k) (P : ∀ m, (V m → ℂ) →ₗ[ℂ] MvPolynomial (Fin k) ℂ)
    (hP : ∀ m, Function.Injective (P m)) (ht : ∀ m x, TranslationInvariant (P m x)) :
    ∃ s : Finset {w : Fin k → ℂ // Regular w}, ∀ (W : M → Type*)
      (A : ∀ m, Matrix (V m) (W m) ℂ),
      (∀ m b, ∀ w ∈ s, eval w.val (P m ((A m).col b)) = 0) → ∀ m, A m = 0 := by
  classical
  choose s hs using fun m => finite_regular_tests hk (P m) (hP m) (ht m)
  refine ⟨Finset.univ.biUnion s, fun W A ha m => ?_⟩
  ext i b
  have he := hs m ((A m).col b) (fun w hw =>
    ha m b w (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, hw⟩))
  exact congrFun he i

end FQHEResearch.JainA05RankStability
