import FQHEResearch.JainA05SingleLiftExact

/-! Polynomials realized on the one-pair chart by determinants.
Allowing every extra center power makes this image stable under
multiplication by the power sums of the three singletons. -/

open MvPolynomial
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02PhysicalDelta
open JainA02FiveShiftFactors (Eq14GroupedFactor)
open JainA05LocalRows JainA05FiveChart JainA05Closure

variable {p : ℕ}

noncomputable def image (p : ℕ) : Submodule ℂ Chart where
  carrier := {T | ∃ Q : P 4, Delta 4^(p-1)*Q ∈ U 4 p ∧
    rename single Q = Eq14GroupedFactor 1 3 * T}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro F G ⟨Q,hQ,eQ⟩ ⟨R,hR,eR⟩
    refine ⟨Q+R,?_,?_⟩
    · rw [mul_add]
      exact Submodule.add_mem _ hQ hR
    · rw [map_add,eQ,eR,mul_add]
  smul_mem' := by
    rintro a F ⟨Q,hQ,eQ⟩
    refine ⟨a • Q,?_,?_⟩
    · rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hQ
    · rw [map_smul,eQ,mul_smul_comm]

theorem center_power (hp : 1 ≤ p) (k : ℕ) : center^k ∈ image p := by
  obtain ⟨Q,hQ,he⟩ := exact_power hp k
  have h : scale p • center^k ∈ image p := by
    refine ⟨Q,?_,he⟩
    rw [← hQ]
    exact localDet_mem _ _
  have he' := (image p).smul_mem (scale p)⁻¹ h
  rwa [inv_smul_smul₀ (scale_ne hp)] at he'

noncomputable def y (i : Fin 3) : Chart := X (.inr i)
noncomputable def powerSum (k : ℕ) : Chart := ∑ i, y i^k

theorem total_mul (hp : 1 ≤ p) (k : ℕ) {T : Chart} (h : T ∈ image p) :
    (2*center^k+powerSum k)*T ∈ image p := by
  obtain ⟨Q,hQ,eQ⟩ := h
  let g : P 4 := ∑ i, X i^k
  have hg (σ : Equiv.Perm (Fin 5)) : rename σ g = g := by
    unfold g
    simp only [map_sum,map_pow,rename_X]
    exact Equiv.sum_comp σ (fun i => X i^k)
  have he : rename single g = 2*center^k+powerSum k := by
    simp only [g,powerSum,map_add,map_sum,map_pow,rename_X,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change center^k+(center^k+(y 0^k+(y 1^k+y 2^k))) = 2*center^k+(y 0^k+(y 1^k+y 2^k))
    ring
  refine ⟨g*Q,?_,?_⟩
  · rw [mul_left_comm]
    exact U_symmetric_mul hp hQ g hg
  · rw [map_mul,he,eQ,mul_left_comm]

noncomputable def shifted (p : ℕ) : Submodule ℂ Chart where
  carrier := {T | ∀ k : ℕ, center^k * T ∈ image p}
  zero_mem' := fun _ => by simp
  add_mem' := by
    intro F G hF hG k
    rw [mul_add]
    exact (image p).add_mem (hF k) (hG k)
  smul_mem' := by
    intro a F hF k
    rw [mul_smul_comm]
    exact (image p).smul_mem _ (hF k)

theorem shifted_center (hp : 1 ≤ p) (k : ℕ) : center^k ∈ shifted p := by
  intro j
  rw [← pow_add]
  exact center_power hp _

theorem shifted_power (hp : 1 ≤ p) (k : ℕ) {T : Chart} (h : T ∈ shifted p) :
    powerSum k * T ∈ shifted p := by
  intro j
  have he := (image p).sub_mem (total_mul hp k (h j)) ((image p).add_mem (h (j+k)) (h (j+k)))
  convert he using 1
  rw [pow_add]
  ring

end FQHEResearch.JainA05SingleLift