import FQHEResearch.StaticD01Orbitals
import FQHEResearch.ChargedTransformPermutation

namespace FQHEResearch.StaticD01
open MeasureTheory LinearMap
noncomputable section

/-- Product tests separate labelled coefficient tensors. -/
theorem tensor_independent {I Ω : Type*} [Fintype I] (f : Ω → I → ℂ)
    (hf : ∀ t : I → ℂ, (∀ x, ∑ i, t i * f x i = 0) → ∀ i, t i = 0)
    (n : ℕ) (T : (Fin n → I) → ℂ)
    (h : ∀ z : Fin n → Ω, ∑ r, T r * ∏ i, f (z i) (r i) = 0) : ∀ r, T r = 0 := by
  classical
  induction n with
  | zero =>
    intro r
    have hz := h Fin.elim0
    rw [Fintype.sum_unique] at hz
    simpa [Subsingleton.elim (default : Fin 0 → I) r] using hz
  | succ n ih =>
    have ht (z : Fin n → Ω) (a : I) :
        ∑ r : Fin n → I, T (Fin.cons a r) * ∏ i, f (z i) (r i) = 0 := by
      apply hf (fun b => ∑ r : Fin n → I, T (Fin.cons b r) * ∏ i, f (z i) (r i)) _ a
      intro s
      have hh := h (Fin.cons s z)
      rw [← (chargedConsEquiv I n).sum_comp, Fintype.sum_prod_type] at hh
      rw [← hh]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      simp only [chargedConsEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      ring
    intro r
    simpa only [Fin.cons_self_tail] using
      ih (fun t => T (Fin.cons (r 0) t)) (fun z => ht z (r 0)) (Fin.tail r)

variable {n M : ℕ}

theorem wave_apply (T : Table n M) (z : Sample n) :
    wave n M T z = ∑ r, T r * ∏ i, mode (z i) (r i) := by
  change (∑ r, T r • ∏ i, orbital (u i) (v i) (star (u i)) (star (v i)) (r i) :
    SphereField n) z = _
  rw [ContinuousMap.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.prod_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold mode orbital
  split_ifs <;> simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.star_apply] <;> rfl

theorem wave_injective (n M : ℕ) : Function.Injective (wave n M) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro T hT
  funext r
  refine tensor_independent mode mode_independent n T ?_ r
  intro z
  rw [← wave_apply, mem_ker.mp hT]
  rfl

def physicalMap (n M : ℕ) : Table n M →ₗ[ℂ] Lp ℂ 2 (sphere n) :=
  realization n ∘ₗ wave n M

theorem physicalMap_injective (n M : ℕ) : Function.Injective (physicalMap n M) :=
  (realization_injective n).comp (wave_injective n M)

end
end FQHEResearch.StaticD01
