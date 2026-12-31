import FQHEResearch.PairedH03Grading

/-! Homogeneous coordinates without a choice of generators for the subspace. -/
noncomputable section
namespace FQHEResearch.PairedH03
open Finset MvPolynomial

variable {I J : Type} [Fintype I] [DecidableEq I] {w : I → ℕ} {g : I → Poly J}

def assemble (w : I → ℕ) (n : ℕ) : (↥(weights w n) → ℂ) →ₗ[ℂ] Poly I where
  toFun x := ∑ d : ↥(weights w n), monomial d.val (x d)
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by
    intro a x
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact sum_congr rfl fun i _ => map_smul (monomial i.val) a (x i)

theorem assemble_injective (w : I → ℕ) (n : ℕ) : Function.Injective (assemble w n) := by
  have he (x : ↥(weights w n) → ℂ) (d : ↥(weights w n)) :
      coeff d.val (assemble w n x) = x d := by
    change coeff d.val (∑ e : ↥(weights w n), monomial e.val (x e)) = _
    rw [coeff_sum, sum_eq_single d]
    · simp
    · intro e _ h
      simp [coeff_monomial, Subtype.val_injective.ne h, Subtype.val_injective.ne h.symm]
    · simp
  intro x y h
  funext d
  rw [← he x d, h, he]

theorem assemble_apply (w : I → ℕ) (n : ℕ) (x : ↥(weights w n) → ℂ) :
    assemble w n x = ∑ d : ↥(weights w n), monomial d.val (x d) := rfl

theorem assemble_pick (w : I → ℕ) (n : ℕ) (f : Poly I) :
    assemble w n (fun e => coeff e.val f) = pick w n f := by
  rw [assemble_apply,pick]
  exact sum_attach (weights w n) (fun d => monomial d (coeff d f))

set_option maxHeartbeats 600000 in
theorem homogeneous_coordinates (hw : ∀ i, 0 < w i) (hg : ∀ i, IsHomogeneous (g i) (w i))
    (hgi : Function.Injective (aeval (R:=ℂ) g)) (S : Submodule ℂ (Poly J)) (n : ℕ)
    (hs : ∀ p, p ∈ S ↔ IsHomogeneous p n ∧ ∃ f : Poly I, aeval g f = p) :
    Nonempty ((↥(weights w n) → ℂ) ≃ₗ[ℂ] S) := by
  let L := (aeval (R:=ℂ) g).toLinearMap.comp (assemble w n)
  have hi : Function.Injective L := hgi.comp (assemble_injective w n)
  have hL (x) : L x = aeval (R:=ℂ) g (assemble w n x) := rfl
  suffices h : S = LinearMap.range L by
    rw [h]
    exact ⟨LinearEquiv.ofInjective L hi⟩
  apply le_antisymm
  · intro p hp
    obtain ⟨hp,f,rfl⟩ := (hs p).mp hp
    refine ⟨fun e => coeff e.val f,?_⟩
    rw [hL,assemble_pick,← component_eval hw hg,homogeneousComponent_of_mem (n:=n) hp,if_pos rfl]
  · rintro _ ⟨x,rfl⟩
    rw [hL,hs]
    refine ⟨?_,assemble w n x,rfl⟩
    rw [assemble_apply,map_sum]
    apply homog_sum
    intro e _
    have hx := homogeneous_eval hg e.val (x e)
    rwa [(mem_weights hw _).mp e.prop] at hx

theorem coordinate_dimension (hw : ∀ i, 0 < w i) (hg : ∀ i, IsHomogeneous (g i) (w i))
    (hgi : Function.Injective (aeval (R:=ℂ) g)) (S : Submodule ℂ (Poly J)) (n : ℕ)
    (hs : ∀ p, p ∈ S ↔ IsHomogeneous p n ∧ ∃ f : Poly I, aeval g f = p) :
    Module.Finite ℂ S ∧ Module.finrank ℂ S = PowerSeries.coeff ℕ n (∏ i, multiples (w i)) := by
  obtain ⟨e⟩ := homogeneous_coordinates hw hg hgi S n hs
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,?_⟩
  rw [← e.finrank_eq, Module.finrank_pi_fintype]
  simp [weights_card]

end FQHEResearch.PairedH03
