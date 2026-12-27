import FQHEResearch.JainA06Direction
import FQHEResearch.JainA01OriginalHamiltonian

/-! §13. Choose one labelling per subset, agreeing definitionally
with the A01 six-body frame. At full size a slice of a physical
state is just the same vector times the exchange character. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA01PhysicalPermutations JainA01OriginalHamiltonian

variable {N k M p : ℕ}

noncomputable def chooseGroup (S : Finset (Fin (N+1))) (h : S.card = k+1) :
    {i // i ∈ S} ≃ Fin (k+1) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_fin,h])

noncomputable def frame (S : Finset (Fin (N+1))) (h : S.card = k+1) :
    Fin (N+1) ≃ Fin (k+1) ⊕ {i // i ∉ S} :=
  (partitionS S).trans (Equiv.sumCongr (chooseGroup S h) (Equiv.refl _))

theorem frame_set (S : Finset (Fin (N+1))) (h : S.card = k+1) :
    Finset.univ.map (inside (frame S h)) = S := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact ((chooseGroup S h).symm j).prop
  · intro hi
    apply Finset.mem_map.mpr
    refine ⟨chooseGroup S h ⟨i,hi⟩,Finset.mem_univ _,?_⟩
    change ((chooseGroup S h).symm (chooseGroup S h ⟨i,hi⟩)).val = i
    rw [Equiv.symm_apply_apply]

theorem full_slice {J : Type*} [Fintype J] (e : Fin (k+1) ≃ Fin (k+1) ⊕ J)
    (v : J → Fin (M+1)) {f : FluxSpace k M} (hf : Statistics p f.val) :
    ∃ a : ℂ, a ≠ 0 ∧ sliceH e v (physicalEquiv k M f) = a • physicalEquiv k M f := by
  let σ : Equiv.Perm (Fin (k+1)) :=
    Equiv.ofBijective (inside e) (Finite.injective_iff_bijective.mp (inside e).injective)
  have he : slice e v f = permFlux σ.symm f := by
    apply coeffVector_injective
    funext u
    rw [slice_coeff,permFlux_coeff]
    apply congrArg (coeffVector f)
    funext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [cfgPull,Equiv.symm_apply_apply]
    change Sum.elim u v (e (e.symm (Sum.inl j))) = u j
    rw [Equiv.apply_symm_apply]
    rfl
  rw [sliceH_apply,he,permFlux_of_parity f hf,map_smul]
  refine ⟨_,?_,rfl⟩
  apply pow_ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h|h <;> simp [h]

theorem full_pass_iff (q : Direction k M) {f : FluxSpace k M} (hf : Statistics p f.val)
    {J : Type*} [Fintype J] (e : Fin (k+1) ≃ Fin (k+1) ⊕ J) :
    (∀ v, Pass q (sliceH e v (physicalEquiv k M f))) ↔ Pass q (physicalEquiv k M f) := by
  constructor
  · intro h r
    obtain ⟨a,ha,he⟩ := full_slice e (fun _ => 0) hf
    have hz := h (fun _ => 0) r
    rw [he,inner_smul_right] at hz
    exact (mul_eq_zero.mp hz).resolve_left ha
  · intro h v r
    obtain ⟨a,_,he⟩ := full_slice e v hf
    rw [he,inner_smul_right,h r,mul_zero]

end FQHEResearch.JainA06
