import FQHEResearch.JainA07Resolution
import FQHEResearch.JainA06Transfer

open scoped BigOperators
namespace FQHEResearch.JainJK04SignedLift
open JainA08Occupation
open JainA06 JainA07 JainA02PhysicalHilbert JainA02FluxBasis

variable {N k M : ℕ} {J : Type*} [Fintype J]

/-- Genuine local orbital operator tensored with the identity
on all spectators, in the already verified sphere metric.
No positivity or absence of cancellations is assumed. -/
noncomputable def liftLocal (e : Fin (N+1)≃Fin (k+1)⊕J)
    (A : H k M→ₗ[ℂ]H k M) : H N M→ₗ[ℂ]H N M where
  toFun x:=assemble e (fun v=>A (sliceH e v x))
  map_add' x y:=by
    apply sub_eq_zero.mp
    apply slice_separates e
    intro v
    simp only [map_sub,map_add,slice_assemble,sub_self]
  map_smul' c x:=by
    apply sub_eq_zero.mp
    apply slice_separates e
    intro v
    simp only [map_sub,map_smul,slice_assemble,RingHom.id_apply,sub_self]

theorem liftLocal_slice (e : Fin (N+1)≃Fin (k+1)⊕J)
    (A : H k M→ₗ[ℂ]H k M) (x : H N M) (v : J→Fin (M+1)) :
    sliceH e v (liftLocal e A x)=A (sliceH e v x) := by
  change sliceH e v (assemble e (fun w : J→Fin (M+1)=>A (sliceH e w x)))=A (sliceH e v x)
  rw [slice_assemble]

theorem liftLocal_zero_iff (e : Fin (N+1)≃Fin (k+1)⊕J)
    (A : H k M→ₗ[ℂ]H k M) (x : H N M) :
    liftLocal e A x=0 ↔ ∀ v,A (sliceH e v x)=0 := by
  constructor
  · intro h v
    rw [← liftLocal_slice,h,map_zero]
  · intro h
    apply slice_separates e
    intro v
    rw [liftLocal_slice,h v]

theorem liftLocal_full_iff {p : ℕ} (e : Fin (k+1)≃Fin (k+1)⊕J)
    (A : H k M→ₗ[ℂ]H k M) (f : FluxSpace k M) (hf : Statistics p f.val) :
    liftLocal e A (physicalEquiv k M f)=0 ↔ A (physicalEquiv k M f)=0 := by
  rw [liftLocal_zero_iff]
  constructor
  · intro h
    obtain ⟨c,hc,he⟩:=full_slice e (fun _=>0) hf
    have hz:=h (fun _=>0)
    rw [he,map_smul] at hz
    exact (smul_eq_zero.mp hz).resolve_left hc
  · intro h v
    obtain ⟨c,_,he⟩:=full_slice e v hf
    rw [he,map_smul,h,smul_zero]

end FQHEResearch.JainJK04SignedLift
