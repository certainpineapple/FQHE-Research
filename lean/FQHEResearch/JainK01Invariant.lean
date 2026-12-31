import FQHEResearch.JainK01Stable
import FQHEResearch.JainK01Slices
import FQHEResearch.JainA09Tensor
import FQHEResearch.JainA09Coefficients
import FQHEResearch.JainA09Orbit

/-! Paper II, Appendix A1. Lift the closed local determinant span
to a cluster and transport its angular stability to physical rotations. -/

namespace FQHEResearch.JainK01Invariant
open FQHEResearch
open JainK01Tensor JainK01Allowed JainK01Stable JainK01Slices JainK01Projection
open JainA02PhysicalHilbert JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA06 JainA09Tensor JainA09Coefficients JainA09Invariant JainA09Orbit

variable {N k n M p : ℕ} {J : Type} [Fintype J] (e : Index N ≃ Index k ⊕ J)

noncomputable def localSpace (k M p : ℕ) : Submodule ℂ (H k M) :=
  (full k p).comap ((coordinates k).comp (polynomial k M))

theorem localSpace_mem (f : FluxSpace k M) :
    physicalEquiv k M f ∈ localSpace k M p ↔ coordinates k f.val ∈ full k p := by
  rw [localSpace,Submodule.mem_comap,LinearMap.comp_apply,polynomial_apply]

theorem local_invariant (hp : 1 ≤ p) : Invariant Finset.univ (localSpace k M p) := by
  have hr (x : H k M) (h : x ∈ localSpace k M p) :
      transport (raiseFlux Finset.univ) x ∈ localSpace k M p := by
    obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective x
    rw [transport_apply,localSpace_mem]
    exact raise_poly hp ((localSpace_mem f).mp h)
  have hl (x : H k M) (h : x ∈ localSpace k M p) :
      transport (lowerFlux Finset.univ) x ∈ localSpace k M p := by
    obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective x
    rw [transport_apply,localSpace_mem]
    exact lower_poly hp M ((localSpace_mem f).mp h)
  refine ⟨hr,hl,?_⟩
  intro x hx
  rw [← (transport_lie _ _ _ (actual_flux_lie Finset.univ)).RL x]
  exact Submodule.sub_mem _ (hr _ (hl _ hx)) (hl _ (hr _ hx))

noncomputable def lifted (M p : ℕ) : Submodule ℂ (H N M) :=
  ⨅ v, (localSpace k M p).comap (sliceH e v)

omit [Fintype J] in
theorem lifted_mem (x : H N M) :
    x ∈ lifted e M p ↔ ∀ v, sliceH e v x ∈ localSpace k M p := by
  simp only [lifted,Submodule.mem_iInf,Submodule.mem_comap,forall_const]

theorem lifted_invariant (hp : 1 ≤ p) : Invariant (cluster e) (lifted e M p) := by
  have h := local_invariant (k:=k) (M:=M) hp
  constructor <;> intro x hx <;> rw [lifted_mem] at hx ⊢ <;> intro v
  · rw [extract_R]; exact h.raise _ (hx v)
  · rw [extract_L]; exact h.lower _ (hx v)
  · rw [extract_Z]; exact h.height _ (hx v)

theorem wave_rotated (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p)
    (g : GroupAt (cluster e) (flux n p)) :
    act (cluster e) g (physicalEquiv _ _ (wave s p)) ∈ lifted e (flux n p) p := by
  apply (invariant_iff _ _).mp (lifted_invariant e hp) g
  rw [lifted_mem]
  intro v
  rw [sliceH_apply,localSpace_mem]
  exact wave_local e s hn hp v

end FQHEResearch.JainK01Invariant
