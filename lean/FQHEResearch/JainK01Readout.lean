import FQHEResearch.JainK01Invariant
import FQHEResearch.JainA09Readout
import FQHEResearch.JainA06Frame

/-! Paper II, (II.3). Orthogonal rejection in the complete labelled
coefficient space and Haar averaging over the physical rotation image. -/

namespace FQHEResearch.JainK01Readout
open FQHEResearch
open JainK01Tensor JainK01Projection JainK01Allowed JainK01Invariant
open JainA02PhysicalHilbert JainA02FluxBasis
open JainA06 JainA09Tensor JainA09Coefficients JainA09Pole JainA09Orbit JainA09Average
open FQHEResearch.JainA09Readout (spectatorScale scale_ne)

variable {N n k M p : ℕ} {J : Type} [Fintype J] (e : Index N ≃ Index k ⊕ J)

abbrev Output (J : Type) [Fintype J] (k M t : ℕ) :=
  PiLp 2 (fun _ : J → Fin (M+1) => H k t)

noncomputable def rejection (p t : ℕ) : H N M →ₗ[ℂ] Output J k M t :=
  (WithLp.linearEquiv 2 ℂ ((J → Fin (M+1)) → H k t)).symm.toLinearMap.comp
    ({ toFun := fun x v => spectatorScale v • test t (D k p t) (sliceH e v x)
       map_add' := fun x y => by funext v; simp [smul_add]
       map_smul' := fun r x => by funext v; simp [smul_comm (spectatorScale v) r] } :
         H N M →ₗ[ℂ] ((J → Fin (M+1)) → H k t))

theorem rejection_zero (p t : ℕ) (x : H N M) :
    rejection e p t x = 0 ↔
      ∀ v, polynomial k M (pole Finset.univ t (sliceH e v x)) ∈ D k p t := by
  change (WithLp.linearEquiv 2 ℂ ((J → Fin (M+1)) → H k t)).symm
    (fun v => spectatorScale v • test t (D k p t) (sliceH e v x)) = 0 ↔ _
  rw [map_eq_zero_iff _ (LinearEquiv.injective _),funext_iff]
  simp only [Pi.zero_apply,smul_eq_zero,scale_ne,false_or,test_zero _ (D_bounded k p t)]

theorem lifted_zero (t : ℕ) {x : H N M} (h : x ∈ lifted e M p) :
    rejection e p t x = 0 := by
  rw [rejection_zero]
  intro v
  have hx := (lifted_mem e x).mp h v
  obtain ⟨f,hf⟩ := (physicalEquiv k M).surjective (sliceH e v x)
  rw [← hf,localSpace_mem] at hx
  rw [← hf,pole,transport_apply,polynomial_apply]
  exact slice_mem t hx

variable [DecidableEq J]

noncomputable def averaged (p t : ℕ) : H N M →ₗ[ℂ] H N M :=
  twirl (cluster e) (rejection (M:=M) e p t).toContinuousLinearMap

theorem averaged_zero (p t : ℕ) (x : H N M) :
    averaged e p t x = 0 ↔ ∀ (g : GroupAt (cluster e) M) v,
      polynomial k M (pole Finset.univ t (sliceH e v (act (cluster e) g x))) ∈ D k p t := by
  rw [averaged,twirl_zero]
  simp only [LinearMap.coe_toContinuousLinearMap',rejection_zero]

theorem wave_averaged (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p) (t : ℕ) :
    averaged e p t (physicalEquiv _ _ (wave s p)) = 0 := by
  rw [averaged,twirl_zero]
  exact fun g => lifted_zero e t (wave_rotated e s hn hp g)

end FQHEResearch.JainK01Readout
