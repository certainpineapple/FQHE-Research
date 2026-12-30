import FQHEResearch.JainA09PeakTest
import FQHEResearch.JainA09Exchange
import FQHEResearch.JainA09Average

/-! Paper I, §26. Collect the rejected Euclidean coefficient vectors
with the spectator metric of the sphere. -/

namespace FQHEResearch.JainA09Readout
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA06
open FQHEResearch.JainA09Tensor
open FQHEResearch.JainA09PeakTest
open FQHEResearch.JainA09Comparison
open FQHEResearch.JainA09Coefficients
open FQHEResearch.JainA09Profile
open FQHEResearch.JainA09Average
open FQHEResearch.JainA09Exchange
open FQHEResearch.JainA09Rule
open FQHEResearch.JainA09Pole

variable {N M t p : ℕ} {J : Type} [Fintype J] (e : Fin (N+1) ≃ Fin 6 ⊕ J)

noncomputable def spectatorScale (v : J → Fin (M+1)) : ℂ :=
  (Real.sqrt (∏ j, 1 / (Nat.choose M (v j).val : ℝ)) : ℂ)

theorem scale_ne (v : J → Fin (M+1)) : spectatorScale v ≠ 0 := by
  have h : 0 < ∏ j, 1 / (Nat.choose M (v j).val : ℝ) := by
    apply Finset.prod_pos
    intro j _
    exact one_div_pos.mpr (by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (v j).isLt))
  unfold spectatorScale
  exact_mod_cast (Real.sqrt_pos.mpr h).ne'

abbrev Output (J : Type) [Fintype J] (M t : ℕ) :=
  PiLp 2 (fun _ : J → Fin (M+1) => H 5 t)

noncomputable def readout (t : ℕ) (A : Submodule ℂ (P 5)) :
    H N M →ₗ[ℂ] Output J M t :=
  (WithLp.linearEquiv 2 ℂ ((J → Fin (M+1)) → H 5 t)).symm.toLinearMap.comp
    ({ toFun := fun x v => spectatorScale v • test t A (sliceH e v x)
       map_add' := fun x y => by funext v; simp [smul_add]
       map_smul' := fun r x => by funext v; simp [smul_comm (spectatorScale v) r] } :
         H N M →ₗ[ℂ] ((J → Fin (M+1)) → H 5 t))

theorem readout_zero (A : Submodule ℂ (P 5)) (ha : A ≤ FluxSpace 5 t) (x : H N M) :
    readout e t A x = 0 ↔ ∀ v, polynomial 5 M (sliceH e v (pole (cluster e) t x)) ∈ A := by
  change (WithLp.linearEquiv 2 ℂ ((J → Fin (M+1)) → H 5 t)).symm
    (fun v => spectatorScale v • test t A (sliceH e v x)) = 0 ↔ _
  rw [map_eq_zero_iff _ (LinearEquiv.injective _),funext_iff]
  simp only [Pi.zero_apply,smul_eq_zero,scale_ne,false_or,test_zero A ha,extract_pole]

theorem six_twirl (S : Finset (Fin (N+1))) (hS : S.card = 6) (f : FluxSpace N M)
    (hs : Statistics p f.val) :
    twirl S (readout (frameFor S hS) (sixCut p) (allowedSix p)).toContinuousLinearMap
        (physicalEquiv _ _ f) = 0 ↔
      physicalEquiv _ _ f ∈ accepted S (sixCut p) (sixPeak S p) := by
  apply twirl_pole
  intro g
  have he : cluster (k:=5) (frameFor S hS) = S := frame_clusterSet _ _
  rw [LinearMap.coe_toContinuousLinearMap', readout_zero _ _ (six_bound p),he]
  exact six_peak_iff S hS _ (rotated_sector _ S he f hs _ g)

end FQHEResearch.JainA09Readout
