import FQHEResearch.ChargedF05SingleMarkerImage
import FQHEResearch.ChargedF05Vanish
import FQHEResearch.JainA05SingleLiftZero

/-! Close the last stage of the general row-image lifting:
once all single-pair reads agree with one actual U polynomial,
the residual has a full extra Vandermonde and is already in U. -/
open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA02RelativeIdeal JainA02PhysicalDelta
open JainA05LocalRows JainA05LocalKernel JainA05SingleLift
open JainA05RowPermutation JainA05LocalOrders

variable {n p : ℕ}

theorem oneInput_ne (p : ℕ) (w : ℂ) :
    oneInput (n:=n) p w ≠ 0 := by
  unfold oneInput cross
  exact mul_ne_zero (pow_ne_zero _ (pinned_ne _ _)) (pow_ne_zero _ (delta_ne _))

/-- The exact physical divided read of a statistically allowed
residual can only vanish identically if there is an additional
Vandermonde factor. The actual row ideal contains that vector. -/
theorem zero_oneRead_mem (hp : 1 ≤ p) {F : P (n+2)} (hF : F ∈ K (n+2) p)
    (hz : ∀ w : ℂ, oneRead (n:=n) p w F = 0) :
    F ∈ U (n+2) p := by
  obtain ⟨Q,hQ,hres⟩ := K_division hp hF
  have hQ' := hQ
  rw [← charged_eq_Delta] at hQ'
  have he (w : ℂ) : chargedPairSpecialize (n+1) w Q = 0 := by
    have h := hz w
    rw [hQ',read_one] at h
    have hf : ((p-1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [smul_eq_zero,or_iff_right hf] at h
    exact (mul_eq_zero.mp h).resolve_left (oneInput_ne _ _)
  obtain ⟨T,_,hT⟩ := symmetric_square hres.sym he
  apply from_delta hp hF.1
  rw [hQ',hT,← mul_assoc,← pow_add,show p-1+2=p+1 by omega,
    charged_eq_Delta,pow_succ]
  exact ⟨Delta (n+2)*T,by ring⟩

/-- Membership in the simultaneous readout image suffices to
recover the original vector itself; there is no assumed surjectivity
of a local test on the entire K space. -/
theorem oneRead_image_mem (hp : 1 ≤ p) {F : P (n+2)} (hF : F ∈ K (n+2) p)
    (h : (fun q : Chart 1 0 => oneRead (n:=n) p (q.w 0) F) ∈ I1 p n) :
    F ∈ U (n+2) p := by
  obtain ⟨G,hG,hEq⟩ := h
  have hr : F-G ∈ K (n+2) p :=
    (K (n+2) p).sub_mem hF (U_le_K _ _ hp hG)
  have hz (w : ℂ) : oneRead (n:=n) p w (F-G) = 0 := by
    have he := hEq (one w)
    change oneRead (n:=n) p w G = oneRead (n:=n) p w F at he
    rw [map_sub,he,sub_self]
  have hm := zero_oneRead_mem hp hr hz
  simpa only [sub_add_cancel] using (U (n+2) p).add_mem hm hG

end FQHEResearch.OrbitalWindow.Mark
