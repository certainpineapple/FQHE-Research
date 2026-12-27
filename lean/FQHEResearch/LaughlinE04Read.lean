import FQHEResearch.LaughlinE04Occupation
import FQHEResearch.LaughlinE04Full

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial
variable {n m r L d flux : ℕ}

def packet (n m L d : ℕ) : Submodule ℝ (Window n m L) :=
  (space n d).map (readout n m L).toLinearMap

theorem state_mem (n m L : ℕ) {w} (hw : wt w = d) : state n m L w ∈ packet n m L d :=
  ⟨_, ps_mem n w hw, rfl⟩

def amplitude (flux m : ℕ) (e : Expo n) : P n →ₗ[ℝ] ℝ :=
  normFactor flux e • ((lcoeff ℝ e).comp (LinearMap.mul ℝ (P n) (delta n ^ m)))

theorem amplitude_apply (flux m : ℕ) (e : Expo n) (p : P n) :
    amplitude flux m e p = normFactor flux e * coeff e (delta n ^ m * p) := rfl

def slater (n m L d flux : ℕ) : Window n m L →ₗ[ℝ] (Sector n m L d → ℝ) :=
  let W := (silent n m L).restrictScalars ℝ
  W.liftQ (LinearMap.pi (fun I => amplitude flux m I.val)) (by
    intro p hp
    ext I
    change normFactor flux I.val * coeff I.val (delta n ^ m * p) = 0
    have h : delta n ^ m * p ∈ erased n L := hp
    rw [h _ I.property.2.1, mul_zero])

theorem slater_apply (p : P n) (I : Sector n m L d) :
    slater n m L d flux (readout n m L p) I = amplitude flux m I.val p := rfl

theorem slater_injective (hm : m+1 = 2*r) (hf : L ≤ flux) :
    Function.Injective ((slater n m L d flux).domRestrict (packet n m L d)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,hx⟩ hx0
  obtain ⟨p,hp,rfl⟩ := hx
  apply Subtype.ext
  change readout n m L p = 0
  apply readout_zero.mpr
  intro e he
  by_contra hn
  obtain ⟨I,hI⟩ := select_occupation hm hp hn he
  exact mul_ne_zero (normFactor_ne hf I) hI (congrFun hx0 I)

theorem slater_dual (hm : m+1 = 2*r) (hf : L ≤ flux)
    (F : Window n m L →ₗ[ℝ] ℝ) (d : ℕ) :
    ∃ G : (Sector n m L d → ℝ) →ₗ[ℝ] ℝ,
      ∀ w, wt w = d → G (slater n m L d flux (state n m L w)) = F (state n m L w) := by
  obtain ⟨U,hU⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr (slater_injective (n := n) (d := d) hm hf))
  refine ⟨(F.domRestrict (packet n m L d)).comp U, fun w hw => ?_⟩
  let x : packet n m L d := ⟨_, state_mem n m L hw⟩
  exact congrArg (F.domRestrict (packet n m L d)) (DFunLike.congr_fun hU x)

end FQHEResearch.LaughlinE04
