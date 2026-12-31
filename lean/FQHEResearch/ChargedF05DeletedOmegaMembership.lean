import FQHEResearch.ChargedF05DeletedDoubleTable
import FQHEResearch.ChargedF05SingleLayer
import FQHEResearch.ChargedF04Interpolation
import FQHEResearch.ChargedF05Deletion
import FQHEResearch.ChargedF06CandidateKernel

/-! Every literal deleted witness has an actual U row preimage.
The two-pair layer is matched by one physical lift; the residual
is then in the single-pair layer already closed above. -/
open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA02RelativeIdeal JainA05RankStability.Exterior
open JainA05LocalKernel JainA05LocalRows JainA05LocalOrders JainA05LocalRestriction
open ParticleSupport OrderJump

theorem specialize_contract {N u r : ℕ} (e : Split N u r)
    (z : Fin (u+1) → ℂ) (F : P N) :
    specialize e z F = contract e (aeval z).toLinearMap F := by
  induction F using pure_induction e with
  | hadd F G hF hG => simp only [map_add,hF,hG]
  | hmul f g =>
    rw [specialize_pure,contract_pure]
    rfl

theorem pin_headSplit (m : ℕ) (x : ℂ) (F : P (m+1)) :
    pin (m+1) x F = specialize (headSplit m) (fun _ : Fin 1 => x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [pin,chargedResidueHeadSpecialize_C,specialize]
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,hF]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pin,chargedResidueHeadSpecialize_X_zero,specialize,headSplit]
    · simp [pin,chargedResidueHeadSpecialize_X_succ,specialize,headSplit]

theorem deletedOmega_K (n p : ℕ) (hp : 1 ≤ p) (x : ℂ) :
    deletedOmega n p x ∈ JainA05LocalKernel.K (n+4) p := by
  let e := headSplit (n+4)
  have hf := omega_mem_K (n+3) p (by omega) hp
  have h := contract_mem e (aeval (fun _ : Fin 1 => x)).toLinearMap hf
  have hle : support e (JainA05LocalKernel.K (n+5) p) ≤ JainA05LocalKernel.K (n+4) p :=
    support_le.mpr (fun _ hG d => coefficient_K e d hG)
  unfold deletedOmega
  rw [pin_headSplit,specialize_contract]
  exact hle h

theorem deletedOmega_mem (hp : 2 ≤ p) (hn : 1 ≤ n) (x : ℂ) :
    deletedOmega n p x ∈ U (n+4) p := by
  have hF := deletedOmega_K n p (by omega : 1 ≤ p) x
  obtain ⟨G,hG,hEq⟩ := deleted_two_image (n:=n) hp hn x
  have hr : deletedOmega n p x-G ∈ JainA05LocalKernel.K (n+4) p :=
    (JainA05LocalKernel.K (n+4) p).sub_mem hF (U_le_K _ _ (by omega) hG)
  have hz (u v : ℂ) (huv : u ≠ v) :
      twoRead (n:=n) p u v (deletedOmega n p x-G) = 0 := by
    have h := hEq (pair u v huv)
    change twoRead (n:=n) p u v G = twoRead (n:=n) p u v (deletedOmega n p x) at h
    rw [map_sub,h,sub_self]
  have hm := single_layer_mem hp hr hz
  simpa only [sub_add_cancel] using (U (n+4) p).add_mem hm hG

/-- Recover every deleted coefficient in the actual row image
by the already verified interpolation theorem, not a finite fit. -/
theorem deletedOmega_coeff (hp : 2 ≤ p) (hn : 1 ≤ n) (d : ℕ) :
    firstCoeff d (omega (n+3) p) ∈ U (n+4) p := by
  apply interpolate (headSplit (n+4)) (omega (n+3) p)
  intro z
  have hz : z = fun _ : Fin 1 => z 0 := by
    funext i
    have hi : (i : Fin 1) = 0 := by
      apply Fin.ext
      change i.val = 0
      have := i.isLt
      omega
    rw [hi]
  rw [hz,← pin_headSplit]
  exact deletedOmega_mem hp hn (z 0)

end FQHEResearch.OrbitalWindow.Mark
