import FQHEResearch.StaticD05ContactIdentity
import FQHEResearch.StaticD05Cutoffs

/-! Transfer the uniform bound to the original polar integral and
the unmodified labelled infima of D.14, at physical degree M. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03 StaticD03.Plane StaticD01 Filter MeasureTheory MvPolynomial
open scoped InnerProductSpace
noncomputable section

theorem minimum_congr {V : Type*} {q r : V → ℝ} {S : Set V}
    (h : ∀ y ∈ S, q y = r y) : minimum q S = minimum r S := by
  unfold minimum
  rw [Set.image_congr h]

variable {p M : ℕ}

theorem integral_eq (hp : p = 1 ∨ p = 2) (hM : 0 < M) (x : P 4) :
    connectedFour p M x = form p M x := by
  obtain _|M := M
  · omega
  have ha : joined p (M+1) x = whole p M x :=
    minimum_congr fun F hF => Finset.sum_congr rfl fun e _ => pair_cost e hp hF
  have hb (t : Fin 7) : cluster p (M+1) t x = piece p M x t := by
    apply minimum_congr
    intro F hF
    unfold within part
    exact Finset.sum_congr rfl fun e _ => by rw [pair_cost e hp hF]
  have hc (e : Fin 6) : onePair (ends e).1 (ends e).2 p (M+1) x = single p M x e :=
    minimum_congr fun _ hF => pair_cost e hp hF
  simp only [connectedFour,ha,hb,hc,form,Nat.add_sub_cancel,connected]

def gaussianSize (x : P 4) := ∫ u, ‖atSample u x‖^2 ∂sphere 4

theorem size_eq {x : P 4} (hx : Relative 4 M x) (hM : 0 < M) :
    gaussianSize x = size (M-1) x := by
  let A : Change := fun i j => if i = j then 1 else 0
  have h : rotate A = RingHom.id _ := by
    apply ringHom_ext
    · intro; simp
    · intro i; simp [coordinate,A,apply_ite]
  have hc := calibrated_rotate A hx x
  rw [h,RingHom.id_apply,StaticD06.pairing,inner_self_eq_norm_sq_to_K] at hc
  apply Complex.ofReal_injective
  change ((∫ u, ‖value x u‖^2 ∂sphere 4 : ℝ) : ℂ) = _
  rw [bracket_sq,size,Nat.sub_add_cancel hM]
  change scalar x x = _
  rw [hc]
  simp

def unitBlock (p M : ℕ) : Set (P 4) := {x | Relative 4 M x ∧ Physical p x ∧ gaussianSize x = 1}

def integralNorm (p M : ℕ) := sSup ((fun x => |connectedFour p M x|) '' unitBlock p M)
def integralWidth (p M : ℕ) := diameter (unitBlock p M) (connectedFour p M)

theorem unitBlock_eq (hM : 0 < M) : unitBlock p M = domain p M := by
  ext x
  constructor
  · rintro ⟨hx,hs,hu⟩; exact ⟨hx,hs,(size_eq hx hM).symm.trans hu⟩
  · rintro ⟨hx,hs,hu⟩; exact ⟨hx,hs,(size_eq hx hM).trans hu⟩

theorem integral_decay (hp : p = 1 ∨ p = 2) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ᶠ M : ℕ in atTop, integralNorm p M ≤ K * Real.exp (-c*M) := by
  obtain ⟨c,K,hc,hK,h⟩ := four_exponential hp
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with M hM hm
  rw [integralNorm,unitBlock_eq hm,funext (integral_eq hp hm)]
  exact hM

theorem integral_width_zero (hp : p = 1 ∨ p = 2) :
    Tendsto (integralWidth p) atTop (nhds 0) := by
  apply (width_tendsto_zero hp).congr'
  filter_upwards [eventually_gt_atTop 0] with M hm
  rw [integralWidth,unitBlock_eq hm,funext (integral_eq hp hm)]
  rfl

end
end FQHEResearch.StaticD05.Four
