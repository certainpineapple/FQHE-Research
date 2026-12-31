import FQHEResearch.ChargedF05Word
import Mathlib.Data.Fintype.Pi

/-! Paper V, W.7–8. Complex coefficients may be chosen independently
at each body order. No coefficients depend on the particle sector. -/

noncomputable section
namespace FQHEResearch.OrbitalWindow

abbrev Interaction (ℓ : ℕ) := (a : ℕ) → Word ℓ a → ℂ
abbrev Sectors (ℓ : ℕ) := (m : ℕ) → Submodule ℂ (State ℓ m)

variable {ℓ m a b : ℕ}

namespace Interaction

def layer (H : Interaction ℓ) (a m : ℕ) : Module.End ℂ (State ℓ m) :=
  ∑ w : Word ℓ a, H a w • normal a m w

def act (H : Interaction ℓ) (b m : ℕ) : Module.End ℂ (State ℓ m) :=
  ∑ a ∈ Finset.range (b+1), H.layer a m

def Selects (H : Interaction ℓ) (b : ℕ) (S : Sectors ℓ) : Prop :=
  ∀ m ≤ ℓ, ∀ f : State ℓ m, Skew _ f → (H.act b m f = 0 ↔ f ∈ S m)

variable (H : Interaction ℓ)

theorem layer_high (h : m < a) (f : State ℓ m) : H.layer a m f = 0 := by
  simp only [layer,LinearMap.sum_apply,LinearMap.smul_apply,normal_high _ h,
    smul_zero,Finset.sum_const_zero]

theorem layer_spectator (h : a ≤ m) {f : State ℓ (m+1)} (hf : Skew _ f) :
    ∑ i, create i (H.layer a m (cut i f)) =
      ((m+1-a : ℕ) : ℂ) • H.layer a (m+1) f := by
  simp only [layer,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  rw [Finset.sum_comm,Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [← Finset.smul_sum,normal_spectator w h hf,smul_comm]

theorem layer_zero (h : a ≤ m) {f : State ℓ (m+1)} (hf : Skew _ f)
    (hd : ∀ i, H.layer a m (cut i f) = 0) : H.layer a (m+1) f = 0 := by
  have he := H.layer_spectator h hf
  simp only [hd,map_zero,Finset.sum_const_zero] at he
  have hn : ((m+1-a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (smul_eq_zero.mp he.symm).resolve_left hn

theorem act_eq (hb : m ≤ b) (f : State ℓ m) :
    H.act b m f = (∑ a ∈ Finset.range m, H.layer a m f) + H.layer m m f := by
  rw [act,LinearMap.sum_apply,← Finset.sum_range_succ]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hb))
  intro a _ ha
  apply H.layer_high
  rw [Finset.mem_range] at ha
  omega

end Interaction

end FQHEResearch.OrbitalWindow
