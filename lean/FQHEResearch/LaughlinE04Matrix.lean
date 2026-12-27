import FQHEResearch.LaughlinE04Read
import Mathlib.Data.Matrix.Rank

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open Matrix
variable {a b m r L M d flux u : ℕ}

def atom (n m L d flux : ℕ) (w : List ℕ) : Sector n m L d → ℝ :=
  slater n m L d flux (state n m L w)

def spectral (a b m L M d flux : ℕ) :
    Matrix (Sector a m L d) (Sector b m M d) ℝ :=
  Matrix.of fun I J => moment (-(m:ℝ)) d
    (fun w => atom a m L d flux w I * atom b m M d flux w J)

lemma spectral_col (J : Sector b m M d) :
    (spectral a b m L M d flux).col J =
      moment (-(m:ℝ)) d (fun w => atom b m M d flux w J • atom a m L d flux w) := by
  funext I
  have h := map_moment (LinearMap.proj I : (Sector a m L d → ℝ) →ₗ[ℝ] ℝ) (-(m:ℝ)) d
    (fun w => atom b m M d flux w J • atom a m L d flux w)
  exact Eq.trans (moment_congr _ _ (fun w _ => mul_comm _ _)) h.symm

theorem spectral_right (F : (Sector a m L d → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ J, F ((spectral a b m L M d flux).col J) = 0) :
    moment (-(m:ℝ)) d (fun w => F (atom a m L d flux w) • atom b m M d flux w) = 0 := by
  funext J
  have H := h J
  rw [spectral_col, map_moment] at H
  have hp := map_moment (LinearMap.proj J : (Sector b m M d → ℝ) →ₗ[ℝ] ℝ)
    (-(m:ℝ)) d (fun w => F (atom a m L d flux w) • atom b m M d flux w)
  refine hp.trans (Eq.trans ?_ H)
  apply moment_congr
  intro w _
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

theorem spectral_annihilator (h : Polar a b m r L M) (ha : 0 < a) (hL : L = u + r*(a-1))
    (hf : M ≤ flux) (F : (Sector a m L d → ℝ) →ₗ[ℝ] ℝ)
    (hF : ∀ J, F ((spectral a b m L M d flux).col J) = 0) :
    ∀ w, wt w = d → F (atom a m L d flux w) = 0 := by
  apply nondegenerate h ha hL (F.comp (slater a m L d flux))
  intro G
  obtain ⟨Y,hY⟩ := slater_dual h.odd hf G d
  have hh := congrArg Y (spectral_right F hF)
  rw [map_moment, map_zero] at hh
  refine Eq.trans ?_ hh
  apply moment_congr
  intro w hw
  rw [map_smul, smul_eq_mul, ← hY w hw]
  rfl

theorem spectral_span (h : Polar a b m r L M) (ha : 0 < a) (hL : L = u + r*(a-1))
    (hf : M ≤ flux) :
    Submodule.span ℝ (Set.range (spectral a b m L M d flux).col) =
      (packet a m L d).map (slater a m L d flux) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨J,rfl⟩
    rw [spectral_col]
    apply moment_mem
    intro w hw
    apply Submodule.smul_mem
    exact ⟨_, state_mem _ _ _ hw, rfl⟩
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    apply by_dual
    intro F hF
    have hh (J) := hF ((spectral a b m L M d flux).col J)
      (Submodule.subset_span (Set.mem_range_self J))
    let f := (F.comp (slater a m L d flux)).comp (readout a m L).toLinearMap
    exact ps_span (F := f) (spectral_annihilator h ha hL hf F hh) hp

end FQHEResearch.LaughlinE04
