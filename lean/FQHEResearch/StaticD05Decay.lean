import FQHEResearch.StaticD05BareBound
import FQHEResearch.StaticD05Comparison
import FQHEResearch.StaticD05Exponential

/-! Exponential four-body decay on the entire physical unit sphere.
All public statements in this file use the actual relative degree M. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane Filter
noncomputable section

def form (p M : ℕ) (x : P 4) := connected p (M-1) x

def domain (p M : ℕ) : Set (P 4) :=
  {x | Relative 4 M x ∧ Physical p x ∧ size (M-1) x = 1}

def normBlock (p M : ℕ) := sSup ((fun x => |form p M x|) '' domain p M)

def width (p M : ℕ) :=
  sSup (form p M '' domain p M) - sInf (form p M '' domain p M)

variable {p : ℕ}

theorem decay_form (hp : p = 1 ∨ p = 2) :
    ∀ᶠ M : ℕ in atTop, ∀ x : P 4, Relative 4 M x → Physical p x →
      |form p M x| ≤ envelope (buffer p) * (7/8 : ℝ)^M * size (M-1) x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small_loss (buffer p))
  filter_upwards [eventually_ge_atTop (N+1)] with M hM
  obtain _|M := M
  · omega
  intro x hx hs
  apply (comparison hp hx hs (hN M (by omega))).trans
  apply le_trans (mul_le_mul_of_nonneg_left (bare_bound hp M x) (loss_nonneg _ _))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exponential M _) (size_nonneg _ _)

theorem norm_bound (hp : p = 1 ∨ p = 2) :
    ∀ᶠ M : ℕ in atTop, normBlock p M ≤ envelope (buffer p) * (7/8 : ℝ)^M := by
  filter_upwards [decay_form hp] with M h
  unfold normBlock
  rcases (domain p M).eq_empty_or_nonempty with he|hn
  · rw [he,Set.image_empty,Real.sSup_empty]
    exact mul_nonneg (envelope_pos _).le (by positivity)
  apply csSup_le (hn.image _)
  rintro _ ⟨x,⟨hx,hs,hu⟩,rfl⟩
  simpa only [hu,mul_one] using h x hx hs

theorem width_bound (hp : p = 1 ∨ p = 2) :
    ∀ᶠ M : ℕ in atTop, |width p M| ≤ 2 * envelope (buffer p) * (7/8 : ℝ)^M := by
  filter_upwards [decay_form hp] with M h
  unfold width
  rcases (domain p M).eq_empty_or_nonempty with he|hn
  · rw [he,Set.image_empty,Real.sSup_empty,Real.sInf_empty,sub_zero,abs_zero]
    have he := envelope_pos (buffer p)
    positivity
  let A := envelope (buffer p) * (7/8 : ℝ)^M
  have hall (y : ℝ) (hy : y ∈ form p M '' domain p M) : -A ≤ y ∧ y ≤ A := by
    obtain ⟨x,⟨hx,hs,hu⟩,rfl⟩ := hy
    apply abs_le.mp
    simpa only [hu,mul_one] using h x hx hs
  have hl := le_csInf (hn.image (form p M)) (fun y hy => (hall y hy).1)
  have hu := csSup_le (hn.image (form p M)) (fun y hy => (hall y hy).2)
  have hm := csInf_le_csSup (s := form p M '' domain p M)
    ⟨_,fun _ h => (hall _ h).1⟩ ⟨_,fun _ h => (hall _ h).2⟩ (hn.image _)
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  change _ ≤ 2 * _ * _
  dsimp [A] at hl hu
  linarith

theorem width_tendsto_zero (hp : p = 1 ∨ p = 2) : Tendsto (width p) atTop (nhds 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num : (7:ℝ)/8 < 1)).const_mul (2 * envelope (buffer p))
  rw [mul_zero] at ht
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using width_bound hp) ht

end
end FQHEResearch.StaticD05.Four
