import FQHEResearch.StaticD05Modes

/-! A uniform exponential alternative to the binomial envelope (D.31).
The inverse damping cost on a fixed band depends only on its width. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

variable {t u : Fin 7} {D d : ℕ} {f g : P 4}

def Band (t : Fin 7) (D : ℕ) (f : P 4) : Prop :=
  ∃ F : ℕ → P 4, (∀ i ∈ Finset.range (D+1), Mode t i (F i)) ∧
    (∑ i ∈ Finset.range (D+1), F i) = f

theorem Band.undamp (hf : Band t D f) (d : ℕ) :
    ∃ x, rotate (damp t (1/4)) x = f ∧ ‖tensor d x‖ ^ 2 ≤
      (4^D : ℝ)^2 * ‖tensor d f‖ ^ 2 := by
  obtain ⟨F,hF,rfl⟩ := hf
  let G (i : ℕ) := C ((4^i : ℝ) : ℂ) * F i
  refine ⟨∑ i ∈ Finset.range (D+1), G i, ?_, ?_⟩
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [G]
    rw [map_mul,rotate_C,hF i hi,← mul_assoc,← map_mul,← Complex.ofReal_mul,
      ← mul_pow,show (4:ℝ)*(1/4) = 1 by norm_num,one_pow,Complex.ofReal_one,map_one,one_mul]
  · rw [mode_mass t d _ G (fun i hi => (hF i hi).scale _),mode_mass t d _ F hF,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    dsimp only [G]
    rw [C_mul',map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),mul_pow]
    have hi' := Finset.mem_range.mp hi
    gcongr <;> first | omega | norm_num

def error (D M : ℕ) : ℝ := (4^D : ℝ)^2 * (3/4 : ℝ)^M

theorem error_nonneg (D M : ℕ) : 0 ≤ error D M := by unfold error; positivity

theorem band_overlap (hne : t ≠ u) (hf : Band t D f) (hg : Band u D g)
    {M : ℕ} (hd : M ≤ d) :
    ‖@inner ℂ _ _ (tensor d f) (tensor d g)‖ ≤
      error D M * ‖tensor d f‖ * ‖tensor d g‖ := by
  obtain ⟨x,hx,nx⟩ := hf.undamp d
  obtain ⟨y,hy,ny⟩ := hg.undamp d
  have hh := damped_overlap hne d x y
  rw [hx,hy] at hh
  have hpow : (1/2 : ℝ)^d ≤ ((3/4 : ℝ)^M)^2 := by
    rw [pow_right_comm]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (error_nonneg _ _) (norm_nonneg _))
    (norm_nonneg _))
  apply hh.trans
  calc
    _ ≤ ((3/4 : ℝ)^M)^2 * ((4^D : ℝ)^2 * ‖tensor d f‖^2) *
        ((4^D : ℝ)^2 * ‖tensor d g‖^2) := by gcongr
    _ = _ := by unfold error; ring

end
end FQHEResearch.StaticD05.Four
