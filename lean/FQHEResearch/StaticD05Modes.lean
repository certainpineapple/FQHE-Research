import FQHEResearch.StaticD05Angle

/-! The transverse number eigenspaces are orthogonal for the Fischer
form. This argument also applies to the contact amplitudes. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

variable {t u : Fin 7} {k m : ℕ} {f g : P 4}

def Mode (t : Fin 7) (k : ℕ) (f : P 4) : Prop :=
  rotate (damp t (1/4)) f = C (((1/4 : ℝ)^k : ℝ) : ℂ) * f

theorem Mode.zero (t : Fin 7) (k : ℕ) : Mode t k 0 := by simp [Mode]

theorem Mode.add (hf : Mode t k f) (hg : Mode t k g) : Mode t k (f+g) := by
  unfold Mode at *
  rw [map_add,hf,hg,mul_add]

theorem Mode.mul (hf : Mode t k f) (hg : Mode t m g) : Mode t (k+m) (f*g) := by
  unfold Mode at *
  rw [map_mul,hf,hg,pow_add,Complex.ofReal_mul,map_mul,mul_mul_mul_comm]

theorem Mode.scale (hf : Mode t k f) (a : ℂ) : Mode t k (C a*f) := by
  unfold Mode at *
  rw [map_mul,rotate_C,hf,mul_left_comm]

theorem Mode.array (hf : Mode t k f) (d : ℕ) :
    tensor d (rotate (damp t (1/4)) f) = (((1/4 : ℝ)^k : ℝ) : ℂ) • tensor d f := by
  rw [hf,C_mul',map_smul]

theorem Mode.orthogonal (hf : Mode t k f) (hg : Mode t m g) (hn : k ≠ m) (d : ℕ) :
    @inner ℂ _ _ (tensor d f) (tensor d g) = 0 := by
  have he := tensor_adjoint _ _ (damp_symm t (1/4)) d f g
  rw [hf.array,hg.array,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    ← sub_eq_zero,← sub_mul] at he
  refine (mul_eq_zero.mp he).resolve_left ?_
  intro h
  have h' := Complex.ofReal_injective (sub_eq_zero.mp h)
  exact hn ((pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).injective h')

theorem orthogonal_mass {I : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset I) (v : I → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → @inner ℂ _ _ (v i) (v j) = 0) :
    ‖∑ i ∈ s, v i‖^2 = ∑ i ∈ s, ‖v i‖^2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),sum_inner,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi,inner_self_eq_norm_sq]
  exact fun j hj hji => h i hi j hj hji.symm

theorem mode_mass (t : Fin 7) (d : ℕ) (s : Finset ℕ) (F : ℕ → P 4)
    (hf : ∀ i ∈ s, Mode t i (F i)) :
    ‖tensor d (∑ i ∈ s, F i)‖^2 = ∑ i ∈ s, ‖tensor d (F i)‖^2 := by
  rw [map_sum]
  exact orthogonal_mass _ _ fun i hi j hj hij => (hf i hi).orthogonal (hf j hj) hij d

end
end FQHEResearch.StaticD05.Four
