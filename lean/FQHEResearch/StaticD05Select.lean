import FQHEResearch.StaticD05Modes

/-! Polynomial spectral filters for a finite range of transverse
degrees. We use unnormalized linear maps on the polynomial ring. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

def shrink (t : Fin 7) : P 4 →ₗ[ℂ] P 4 where
  toFun := rotate (damp t (1/4))
  map_add' := map_add _
  map_smul' a x := by simp [← C_mul']

def eigen (k : ℕ) : ℂ := (((1/4 : ℝ)^k : ℝ) : ℂ)

theorem eigen_injective : Function.Injective eigen := by
  intro i j h
  exact (pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).injective (Complex.ofReal_injective h)

theorem on_mode {t : Fin 7} {k : ℕ} {f : P 4} (hf : Mode t k f) :
    shrink t f = eigen k • f := by
  rw [← C_mul']
  exact hf

theorem selector_exists (t : Fin 7) (i : ℕ) (S : Finset ℕ) (hi : i ∉ S) :
    ∃ A : P 4 →ₗ[ℂ] P 4, (∀ f, Mode t i f → A f = f) ∧
      ∀ k ∈ S, ∀ f, Mode t k f → A f = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨LinearMap.id,fun _ _ => rfl,by simp⟩
  | @insert j S hj ih =>
    simp only [Finset.mem_insert,not_or] at hi
    obtain ⟨A,hA,hz⟩ := ih hi.2
    let B := shrink t - eigen j • LinearMap.id
    have hb (k : ℕ) (f : P 4) (hf : Mode t k f) : B f = (eigen k-eigen j) • f := by
      simp [B,on_mode hf,sub_smul]
    refine ⟨(eigen i-eigen j)⁻¹ • (A.comp B),?_,?_⟩
    · intro f hf
      rw [LinearMap.smul_apply,LinearMap.comp_apply,hb i f hf,map_smul,hA f hf,
        inv_smul_smul₀ (sub_ne_zero.mpr (eigen_injective.ne hi.1))]
    · intro k hk f hf
      rw [LinearMap.smul_apply,LinearMap.comp_apply,hb k f hf,map_smul]
      rcases Finset.mem_insert.mp hk with rfl|hk
      · simp
      · rw [hz k hk f hf,smul_zero,smul_zero]

def select (t : Fin 7) (d i : ℕ) : P 4 →ₗ[ℂ] P 4 :=
  (selector_exists t i ((Finset.range (d+1)).erase i) (by simp)).choose

theorem select_mode {t : Fin 7} {d k : ℕ} {f : P 4} (i : ℕ) (hk : k ≤ d)
    (hf : Mode t k f) : select t d i f = if i = k then f else 0 := by
  have hs := (selector_exists t i ((Finset.range (d+1)).erase i)
    (by simp)).choose_spec
  split_ifs with h
  · subst k; exact hs.1 f hf
  · exact hs.2 k (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_range.mpr (by omega)⟩) f hf

end
end FQHEResearch.StaticD05.Four
