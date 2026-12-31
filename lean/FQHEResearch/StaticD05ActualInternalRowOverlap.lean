import FQHEResearch.StaticD05ActualRowGrade
import FQHEResearch.StaticD05ActualContactGram
import FQHEResearch.StaticD04Overlap

/-! Common orthonormal pair-chart transformation preserves overlap
of two separation axes. The old occupied overlap bound therefore
applies to the actual internal contact rows. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

private theorem linear_inner_dot (u v : Axis s) :
    ⟪linear u,linear v⟫_ℂ = (dot u v:ℂ) := by
  have h := inner_linear u (1:P s) (linear v)
  rw [mul_one,lower_linear] at h
  rw [h]
  change ⟪monomial 0 (1:ℂ),C (dot u v:ℂ)⟫_ℂ = _
  rw [inner_monomial]
  simp [mass]

theorem pair_axis_image_dot_cross {i j : Fin s} (hne : i ≠ j) (u v : Axis s) :
    dot (pairAxisImage i j u) (pairAxisImage i j v) = dot u v := by
  have h := fischer_inner_orthRotate (pairFrame i j) (pair_frame_orthonormal hne)
    (linear u) (linear v)
  change ⟪pairChart i j (linear u),pairChart i j (linear v)⟫_ℂ = _ at h
  rw [pair_chart_linear,pair_chart_linear,linear_inner_dot,linear_inner_dot] at h
  exact Complex.ofReal_injective h

end
end FQHEResearch.StaticD04

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04 InnerProductSpace ComplexConjugate
noncomputable section

variable {s : ℕ}

theorem actual_scaled_inner_bound {f g : P s} {ε : ℝ}
    (h : ‖⟪f,g⟫_ℂ‖ ≤ ε*(‖f‖*‖g‖)) (a b : ℂ) :
    ‖⟪a • f,b • g⟫_ℂ‖ ≤ ε*(‖a • f‖*‖b • g‖) := by
  rw [inner_smul_left,inner_smul_right]
  simp only [norm_mul,starRingEnd_apply,norm_star,norm_smul]
  calc
    _ = (‖a‖*‖b‖)*‖⟪f,g⟫_ℂ‖ := by ring
    _ ≤ (‖a‖*‖b‖)*(ε*(‖f‖*‖g‖)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem normalized_axis_overlap {u v : Axis s} {f g : P s} {t D n : ℕ} {ρ : ℝ}
    (hu : dot u u=1) (hv : dot v v=1)
    (hf : f.IsHomogeneous t) (hg : g.IsHomogeneous t)
    (hf₀ : lower u f=0) (hg₀ : lower v g=0)
    (hρ : |dot u v|≤ρ) (ht : t≤D) (hn : D≤n) :
    ‖⟪normalizedAxisPower u n*f,normalizedAxisPower v n*g⟫_ℂ‖ ≤
      eta ρ D n*(‖normalizedAxisPower u n*f‖*‖normalizedAxisPower v n*g‖) := by
  let c : ℂ := ((Real.sqrt (n.factorial:ℝ))⁻¹:ℝ)
  have he (w : Axis s) (x : P s) :
      normalizedAxisPower w n*x = c • (linear w^n*x) := by
    simp only [normalizedAxisPower,mul_assoc,C_mul',c,smul_mul_assoc]
  rw [he,he]
  exact actual_scaled_inner_bound (overlap hu hv hf hg hf₀ hg₀ hρ ht hn) c c

theorem actual_internal_row_overlap {p M n : ℕ} {i j : Fin s}
    (hp : p=1 ∨ p=2) (hne : i ≠ j) (hn : M+s+2 ≤ n)
    {u v : Axis s} (hu : dot u u=1) (hv : dot v v=1)
    (huint : u i=u j) (hvint : v i=v j) (hρ : |dot u v|≤(2/3:ℝ))
    {f g : P s} {F G : Wave s} (hF : F∈Lifts M f) (hG : G∈Lifts M g)
    (hF₀ : ∀ b, lower u (F b)=0) (hG₀ : ∀ b, lower v (G b)=0)
    (b : Pattern s) (hi : b i=false) (hj : b j=false) (r : Fin 4) :
    ‖⟪actualPairRow p i j (factorWave (normalizedAxisPower u n) F) b r,
      actualPairRow p i j (factorWave (normalizedAxisPower v n) G) b r⟫_ℂ‖ ≤
      eta (2/3:ℝ) (M+s+2) n *
        (‖actualPairRow p i j (factorWave (normalizedAxisPower u n) F) b r‖ *
         ‖actualPairRow p i j (factorWave (normalizedAxisPower v n) G) b r‖) := by
  simp only [actual_internal_row_factor hne huint p n F,
    actual_internal_row_factor hne hvint p n G]
  exact normalized_axis_overlap
    ((pair_axis_image_dot hne u).trans hu) ((pair_axis_image_dot hne v).trans hv)
    (actual_pair_row_grade hp hne hF b hi hj r) (actual_pair_row_grade hp hne hG b hi hj r)
    (actual_internal_row_vacuum hne huint p F hF₀ b r)
    (actual_internal_row_vacuum hne hvint p G hG₀ b r)
    (by rwa [pair_axis_image_dot_cross hne])
    (actual_pair_row_degree_le p M b r) hn

end
end FQHEResearch.StaticD05
