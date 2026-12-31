import FQHEResearch.StaticD05ActualContactWeighted

/-! Exact energy Gram expansion of a common lift and the
Cauchy bound for its off-diagonal physical contact entries. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial Filter Topology
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

def actualContactBilinear (p : ℕ) (i j : Fin s) (F G : Wave s) : ℝ :=
  ∑ a : Pattern s × Fin 4, (⟪weightedPairRow p i j F a,weightedPairRow p i j G a⟫_ℂ).re

theorem actual_contact_bilinear_self {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) :
    actualContactBilinear p i j F F = contact i j p F := by
  rw [contact_weighted_mass hp hne]
  unfold actualContactBilinear Four.mass
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (weightedPairRow p i j F a)).symm

theorem actual_contact_bilinear_sum_left {T : Type*} (S : Finset T) (p : ℕ)
    (i j : Fin s) (F : T → Wave s) (G : Wave s) :
    actualContactBilinear p i j (∑ t ∈ S,F t) G =
      ∑ t ∈ S,actualContactBilinear p i j (F t) G := by
  unfold actualContactBilinear
  simp only [weighted_pair_row_sum,sum_inner,Complex.re_sum]
  exact Finset.sum_comm

theorem actual_contact_bilinear_sum_right {T : Type*} (S : Finset T) (p : ℕ)
    (i j : Fin s) (F : Wave s) (G : T → Wave s) :
    actualContactBilinear p i j F (∑ t ∈ S,G t) =
      ∑ t ∈ S,actualContactBilinear p i j F (G t) := by
  unfold actualContactBilinear
  simp only [weighted_pair_row_sum,inner_sum,Complex.re_sum]
  exact Finset.sum_comm

theorem actual_contact_sum_gram {T : Type*} (S : Finset T)
    {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2) (hne : i ≠ j) (F : T → Wave s) :
    contact i j p (∑ t ∈ S,F t) =
      ∑ t ∈ S,∑ u ∈ S,actualContactBilinear p i j (F t) (F u) := by
  rw [← actual_contact_bilinear_self hp hne,actual_contact_bilinear_sum_left]
  simp_rw [actual_contact_bilinear_sum_right]

theorem actual_contact_smul {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) (c : ℂ) :
    contact i j p (c • F) = ‖c‖^2*contact i j p F := by
  rw [contact_weighted_mass hp hne,contact_weighted_mass hp hne]
  simp only [Four.mass,weighted_pair_row_smul,norm_smul,mul_pow,Finset.mul_sum]

theorem actual_contact_bilinear_bound_sq {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F G : Wave s) :
    (actualContactBilinear p i j F G)^2 ≤ contact i j p F*contact i j p G := by
  rw [contact_weighted_mass hp hne,contact_weighted_mass hp hne]
  exact Four.pairing_bound _ _

theorem actual_contact_bilinear_bound {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F G : Wave s) :
    |actualContactBilinear p i j F G| ≤ Real.sqrt (contact i j p F*contact i j p G) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (mul_nonneg (contact_nonneg (p:=p) i j F) (contact_nonneg (p:=p) i j G))]
  exact actual_contact_bilinear_bound_sq hp hne F G

theorem actual_contact_bilinear_vanish_left {p : ℕ} {i j : Fin s}
    (hp : p=1 ∨ p=2) (hne : i ≠ j) (F G : ℕ → Wave s) {e : ℝ}
    (hF : Tendsto (fun n => contact i j p (F n)) atTop (𝓝 0))
    (hG : Tendsto (fun n => contact i j p (G n)) atTop (𝓝 e)) :
    Tendsto (fun n => actualContactBilinear p i j (F n) (G n)) atTop (𝓝 0) := by
  have h := (hF.mul hG).sqrt
  rw [zero_mul,Real.sqrt_zero] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_const_nhds.squeeze' h
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs]
  exact actual_contact_bilinear_bound hp hne (F n) (G n)

end
end FQHEResearch.StaticD05
