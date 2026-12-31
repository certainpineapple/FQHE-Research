import FQHEResearch.StaticD04AllOrderContactRowMass

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}
def allWeightedRow (p : ℕ) (i j : Fin s)
    (u : Pattern s × (Order p × Fin 3)) : Wave s →ₗ[ℂ] P s :=
  if u.1 i=false ∧ u.1 j=false ∧ (u.2.1.val.1.val+u.2.1.val.2.val+1)%2=p%2
  then (Real.sqrt (planeWeight p/2):ℂ) •
    allJetRow i j u.2.1.val.1.val u.2.1.val.2.val u.1 u.2.2
  else 0

private theorem all_weight_norm_sq (p : ℕ) (f : P s) :
    ‖(Real.sqrt (planeWeight p/2):ℂ) • f‖^2=(planeWeight p/2)*‖f‖^2 := by
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (div_nonneg (planeWeight_pos p).le (by norm_num))]

theorem all_contact_mass {i j : Fin s} (hne : i≠j)
    (p : ℕ) (F : Wave s) :
    contact i j p F = Four.mass (fun u => allWeightedRow p i j u F) := by
  unfold contact Four.mass
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _=>?_
  change (planeWeight p/2) * (if b i=false ∧ b j=false ∧
      (o.val.1.val+o.val.2.val+1)%2=p%2 then
      actualJetEnergy i j F b o.val.1.val o.val.2.val else 0) =
    ∑ r : Fin 3, ‖allWeightedRow p i j (b,o,r) F‖^2
  by_cases h : b i=false ∧ b j=false ∧ (o.val.1.val+o.val.2.val+1)%2=p%2
  · simp only [allWeightedRow, h, true_and, if_true, LinearMap.smul_apply,all_weight_norm_sq]
    rw [← Finset.mul_sum]
    apply congrArg ((planeWeight p/2)*·)
    exact all_jet_row_mass hne _ _ F b
  · simp [h,allWeightedRow]

def allContactBilinear (p : ℕ) (i j : Fin s) (F G : Wave s) : ℝ :=
  ∑ u : Pattern s × (Order p × Fin 3), (⟪allWeightedRow p i j u F,allWeightedRow p i j u G⟫_ℂ).re

theorem all_contact_bilinear_self {i j : Fin s} (hne : i≠j)
    (p : ℕ) (F : Wave s) :
    allContactBilinear p i j F F=contact i j p F := by
  rw [all_contact_mass hne]
  unfold allContactBilinear Four.mass
  exact Finset.sum_congr rfl fun _ _ => (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem all_contact_smul {i j : Fin s} (hne : i≠j)
    (p : ℕ) (F : Wave s) (c : ℂ) :
    contact i j p (c • F)=‖c‖^2*contact i j p F := by
  rw [all_contact_mass hne,all_contact_mass hne]
  simp only [Four.mass,map_smul,norm_smul,mul_pow,Finset.mul_sum]

theorem all_contact_bilinear_bound_sq {i j : Fin s} (hne : i≠j)
    (p : ℕ) (F G : Wave s) :
    (allContactBilinear p i j F G)^2≤contact i j p F*contact i j p G := by
  rw [all_contact_mass hne,all_contact_mass hne]
  exact Four.pairing_bound _ _

end
end FQHEResearch.StaticD05
