import FQHEResearch.StaticD04AllOrderContactRows

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}
private theorem pair_root_norm_sq (f : P s) :
    ‖(pairRoot:ℂ) • f‖^2=(1/2:ℝ)*‖f‖^2 := by
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,pair_root_sq]

theorem all_jet_row_mass {i j : Fin s} (hne : i≠j)
    (a c : ℕ) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b a c = ∑ r : Fin 3, ‖allJetRow i j a c b r F‖^2 := by
  by_cases h0 : c=0
  · subst c
    rw [all_pair_hol_energy hne]
    simp [all_jet_row_apply,Fin.sum_univ_succ]
    <;> simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,pair_root_sq]
    <;> ring
  by_cases h1 : c=1
  · subst c
    rw [all_pair_anti_energy hne]
    norm_num [all_jet_row_apply,Fin.sum_univ_succ]
  by_cases h2 : c=2
  · subst c
    rw [all_pair_double_anti_energy hne]
    norm_num [all_jet_row_apply,Fin.sum_univ_succ]
  rw [all_pair_high_anti_energy i j a c (by omega) F b]
  simp [all_jet_row_apply,h0,h1,h2]


end
end FQHEResearch.StaticD05
