import FQHEResearch.ChargedF05FreeBuild

/-! Remove one occupied label from a symmetric monomial. When the
power sum lands on an unoccupied site all choices give the same
orbit. The remaining terms have strictly smaller support. -/

open MvPolynomial Finset Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n : ℕ}

theorem avg_perm (F : V n) (σ : Perm (Fin n)) : average (rename σ F) = average F := by
  simp only [average,rename_rename]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => rename τ F)

theorem avg_powers (a : ℕ) (F : V n) :
    powers n a * average F = ∑ i, average (X i^a * F) := by
  have h (σ : Perm (Fin n)) : rename σ (powers n a) = powers n a := by
    simp only [powers,map_sum,map_pow,rename_X]
    exact Equiv.sum_comp σ (fun i => (X i : V n)^a)
  calc
    _ = average (powers n a * F) := by simp only [average,map_mul,h,mul_sum]
    _ = _ := by simp only [powers,average,sum_mul,map_sum]; rw [sum_comm]

theorem avg_fresh (d : Fin n →₀ ℕ) (a : ℕ) (z : ℂ) {i l : Fin n}
    (hi : i ∉ d.support) (hl : l ∉ d.support) :
    average (X i^a * monomial d z) = average (X l^a * monomial d z) := by
  rw [← avg_perm _ (swap i l),map_mul,map_pow,rename_X,swap_apply_left]
  have h : rename (swap i l) (monomial d z) = monomial d z := by
    rw [monomial_eq,Finsupp.prod,map_mul,rename_C,map_prod]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [map_pow,rename_X,swap_apply_of_ne_of_ne (fun h : j = i => hi (h ▸ hj))
      (fun h : j = l => hl (h ▸ hj))]
  rw [h]

theorem avg_split (d : Fin n →₀ ℕ) (a : ℕ) (z : ℂ) (i : Fin n) (hi : i ∉ d.support) :
    powers n a * average (monomial d z) =
      (∑ l ∈ d.support, average (X l^a * monomial d z)) +
      (((d.supportᶜ).card : ℂ) • average (X i^a * monomial d z)) := by
  rw [avg_powers,← Finset.sum_add_sum_compl d.support]
  congr 1
  rw [sum_congr rfl (fun l hl => avg_fresh d a z (mem_compl.mp hl) hi),
    sum_const,Nat.cast_smul_eq_nsmul]

theorem avg_lower (d : Fin n →₀ ℕ) (a : ℕ) (z : ℂ) (l : Fin n) :
    X l^a * monomial d z = monomial (Finsupp.single l a + d) z := by
  rw [X_pow_eq_monomial,monomial_mul,one_mul]

end FQHEResearch.OrbitalWindow.Mark
