import FQHEResearch.StaticD05FivePacketCross
import FQHEResearch.StaticD05FivePacketOccupied

/-! Exact relabelling of axes, oriented cross products and Fischer norm. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def fiveRelabel (σ : Equiv.Perm (Fin 5)) (A : Finset (Fin 5)) : Finset (Fin 5) :=
  A.map σ.toEmbedding

theorem five_relabel_mem (σ : Equiv.Perm (Fin 5)) (A : Finset (Fin 5)) (i : Fin 5) :
    σ i ∈ fiveRelabel σ A ↔ i ∈ A := by
  simp [fiveRelabel]

theorem five_relabel_card (σ : Equiv.Perm (Fin 5)) (A : Finset (Fin 5)) :
    (fiveRelabel σ A).card = A.card := Finset.card_map _

theorem five_relabel_inverse (σ : Equiv.Perm (Fin 5)) (A : Finset (Fin 5)) :
    fiveRelabel σ.symm (fiveRelabel σ A) = A := by
  ext i
  have h := five_relabel_mem σ.symm (fiveRelabel σ A) (σ i)
  rw [σ.symm_apply_apply,five_relabel_mem] at h
  exact h

theorem five_axis_relabel (σ : Equiv.Perm (Fin 5)) (A : Finset (Fin 5)) (i : Fin 5) :
    fiveAxis (fiveRelabel σ A) (σ i) = fiveAxis A i := by
  simp [fiveAxis,rawFiveAxis,five_relabel_mem]

theorem five_linear_relabel (σ : Equiv.Perm (Fin 5)) (A : Finset (Fin 5)) :
    rename σ (linear (fiveAxis A)) = linear (fiveAxis (fiveRelabel σ A)) := by
  calc
    _ = ∑ i : Fin 5, C (fiveAxis A i : ℂ) * X (σ i) := by
      simp [linear,map_sum,map_mul,rename_C,rename_X]
    _ = ∑ i : Fin 5, C (fiveAxis (fiveRelabel σ A) (σ i) : ℂ) * X (σ i) := by
      simp only [five_axis_relabel]
    _ = _ := Equiv.sum_comp σ (fun j => C (fiveAxis (fiveRelabel σ A) j : ℂ) * X j)

theorem five_cross_relabel (σ : Equiv.Perm (Fin 5)) (A : Finset (Fin 5)) :
    rename σ (fiveCross A) = fiveCross (fiveRelabel σ A) := by
  change rename σ (∏ e ∈ A ×ˢ Aᶜ, (X e.2-X e.1 : P 5)) =
    ∏ e ∈ (fiveRelabel σ A) ×ˢ (fiveRelabel σ A)ᶜ, (X e.2-X e.1 : P 5)
  rw [map_prod]
  apply Finset.prod_nbij' (fun e => (σ e.1,σ e.2))
    (fun e => (σ.symm e.1,σ.symm e.2))
  · intro e he
    simp only [Finset.mem_product,Finset.mem_compl] at he ⊢
    exact ⟨(five_relabel_mem σ A e.1).mpr he.1,
      fun h => he.2 ((five_relabel_mem σ A e.2).mp h)⟩
  · intro e he
    simp only [Finset.mem_product,Finset.mem_compl] at he ⊢
    have hi := five_relabel_mem σ A (σ.symm e.1)
    have hj := five_relabel_mem σ A (σ.symm e.2)
    rw [σ.apply_symm_apply] at hi hj
    exact ⟨hi.mp he.1,fun h => he.2 (hj.mpr h)⟩
  · intro e he
    simp
  · intro e he
    simp
  · intro e he
    simp [map_sub,rename_X]

private theorem fischer_mass_relabel (σ : Equiv.Perm (Fin 5)) (m : Index 5) :
    mass (Finsupp.mapDomain σ m) = mass m := by
  unfold mass
  simp only [Finsupp.mapDomain_equiv_apply]
  exact Equiv.prod_comp σ.symm (fun i => (Nat.factorial (m i) : ℝ))

theorem five_fischer_norm_relabel (σ : Equiv.Perm (Fin 5)) (f : P 5) :
    ‖rename σ f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [StaticD04.norm_eq,StaticD04.norm_eq,
    support_rename_of_injective σ.injective,
    Finset.sum_image (Finsupp.mapDomain_injective σ.injective).injOn]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [fischer_mass_relabel,coeff_rename_mapDomain _ σ.injective]

end
end FQHEResearch.StaticD05
