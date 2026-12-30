import FQHEResearch.StaticD03ChartContact

/-! Positive kernels on every fixed finite set of orbitals for sufficiently
large flux. No uniformity in the orbital cutoff is required. -/

namespace FQHEResearch.StaticD03.Chart
open Filter Topology
noncomputable section

variable {U V : Type}

def Good (K : ℝ → U → U → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (u : ι → U), ∀ᶠ n : ℕ in atTop, ∀ x : ι → ℝ,
    0 ≤ ∑ i, ∑ j, x i * K (1/n) (u i) (u j) * x j

namespace Good

theorem pull {K : ℝ → U → U → ℝ} (h : Good K) (f : V → U) :
    Good (fun t u v => K t (f u) (f v)) :=
  fun ι _ u => h ι (f ∘ u)

theorem scale {K : ℝ → U → U → ℝ} (h : Good K) {a : ℝ → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, 0 ≤ a (1/n)) :
    Good (fun t u v => a t * K t u v) := by
  intro ι _ u
  filter_upwards [ha, h ι u] with n hn he x
  have hb := mul_nonneg hn (he x)
  simp only [Finset.mul_sum] at hb
  refine le_trans hb (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sum {I : Type} [Fintype I] (K : I → ℝ → U → U → ℝ)
    (h : ∀ i, Good (K i)) : Good (fun t u v => ∑ i, K i t u v) := by
  intro ι _ u
  filter_upwards [eventually_all.mpr (fun i => h i ι u)] with n hn x
  refine le_trans (Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i x)) (le_of_eq ?_)
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Expand a finite family of signed amplitudes on both legs. -/
theorem combine {I : Type} [Fintype I] {K : ℝ → U → U → ℝ} (h : Good K)
    (f : V → I → U) (a : ℝ → V → I → ℝ) :
    Good (fun t u v => ∑ i, ∑ j, a t u i * a t v j * K t (f u i) (f v j)) := by
  intro ι _ u
  filter_upwards [h (ι × I) (fun z : ι × I => f (u z.1) z.2)] with n hn x
  refine le_trans (hn (fun z => x z.1 * a (1/n) (u z.1) z.2)) (le_of_eq ?_)
  simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Good
end
end FQHEResearch.StaticD03.Chart