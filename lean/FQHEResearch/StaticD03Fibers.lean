import FQHEResearch.StaticD03Hankel

/-! Combine all amplitudes of the same radial monomial before taking
the quadratic form. The bound on antiholomorphic degree comes from
keeping only the first two Landau levels. -/

namespace FQHEResearch.StaticD03.Chart
noncomputable section

variable {ι σ : Type} [Fintype ι] [DecidableEq σ]

def collect (f : ι → σ) (x : ι → ℝ) (u : σ) : ℝ :=
  ∑ i, if f i = u then x i else 0

theorem collapse (f : ι → σ) (x : ι → ℝ) (T : Finset σ)
    (hf : ∀ i, f i ∈ T) (v : σ → ℝ) :
    ∑ i, x i * v (f i) = ∑ u ∈ T, collect f x u * v u := by
  unfold collect
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := T)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (f i) (hf i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem collapse_form (f : ι → σ) (x : ι → ℝ) (T : Finset σ)
    (hf : ∀ i, f i ∈ T) (K : σ → σ → ℝ) :
    ∑ i, ∑ j, x i * K (f i) (f j) * x j =
      ∑ u ∈ T, ∑ v ∈ T, collect f x u * K u v * collect f x v := by
  have h (u : σ) : ∑ j, K u (f j) * x j =
      ∑ v ∈ T, K u v * collect f x v := by
    simp_rw [mul_comm (K u _)]
    exact collapse f x T hf _
  simp only [mul_assoc, ← Finset.mul_sum, h]
  exact collapse f x T hf (fun u => ∑ v ∈ T, K u v * collect f x v)

abbrev Mode := ℤ × Fin 3

def mode (u : Powers) : Mode :=
  ((u.z : ℤ) - u.bar, ⟨min (min u.z u.bar) 2, by omega⟩)

def gramEntry (d e : Mode) :=
  if d.1 = e.1 then mu (d.1.natAbs + d.2.val + e.2.val) else 0

theorem gaussian_entry {u v : Powers} (hu : u.bar ≤ 2) (hv : v.bar ≤ 2) :
    gaussian u v = gramEntry (mode u) (mode v) := by
  unfold gaussian gramEntry
  simp only [mode]
  split_ifs with h h'
  · have he : u.z+v.bar = ((u.z:ℤ)-u.bar).natAbs +
        min (min u.z u.bar) 2 + min (min v.z v.bar) 2 := by omega
    rw [he]
    rfl
  · omega
  · omega
  · rfl

theorem gramEntry_sum (D : Finset ℤ) (x : Mode → ℝ) :
    (∑ u ∈ D ×ˢ Finset.univ, ∑ v ∈ D ×ˢ Finset.univ, x u * gramEntry u v * x v) =
      ∑ d ∈ D, radialForm d.natAbs (x (d,0)) (x (d,1)) (x (d,2)) := by
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he (i : Fin 3) :
      (∑ e ∈ D, ∑ j : Fin 3, x (d,i) * gramEntry (d,i) (e,j) * x (e,j)) =
      ∑ j : Fin 3, x (d,i) * gramEntry (d,i) (d,j) * x (d,j) := by
    rw [Finset.sum_eq_single_of_mem d hd]
    intro e _ he
    simp [gramEntry, Ne.symm he]
  simp only [he]
  simp only [Fin.sum_univ_three, gramEntry, if_pos rfl, if_true, radialForm]
  norm_num
  ring

end
end FQHEResearch.StaticD03.Chart