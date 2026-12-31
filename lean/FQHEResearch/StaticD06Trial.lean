import FQHEResearch.StaticD06Pair

/-! Independent-pair lower bound and the product trial upper bound (D.45). -/

namespace FQHEResearch.StaticD06
open StaticD03
noncomputable section

def bare : Amplitude := ![1,0,0]

theorem fact_pos (j : ℕ) : (0:ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem bare_mass (j : ℕ) : mass (w j) bare = (j.factorial : ℝ) := by
  simp [mass, w, weight, metric, bare, Fin.sum_univ_succ]

theorem bare_energy (p j : ℕ) : single p j bare = (2:ℝ)^j := by
  rw [single_eq]
  simp [bare]

theorem w_zero (j : ℕ) : w j 0 = (j.factorial : ℝ) := by
  simp [w, weight, metric]

theorem single_nonneg (p j : ℕ) : 0 ≤ minimum (single p j) oneLow :=
  le_minimum (S := oneLow) ⟨bare,rfl⟩ fun x _ => (single_form p j).nonneg x

theorem e_nonneg (p j : ℕ) : 0 ≤ e p j :=
  div_nonneg (single_nonneg p j) (fact_pos j).le

theorem independent (p j k : ℕ) (x : ProductAmplitude) (hx : x ∈ twoLow) :
    (k.factorial : ℝ) * minimum (single p j) oneLow +
    (j.factorial : ℝ) * minimum (single p k) oneLow ≤ coupled p j k x := by
  have hb (a b : ℕ) (y : I → Amplitude) (hy : y 0 ∈ oneLow) :
      (b.factorial : ℝ) * minimum (single p a) oneLow ≤ ∑ i, w b i * single p a (y i) := by
    rw [← w_zero]
    refine le_trans (mul_le_mul_of_nonneg_left
      (minimum_le (fun z _ => (single_form p a).nonneg z) hy) (w_pos _ _).le) ?_
    exact Finset.single_le_sum (f := fun i => w b i * single p a (y i))
      (fun i _ => mul_nonneg (w_pos _ _).le ((single_form p a).nonneg _)) (Finset.mem_univ _)
  exact add_le_add (hb j k (fun l i => x i l) hx) (hb k j x hx)

theorem excess_nonneg (p j k : ℕ) : 0 ≤ excess p j k := by
  have h := le_minimum ⟨tensor bare bare, show tensor bare bare ∈ twoLow from one_mul _⟩
    (independent p j k)
  rw [excess, sub_nonneg, le_sub_iff_add_le, together, e, e]
  apply (le_div_iff₀ (mul_pos (fact_pos j) (fact_pos k))).mpr
  refine le_trans (le_of_eq ?_) h
  have hj := (fact_pos j).ne'
  have hk := (fact_pos k).ne'
  field_simp
  ring

theorem trial_bound (p j k : ℕ) (y : Amplitude) (hy : y ∈ oneLow)
    (hm : minimum (single p j) oneLow = single p j y)
    (hb : mass (w j) y ≤ 7 * (j.factorial : ℝ)) :
    excess p j k ≤ 7 * (2:ℝ)^k / k.factorial := by
  have hx : tensor y bare ∈ twoLow := by
    change y 0 * (1:ℝ) = 1
    rw [mul_one]
    exact hy
  have h := minimum_le (fun z _ => (coupled_form p j k).nonneg z) hx
  rw [coupled, joint_tensor (single_form p j) (single_form p k), bare_mass,
    bare_energy, ← hm] at h
  have h' := h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 2^k by positivity)))
  refine le_trans (sub_le_self _ (e_nonneg p k)) ?_
  rw [sub_le_iff_le_add, together, e]
  apply (div_le_iff₀ (mul_pos (fact_pos j) (fact_pos k))).mpr
  refine le_trans h' (le_of_eq ?_)
  have hj := (fact_pos j).ne'
  have hk := (fact_pos k).ne'
  field_simp
  ring

end
end FQHEResearch.StaticD06
