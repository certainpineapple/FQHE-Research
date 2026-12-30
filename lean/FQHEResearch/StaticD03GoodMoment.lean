import FQHEResearch.StaticD03MomentGram

/-! Only fixed monomials are present in a polar block, so the radial
Gram formula applies to all of them simultaneously at large flux. -/

namespace FQHEResearch.StaticD03.Chart
open Filter Topology
noncomputable section

theorem good_moment : Good (fun t u v => moment u v t) := by
  let flux := fun t : ℝ => ⌊1/t⌋₊
  have h : Good (fun t u v => (flux t : ℝ) * gram (flux t) u v) := by
    apply Good.scale
    · intro ι _ u
      exact Eventually.of_forall fun n => gram_nonneg _ u
    · exact Eventually.of_forall fun n => Nat.cast_nonneg _
  have hg := h.gate charge (fun _ _ => 1) (fun _ => Eventually.of_forall fun _ => one_pos.le)
  intro ι _ u
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i, (u i).z + (u i).bar ≤ 2*n+4 := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop ((u i).z + (u i).bar)] with n hn
    omega
  filter_upwards [hg ι u, hb, eventually_gt_atTop 0] with n hn hb hn' x
  have hf : flux (1/n) = n := by simp [flux]
  refine le_trans (hn x) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [moment_flux hn' (hb i) (hb j), hf]

theorem good_overlap (k h : ℕ) : Good (fun t u v => overlap u v k h t) := by
  let I := Fin (k+1) × Fin (h+1)
  have ht := good_moment.combine (I := I)
    (fun u i => exponent u k h i.1.val i.2.val)
    (fun t u i => jet u k h i.1.val i.2.val t)
  simpa only [I, Fintype.sum_prod_type, overlap, ← Fin.sum_univ_eq_sum_range] using ht

theorem good_contact (p : ℕ) : Good (fun t x y => contact p x y t) := by
  have hp : 0 < weight p 0 := by rw [weight_zero]; exact StaticD01.planeWeight_pos p
  have hn : ∀ᶠ n : ℕ in atTop, 0 ≤ weight p (1/n) :=
    ((weight_regular p).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).eventually
      (le_mem_nhds hp)
  have hg := Good.sum (fun o : StaticD01.Order p =>
    fun t u v => overlap u v o.val.1.val o.val.2.val t)
    (fun _ => good_overlap _ _)
  exact (hg.combine monomial (fun t x i => scale x i t)).scale hn

end
end FQHEResearch.StaticD03.Chart