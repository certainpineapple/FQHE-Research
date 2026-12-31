import FQHEResearch.StaticD04SlotWindow

/-! Discarded occupation coefficients form an exact principal-ideal
multiple. This is the bridge from a Fischer coefficient window to
the original pair-contact congruence. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
noncomputable section

variable {s : ℕ}

theorem slot_window_tail_dvd (j : Fin s) (L : ℕ) (f : P s) :
    X j^(L+1) ∣ f-slotWindow j L f := by
  let g := f-slotWindow j L f
  change X j^(L+1) ∣ g
  rw [← support_sum_monomial_coeff g]
  apply Finset.dvd_sum
  intro m hm
  have h : L < m j := by
    by_contra! hh
    have hn := mem_support_iff.mp hm
    change coeff m (f-slotWindow j L f) ≠ 0 at hn
    rw [coeff_sub,slot_window_coeff,if_pos hh,sub_self] at hn
    exact hn rfl
  have he : Finsupp.single j (L+1) ≤ m := Finsupp.single_le_iff.mpr (by omega)
  refine ⟨monomial (m-Finsupp.single j (L+1)) (coeff m g),?_⟩
  rw [X_pow_eq_monomial,monomial_mul,one_mul,
    add_comm (Finsupp.single j (L+1)),tsub_add_cancel_of_le he]

end
end FQHEResearch.StaticD04
