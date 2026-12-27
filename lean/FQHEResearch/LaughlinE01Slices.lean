import FQHEResearch.LaughlinE01Split
import FQHEResearch.LaughlinE01Window

/-! Every actual B coefficient carries Δₐ^m with a symmetric quotient. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin

variable {N a b : ℕ} {i j : Fin a}
local instance : NoZeroDivisors (P a) := finiteMvPolynomial_noZeroDivisors ℂ a

def slot (e : Layout N a b) (i : Fin a) := e.symm (.inl i)

theorem join_swap (e : Layout N a b) (x : Exp a) (y : Exp b) (i j : Fin a) :
    join e (x ∘ swap i j) y = join e x y ∘ swap (slot e i) (slot e j) := by
  funext k
  obtain ⟨l,rfl⟩ := e.symm.surjective k
  cases l with
  | inl k =>
    by_cases hi : k = i
    · subst k; simp [slot, join]
    by_cases hj : k = j
    · subst k; simp [slot, join]
    simp [slot, join, swap_apply_def, hi, hj]
  | inr k => simp [slot, join, swap_apply_def]

def slice (e : Layout N a b) (m : ℕ) (y : Exp b) :=
  coeff (idx y) (separate e (Δ N ^ m))

theorem slice_swap (e : Layout N a b) (m : ℕ) (y : Exp b) (h : i ≠ j) :
    rename (swap i j) (slice e m y) = C ((-1 : ℂ)^m) * slice e m y := by
  have hn : slot e i ≠ slot e j := by simp [slot, h]
  ext q
  obtain ⟨x, rfl⟩ := (Finsupp.equivFunOnFinite.symm : Exp a ≃ _).surjective q
  change coeff (idx x) _ = coeff (idx x) _
  rw [read_rename, slice, coeff_separate, join_swap, ← read_rename, map_pow, rename_delta,
    Perm.sign_swap hn, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_pow,
    coeff_C_mul, coeff_separate]
  rw [show ((-1 : P N)^m) = C ((-1 : ℂ)^m) by rw [map_pow, map_neg, map_one], coeff_C_mul]

theorem slice_one_dvd (e : Layout N a b) (y : Exp b) : Δ a ∣ slice e 1 y := by
  apply chargedVandermonde_dvd_of_coincidences
  intro i j h
  have he := slice_swap e 1 y h.ne
  rw [pow_one, map_neg, map_one, neg_mul, one_mul] at he
  have hc : chargedCollapse i j ∘ swap i j = chargedCollapse i j := by
    funext k
    by_cases hi : k = i
    · subst k; simp [chargedCollapse]
    by_cases hj : k = j
    · subst k; simp [chargedCollapse]
    simp [swap_apply_of_ne_of_ne hi hj]
  have h' := congrArg (rename (chargedCollapse i j) : P a →ₐ[ℂ] P a) he
  rw [rename_rename, hc, map_neg] at h'
  ext q
  rw [coeff_zero]
  have hq := congrArg (coeff q) h'
  rw [coeff_neg] at hq
  exact (mul_eq_zero.mp (by rw [two_mul, ← sub_neg_eq_add, ← hq, sub_self] :
    (2 : ℂ) * coeff q (rename (chargedCollapse i j) (slice e 1 y)) = 0)).resolve_left two_ne_zero

theorem separate_dvd (e : Layout N a b) : C (Δ a) ∣ separate e (Δ N) := by
  conv_rhs => rw [MvPolynomial.as_sum (separate e (Δ N))]
  apply Finset.dvd_sum
  intro q _
  obtain ⟨y, rfl⟩ := (Finsupp.equivFunOnFinite.symm : Exp b ≃ _).surjective q
  obtain ⟨p,hp⟩ := slice_one_dvd e y
  rw [slice, pow_one] at hp
  rw [monomial_eq, hp, map_mul, mul_assoc]
  exact dvd_mul_right _ _

theorem slice_factor (e : Layout N a b) (m : ℕ) (hm : 0 < m) (y : Exp b) :
    ∃ f : P a, Symmetric f ∧ slice e m y = Δ a ^ m * f := by
  obtain ⟨Q,hQ⟩ := separate_dvd e
  let f := coeff (idx y) (Q ^ m)
  have hf : slice e m y = Δ a ^ m * f := by
    rw [slice, separate_pow _ _ m hm, hQ, mul_pow, ← map_pow, coeff_C_mul]
  refine ⟨f, ?_, hf⟩
  intro σ
  induction σ using Perm.swap_induction_on with
  | one => exact rename_id_apply _
  | swap_mul σ i j h ih =>
    change rename (swap i j ∘ σ) f = f
    rw [← rename_rename, ih]
    have he := slice_swap e m y h
    rw [hf, map_mul, map_pow, rename_delta, Perm.sign_swap h, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, mul_pow, map_pow, map_neg, map_one, ← mul_assoc] at he
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (delta_ne a))) he

end FQHEResearch.Laughlin
