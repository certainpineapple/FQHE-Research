import FQHEResearch.StaticD06Span
import FQHEResearch.StaticD06Bessel

/-! Full coefficient grid in one matching. Unlike (D.44), there is
no cutoff here. Normalization uses the actual relative degree. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 MvPolynomial
noncomputable section

abbrev Degrees := ℕ × ℕ
def grid (M : ℕ) : Finset Degrees :=
  ((Finset.range (M+1)) ×ˢ Finset.range (M+1)).filter fun a => a.1+a.2 ≤ M

theorem mem_grid {M : ℕ} {a : Degrees} : a ∈ grid M ↔ a.1+a.2 ≤ M := by
  simp only [grid,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

def coefficient (M : ℕ) (t : I) (f : P 4) (a : Degrees) := pairing M (basis M (t,a)) f

def expand (M : ℕ) (t : I) (x : Degrees → ℂ) :=
  ∑ a ∈ grid M, C (x a) * basis M (t,a)

theorem chart_gram {M : ℕ} {a b : Degrees} (t : I) (ha : a ∈ grid M) :
    coefficient M t (basis M (t,b)) a = if a = b then 1 else 0 := by
  obtain ⟨j,k⟩ := a
  obtain ⟨l,m⟩ := b
  have ht : j+k ≤ M := mem_grid.mp ha
  have h : pairing M (raw M (t,j,k)) (raw M (t,l,m)) =
      if (j,k) = (l,m) then (rawWeight M (t,j,k) : ℂ) else 0 := by
    conv => lhs; arg 1; rw [show M = k+j+count M (t,j,k) by unfold count; dsimp; omega]
    rw [raw,raw,pairing_ket]
    simp only [Prod.mk.injEq,rawWeight]
    split_ifs <;> first | rfl | (unfold count at *; dsimp at *; omega)
  rw [coefficient,basis,basis,pairing_left,pairing_mul,h]
  split_ifs with he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hn := Complex.ofReal_ne_zero.mpr (root_pos M (t,j,k)).ne'
    rw [← root_square,star_inv₀,Complex.star_def,Complex.conj_ofReal]
    field_simp
    ring
  · simp

theorem expand_coeff {M : ℕ} (t : I) (x : Degrees → ℂ) {a : Degrees} (ha : a ∈ grid M) :
    coefficient M t (expand M t x) a = x a := by
  rw [coefficient,expand,pairing_sum,Finset.sum_eq_single_of_mem a ha]
  · rw [pairing_mul,← coefficient,chart_gram t ha,if_pos rfl,mul_one]
  · intro b _ h
    rw [pairing_mul,← coefficient,chart_gram t ha,if_neg h.symm,mul_zero]

theorem grid_relative {M : ℕ} (t : I) {a : Degrees} (ha : a ∈ grid M) :
    Relative 4 M (basis M (t,a)) := by
  have h := mem_grid.mp ha
  have ht := ket_relative t (count M (t,a)) a.1 a.2
  rw [show a.2+a.1+count M (t,a) = M by unfold count; dsimp; omega] at ht
  exact ht.scale _

theorem expand_relative (M : ℕ) (t : I) (x : Degrees → ℂ) : Relative 4 M (expand M t x) := by
  have h (s : Finset Degrees) (hs : s ⊆ grid M) :
      Relative 4 M (∑ a ∈ s, C (x a) * basis M (t,a)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero _
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((grid_relative t (hs (Finset.mem_insert_self _ _))).scale _).add
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) hs))
  exact h _ (Finset.Subset.refl _)

end
end FQHEResearch.StaticD06
