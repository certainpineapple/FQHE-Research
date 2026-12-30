import FQHEResearch.LaughlinE02Complement
import Mathlib.GroupTheory.Perm.Fin

/-! The cross inversions of the two complementary index sets are
precisely the cells of the Ferrers diagram. -/

open Equiv
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {N a b : ℕ} {d : ℤ}

private def cross (σ : Perm (Fin N)) (i j : Fin N) : ℤˣ :=
  if i < j then if σ i < σ j then 1 else -1 else 1

private theorem cross_first (hn : N = a+b) (q : Label a N d) (i k : Fin a) :
    cross (shuffle hn q) (first hn i) (first hn k) = 1 := by
  have he : first hn i < first hn k ↔ i < k := Iff.rfl
  simp only [cross, he, shuffle_first, (front_strict q).lt_iff_lt]
  split <;> simp_all

private theorem cross_last (hn : N = a+b) (q : Label a N d) (j l : Fin b) :
    cross (shuffle hn q) (last hn j) (last hn l) = 1 := by
  have he : last hn j < last hn l ↔ l < j := by
    simp only [last, Fin.lt_def]; omega
  simp only [cross, he, shuffle_last]
  split
  · next hl => rw [if_pos (back_strict hn q hl)]
  · rfl

private theorem cross_row (hn : N = a+b) (q : Label a N d) (i : Fin a) :
    ∏ j : Fin b, cross (shuffle hn q) (first hn i) (last hn j) = (-1 : ℤˣ)^q.val i := by
  have hle : q.val i ≤ b := by
    have := (q.property.2.2.1 i).trans (width_two a N).le
    omega
  let S := Finset.univ.filter (fun j : Fin b => j.rev.val < q.val i)
  have h : (-1 : ℤˣ)^q.val i = ∏ _j ∈ S, (-1 : ℤˣ) := by
    rw [Finset.prod_const, show S.card = q.val i from columns_card b _ hle]
  rw [h, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  have he : first hn i < last hn j := by simp only [first, last, Fin.lt_def]; omega
  rw [cross, if_pos he, shuffle_first, shuffle_last]
  have hx := cross_order hn q i j
  split at hx
  · next ht => rw [if_neg (not_lt.mpr hx.le), if_pos ht]
  · next ht => rw [if_pos hx, if_neg ht]

theorem shuffle_sign (hn : N = a+b) (q : Label a N d) :
    Perm.sign (shuffle hn q) = (-1 : ℤˣ)^d.toNat := by
  have hp (f : Fin N → ℤˣ) :
      ∏ i, f i = (∏ i, f (first hn i)) * ∏ j, f (last hn j) := by
    rw [← Equiv.prod_comp (standard hn) f, Fintype.prod_sum_type]
    simp only [standard_inl, standard_inr]
  have hz (j : Fin b) (i : Fin a) : cross (shuffle hn q) (last hn j) (first hn i) = 1 := by
    rw [cross, if_neg]
    simp only [last, first, Fin.lt_def]; omega
  have hsum : ∑ i, q.val i = d.toNat := by
    have hq := q.property.2.2.2
    rw [← Nat.cast_sum] at hq
    omega
  have he : Perm.sign (shuffle hn q) = ∏ i, ∏ j, cross (shuffle hn q) i j := by
    rw [Perm.sign_eq_prod_prod_Ioi]
    apply Finset.prod_congr rfl
    intro i _
    rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext; simp, Finset.prod_filter]
    rfl
  rw [he]
  simp only [hp, cross_first, cross_last, cross_row, hz, Finset.prod_const_one, one_mul,
    mul_one, Finset.prod_pow_eq_pow_sum, hsum]

end FQHEResearch.Laughlin.Boson
