import FQHEResearch.LaughlinE03Square
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Sort

/-! A coefficient of the square straightens any equal or consecutive
pair. We terminate with the lexicographic order on the tuple of indices. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Finset

variable {s m k : ℕ}

theorem straighten (f : P) {p r : ℕ} (hpr : p ≤ r) (hr : r ≤ p+1) (hm : p+r < m)
    (hs : ∀ i j, i < p → i+j = p+r → f * (z s i * z s j) ∈ I s m) :
    f * (z s p * z s r) ∈ I s m := by
  let t := (range (p+r+1)).filter (fun i => i = p ∨ i = r)
  let g (i : ℕ) := f * (z s i * z s (p+r-i))
  have hall : ∑ i ∈ range (p+r+1), g i ∈ I s m := by
    have h := (I s m).mul_mem_left f (q_mem s hm)
    rw [q, coeff_prod, Finset.mul_sum] at h
    exact h
  have hout : ∑ i ∈ range (p+r+1) \ t, g i ∈ I s m := by
    refine Submodule.sum_mem _ ?_
    intro i hi
    simp [t] at hi
    by_cases h : i < p
    · exact hs i _ h (by omega)
    · rw [show g i = f * (z s (p+r-i) * z s i) by unfold g; rw [mul_comm (z s i)]]
      exact hs _ _ (by omega) (by omega)
  rw [← sum_sdiff (filter_subset _ _ : t ⊆ range (p+r+1)),
    (I s m).add_mem_iff_right hout] at hall
  have he : ∑ i ∈ t, g i = ∑ _i ∈ t, f * (z s p * z s r) := by
    refine sum_congr rfl ?_
    intro i hi
    rcases (mem_filter.mp hi).2 with rfl|rfl
    · simp [g]
    · simp [g, mul_comm]
  have ht : 0 < t.card := card_pos.mpr ⟨p, by simp [t]; omega⟩
  rw [he, sum_const, nsmul_eq_mul, (I s m).unit_mul_mem_iff_mem (cast_unit ht)] at hall
  exact hall

def Earlier (u v : Fin k → ℕ) := toLex u < toLex v

theorem earlier_wf (k : ℕ) : WellFounded (Earlier (k := k)) :=
  InvImage.wf toLex wellFounded_lt

theorem replace_pair (u : Fin k → ℕ) {i j : Fin k} (hij : i < j)
    (p r : ℕ) (hp : p < u i) (he : p+r = u i + u j) :
    ∃ v, Earlier v u ∧ ∑ l, v l = ∑ l, u l ∧
      ∏ l, z s (v l) = (∏ l ∈ (univ.erase i).erase j, z s (u l)) * (z s p * z s r) := by
  let v (l : Fin k) := if l = i then p else if l = j then r else u l
  have hv (l) (hl : l ∈ (univ.erase i).erase j) : v l = u l := by
    simp at hl
    simp [v, hl]
  have hj : j ∈ univ.erase i := by simp [hij.ne']
  have hvi : v i = p := by simp [v]
  have hvj : v j = r := by simp [v,hij.ne']
  refine ⟨v, ⟨i,fun l hl => by simp [v,hl.ne,(hl.trans hij).ne],show v i < u i by rw [hvi]; exact hp⟩,?_,?_⟩
  · rw [← sum_erase_add _ v (mem_univ i), ← sum_erase_add _ v hj, hvi, hvj,
      sum_congr rfl hv, ← sum_erase_add _ u (mem_univ i), ← sum_erase_add _ u hj]
    rw [add_assoc, add_assoc, add_comm r, he, add_comm (u i)]
  · rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ hj, hvi, hvj,
      prod_congr rfl (fun l hl => congrArg (z s) (hv l hl)), mul_assoc, mul_comm (z s r)]

end FQHEResearch.LaughlinE03