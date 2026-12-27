import FQHEResearch.LaughlinE04Space
import FQHEResearch.LaughlinE04Lower

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial
variable {n u d : ℕ}

theorem elementary_coeff (n j : ℕ) :
    PowerSeries.coeff (P n) j (elementary X) = (-1)^j * elem n j := by
  have hf (i : Fin n) : forward (X i : P n) =
      1 + PowerSeries.C (P n) (-X i) * PowerSeries.X := by
    rw [forward, map_neg]
    ring
  unfold elementary elem esymm
  simp_rw [hf]
  rw [prod_one_add, map_sum, mul_sum]
  have h (t : Finset (Fin n)) :
      PowerSeries.coeff (P n) j (∏ i ∈ t, PowerSeries.C (P n) (-X i) * PowerSeries.X) =
      if j = t.card then (-1)^j * ∏ i ∈ t, X i else 0 := by
    rw [prod_mul_distrib, prod_const, ← map_prod, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with ht
    · rw [ht, prod_neg]
    · rfl
  simp_rw [h]
  rw [← sum_filter]
  have he : (univ : Finset (Fin n)).powerset.filter (fun t => j = t.card) =
      powersetCard j univ := by ext; simp [eq_comm]
  rw [he]

theorem elem_expansion (n j : ℕ) :
    (-1)^j * elem n j = moment (-1) j (ps n) := by
  have hh := elementary_expansion (X : Fin n → P n) 1 j
  simpa only [pow_one, Nat.cast_one, elementary_coeff, ps] using hh

lemma elem_mem (n j : ℕ) : elem n j ∈ space n j := by
  have h : moment (-1) j (ps n) ∈ space n j := moment_mem _ (fun w hw => ps_mem n w hw)
  rw [← elem_expansion] at h
  have he : (-1 : ℝ)^j • elem n j ∈ space n j := by
    simpa [Algebra.smul_def] using h
  exact (Submodule.smul_mem_iff _ (by simp : (-1 : ℝ)^j ≠ 0)).mp he

lemma eRow_mem (t : Rect n u d) : eRow t ∈ space n d := by
  have h := space_prod univ (fun j : Fin n => elem n (j.val + 1) ^ columns t j)
    (fun j => (j.val + 1) * columns t j) (fun _ _ => space_pow (elem_mem _ _) _)
  rwa [column_weight] at h

lemma g_mem (n r j : ℕ) : g n r j ∈ space n j := by
  rw [g, complete_expansion]
  exact moment_mem _ (fun w hw => ps_mem n w hw)

lemma gRow_mem {r : ℕ} (t : Rect n u d) : gRow n r (rows t) ∈ space n d := by
  have h := space_prod univ (fun j => g n r (rows t j)) (rows t)
    (fun _ _ => g_mem _ _ _)
  rw [show ∑ i, rows t i = d from t.property.2.2] at h
  exact h

end FQHEResearch.LaughlinE04
