import FQHEResearch.LaughlinE03Grid
import FQHEResearch.LaughlinE03High
import FQHEResearch.LaughlinE03Filtration

/-! The auxiliary polynomial G and the actual square relation over Q. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
open Finset

variable {a b s m : ℕ}

def gen (R : Type*) [CommRing R] (s a : ℕ) : Polynomial (PowerSeries R) :=
  ∑ i ∈ range (a+1), monomial i (PowerSeries.X ^ weight s a i)

theorem gen_coeff (s a j : ℕ) :
    (gen R s a).coeff j = if j ≤ a then PowerSeries.X ^ weight s a j else 0 := by
  simp [gen, finset_sum_coeff, coeff_monomial, eq_comm, Nat.lt_succ_iff]

theorem gen_0 (s a : ℕ) : (gen R s a).coeff 0 = 1 := by
  simp [gen_coeff, weight_zero]

theorem gen_deg (s a : ℕ) : (gen R s a).natDegree ≤ a := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [gen_coeff, if_neg (by omega)]

theorem gen_map {S : Type*} [CommRing S] (s a : ℕ) (φ : R →+* S) :
    (gen R s a).map (PowerSeries.map φ) = gen S s a := by
  ext j : 1
  rw [coeff_map, gen_coeff, gen_coeff]
  split <;> simp

theorem gen_specialize (hs : 0 < s) (a : ℕ) :
    (gen R s a).map (PowerSeries.constantCoeff R) = 1 := by
  ext j
  rw [coeff_map, gen_coeff, coeff_one]
  by_cases h : j = 0
  · simp [h, weight_zero]
  rw [if_neg h]
  split
  · next hj =>
    have hp : 0 < weight s a j := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right
      (by omega : 1 < s+1) (by omega : a-j < a))
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hp.ne']
  · exact map_zero _

theorem full_Z (s : ℕ) : Full s (Z s) := by
  refine ⟨?_, z_top _⟩
  induction s with
  | zero => simp [Z]
  | succ s ih =>
    rw [Z]
    exact natDegree_add_le _ _ |>.trans (max_le (by simp)
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_X_le ih).trans (by omega))))

def Zq (s m : ℕ) := (Z s).map (bar s m).toRingHom

theorem full_Zq (s m : ℕ) : Full s (Zq s m) := (full_Z s).map _

theorem square_factor (hm : m+b = 2*s) :
    ∃ B : Polynomial (Q s m), Full b B ∧ Zq s m * Zq s m = X^m * B := by
  have hd : X^m ∣ Zq s m * Zq s m := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [Zq, ← Polynomial.map_mul, coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (q_mem s hi)
  obtain ⟨B,hB⟩ := hd
  have h := (full_Zq s m).square
  rw [hB, ← hm] at h
  refine ⟨B, ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_, ?_⟩,hB⟩
  · intro j hj
    rw [← coeff_X_pow_mul B m j]
    exact coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt (by omega))
  · rw [← coeff_X_pow_mul B m b, add_comm, h.lead]

theorem quotient_nontrivial (hm : m ≤ 2*s) : Nontrivial (Q s m) := by
  have h : Nontrivial (LinearMap.range (proj s m 0)) := Module.finrank_pos_iff.mp (H_pos hm 0)
  exact (LinearMap.range (proj s m 0)).subtype_injective.nontrivial

end FQHEResearch.LaughlinE03