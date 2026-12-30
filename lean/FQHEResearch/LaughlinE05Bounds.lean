import FQHEResearch.LaughlinE05Ideals
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Algebra.Rat

namespace FQHEResearch.LaughlinE05
open Finset Polynomial
noncomputable section

variable {R : Type*} [CommRing R] {h g : ℕ → R} {r ℓ a q : ℕ}

/-- Above r, every forbidden generator is a single propagated relation. -/
theorem cap (h0 : h 0 = 1) (hr : 1 ≤ r) (ha : r < a) :
    tail g (firstIndex r ℓ a) ≤ propagated h g r a (firstIndex r ℓ (a-1)) := by
  apply tail_le.mpr
  intro j hj
  have he : r * (a-1) = r * (a-1-1) + r := by
    rw [← Nat.mul_succ, show (a-1-1).succ = a-1 by omega]
  have hk : firstIndex r ℓ (a-1) ≤ j+r := by
    unfold firstIndex at *
    omega
  have hm := mem_propagated h g r a (a-1-r) hk
  rw [cap_exterior h g h0 ha] at hm
  exact (Ideal.unit_mul_mem_iff_mem _ (isUnit_one.neg.pow r)).mp hm

/-- The last occupied sector can force the next sector empty even below r. -/
theorem small {S : Type*} [CommRing S] [Algebra ℚ S] {h g : ℕ → S} (h0 : h 0 = 1) (g0 : g 0 = 1)
    (hq : q ≤ r) (hk : firstIndex r ℓ q ≤ q) :
    lower h g r ℓ (q+1) = ⊤ := by
  have hm := mem_propagated h g r (q+1) 0 hk
  rw [small_exterior h g h0 g0 hq] at hm
  apply top_unique
  apply le_sup_of_le_right
  rw [Nat.add_sub_cancel]
  exact (Ideal.eq_top_of_isUnit_mem _ hm (isUnit_one.neg.pow q |>.mul
    (by
      have hu : IsUnit (r.choose q : ℚ) := isUnit_iff_ne_zero.mpr
        (Nat.cast_ne_zero.mpr (Nat.choose_pos hq).ne')
      simpa only [map_natCast] using hu.map (algebraMap ℚ S)))).ge

theorem after_empty (h0 : h 0 = 1) (g0 : g 0 = 1) (ha : 1 ≤ a)
    (hk : firstIndex r ℓ (a-1) = 0) : lower h g r ℓ a = ⊤ := by
  apply top_unique
  apply le_sup_of_le_right
  rw [hk]
  apply ge_of_eq
  apply (Ideal.eq_top_iff_one _).mpr
  have hF := mem_propagated h g r a (a-1) (le_refl 0)
  unfold exterior at hF
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))] at hF
  · simpa [show a-1+1=a by omega, h0,g0] using hF
  · intro d _ hd
    exact if_neg (by omega)

variable {K : Type*} [CommRing K]

/-- A one-variable specialization detects the first new relation.
The coefficient test works in the full polynomial ring, so in particular
it also separates the ideals with symmetric multipliers. -/
theorem new_generator (φ : R →+* K[X]) (hh : ∀ n, φ (h n) = X^n)
    (hg : ∀ n, X^n ∣ φ (g n)) (hn : ∀ n, (φ (g n)).coeff n ≠ 0)
    {t : ℕ} (hb : t < ℓ+1-a) (hs : t+a ≤ firstIndex r ℓ (a-1)) :
    g t ∉ lower h g r ℓ a := by
  let I : Ideal R := Ideal.comap φ (Ideal.span {X^(t+1)})
  have hi : ∀ z, z ∈ I ↔ X^(t+1) ∣ φ z := fun z => by
    change φ z ∈ Ideal.span {X^(t+1)} ↔ _
    exact Ideal.mem_span_singleton
  have hl : lower h g r ℓ a ≤ I := by
    apply sup_le
    · refine tail_le.mpr fun j hj => (hi _).mpr ?_
      rw [hh]
      exact pow_dvd_pow _ (by omega)
    · apply Ideal.span_le.mpr
      rintro _ ⟨k,p,hk,rfl⟩
      apply Submodule.sum_mem
      intro d _
      split
      · apply (hi _).mpr
        rw [map_mul, map_mul, hh, mul_assoc]
        apply dvd_mul_of_dvd_right
        apply dvd_trans _ (mul_dvd_mul (dvd_refl _) (hg _))
        rw [← pow_add]
        exact pow_dvd_pow _ (by omega)
      · exact Submodule.zero_mem _
  intro hm
  exact hn t ((X_pow_dvd_iff.mp ((hi _).mp (hl hm))) t (by omega))

end
end FQHEResearch.LaughlinE05
