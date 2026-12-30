import FQHEResearch.LaughlinE03Board
import FQHEResearch.LaughlinE03WindowWeight

/-! Expand the moment over the actual finite orbital blocks. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin MvPolynomial

variable {R : Type*} [CommRing R] {n s a b m : ℕ}

theorem moment_map (φ : ℂ →+* R) (S : Fin n → Test R) (p : Laughlin.P n) :
    moment S (MvPolynomial.map φ p) =
      ∑ d ∈ p.support, φ (coeff d p) * testWeight S d := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, map_monomial, moment_mono, testWeight]

theorem map_delta (φ : ℂ →+* R) :
    MvPolynomial.map φ (Δ n) = delta n R := by
  rw [Δ, chargedVandermonde_eq_det, delta_eq_det, RingHom.map_det]
  congr 1
  ext i j : 1
  change MvPolynomial.map φ ((X i : Laughlin.P n)^j.val) = (X i : Many n R)^j.val
  rw [map_pow, map_X]

theorem sum_repack {ι J : Type*} [Fintype J] (E : Finset ι) (f : ι → R) (e : J → ι)
    (he : Function.Injective e) (outside : ∀ i, i ∉ E → f i = 0)
    (inside : ∀ i ∈ E, f i ≠ 0 → ∃ j, e j = i) :
    ∑ i ∈ E, f i = ∑ j, f (e j) := by
  classical
  rw [← Finset.sum_image he.injOn]
  let T := Finset.univ.image e
  calc
    _ = ∑ i ∈ E ∪ T, f i := Finset.sum_subset Finset.subset_union_left fun i hi h => outside i h
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro i hi h
      by_contra hn
      obtain ⟨j,rfl⟩ := inside i ((Finset.mem_union.mp hi).resolve_right h) hn
      exact h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem window_sum {D : Finset ℤ} (hs : s+1 = a+b) (hm : m+b = 2*s)
    (hD : Covers s a D) (φ : ℂ →+* PowerSeries (Q s m)) :
    moment (window s a b m) (delta (s+1) (PowerSeries (Q s m)) ^ 3) =
      ∑ w : Board s a b D, φ (coeff (place (layout hs) w) (Δ (s+1) ^ 3)) *
        testWeight (window s a b m) (place (layout hs) w) := by
  rw [← map_delta φ, ← map_pow, moment_map]
  apply sum_repack _ _ _ (place_inj hs (layout hs))
  · intro i hi
    rw [not_mem_support_iff.mp hi, map_zero, zero_mul]
  · intro i hd hn
    obtain ⟨q,rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective i
    have hq : coeff (idx q) (Δ (s+1)^3) ≠ 0 := mem_support_iff.mp hd
    have ht := weight_join (m := m) hs (north (layout hs) q) (south (layout hs) q)
    rw [join_parts] at ht
    have hw : testWeight (window s a b m) (idx q) ≠ 0 := right_ne_zero_of_mul hn
    rw [ht] at hw
    apply place_surj hs _ hD _ hq
    · have hl : lo s m (north (layout hs) q) ≠ 0 := by
        intro h; rw [h, map_zero, zero_mul] at hw; contradiction
      intro i
      have := lo_bound _ hl i
      omega
    · have hh : hi s m (south (layout hs) q) ≠ 0 := by
        intro h; rw [h, map_zero, mul_zero] at hw; contradiction
      intro i
      have := hi_bound hm _ hh i
      omega

end FQHEResearch.LaughlinE03