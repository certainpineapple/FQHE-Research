import FQHEResearch.LaughlinE05Quotient
import FQHEResearch.LaughlinE05Testing

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
noncomputable section

variable {K : Type} [Field K] {r L : ℕ} {n : ℤ}

def testIdeal (K : Type) [Field K] (r L : ℕ) (n : ℤ) : Ideal (Coord K) where
  carrier := {x | ∀ p, Witness r L n (p * x) 0}
  zero_mem' := by intro p; rw [mul_zero]; exact Witness.zero _ _ _
  add_mem' := by
    intro x y hx hy p
    simpa only [mul_add,add_zero] using (hx p).add (hy p)
  smul_mem' := by
    intro a x hx p
    rw [smul_eq_mul,← mul_assoc]
    exact hx _

variable [CharZero K]

theorem test_relation (hr : 2 ≤ r) (i j : ℕ) :
    elem K r j * gen K r r (L+i) -
      (coeff _ j ((1-X) ^ r)) * gen K r r (L+(i+j)) ∈ testIdeal K r L n := by
  intro p
  let c : Coord K := coeff _ j ((1-X)^r)
  have hc : c = MvPolynomial.C (coeff K j ((1-X)^r)) := by
    simp [c,coeff_one_sub_pow]
  have h1 := witness_gen hr n (show L ≤ L+i by omega) (p * elem K r j)
  have h2 := witness_gen hr n (show L ≤ L+(i+j) by omega) (p*c)
  have hw : Pure 0 c := by rw [hc]; exact MvPolynomial.isWeightedHomogeneous_C _ _
  rw [part_mul (pure_elem K r j),map_mul,ones_elem,
    show n-(L+i:ℕ)-j = n-(L+(i+j):ℕ) by omega] at h1
  rw [part_mul hw,sub_zero,map_mul,show ones K r c = coeff K j ((1-X)^r) by
    rw [hc]; simp [ones]] at h2
  have h := h1.add (h2.smul (-1))
  rw [neg_one_smul,neg_one_mul,add_neg_cancel,← sub_eq_add_neg] at h
  rw [mul_sub,← mul_assoc,← mul_assoc]
  exact h

theorem exterior_le_test (hr : 2 ≤ r) :
    topExterior (seriesH K r) r L ≤ testIdeal K r L n := by
  let q := Ideal.Quotient.mk (testIdeal K r L n)
  apply exterior_of_acts (inverse_series K r)
  dsimp only
  intro i
  ext1 j
  rw [coeff_mul_C,coeff_map,coeff_seriesE,shifted,coeff_mk,
    ← map_classes,← map_classes]
  have h : q (elem K r j * gen K r r (L+i) -
      (coeff _ j ((1-X)^r)) * gen K r r (L+(i+j))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (test_relation hr i j)
  rw [map_sub,map_mul,map_mul,sub_eq_zero] at h
  simp only [coeff_one_sub_pow,map_mul,map_pow,map_neg,map_one,map_natCast] at h
  rw [coeff_one_sub_pow]
  exact h

theorem test_class (hr : 2 ≤ r) (i : ℕ) (p : Coord K) :
    Witness r L (L+i:ℕ) (p * classes (seriesH K r) r L i)
      (ones K r (part 0 p)) := by
  have h := witness_gen hr ((L+i:ℕ):ℤ) (show L ≤ L+i by omega) p
  rw [sub_self] at h
  exact h

theorem test_ne (hr : 2 ≤ r) {i : ℕ} (hi : i ≤ L) :
    classes (seriesH K r) r L i ∉ topExterior (seriesH K r) r L := by
  intro h
  have h0 := exterior_le_test (n := ((L+i:ℕ):ℤ)) hr h
  have hw := (test_class (L := L) hr i (1 : Coord K))
  have hz := hw.unique (by omega) (by omega) (h0 1)
  rw [show part 0 (1 : Coord K) = 1 from
    (MvPolynomial.isWeightedHomogeneous_one K wt).weightedHomogeneousComponent_same,map_one] at hz
  exact one_ne_zero hz

end
end FQHEResearch.LaughlinE05
