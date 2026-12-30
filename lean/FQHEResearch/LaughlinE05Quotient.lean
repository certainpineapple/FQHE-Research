import FQHEResearch.LaughlinE05Truncation
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace FQHEResearch.LaughlinE05
open PowerSeries
open FQHEResearch.LaughlinE04 (Capped)
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {E H : PowerSeries R} {r L : ℕ}

def topExterior (H : PowerSeries R) (r L : ℕ) : Ideal R :=
  propagated (fun j => coeff R j H) (fun j => coeff R j (H^r)) r r (L+r)

theorem map_exterior (f : R →+* S) (H : PowerSeries R) (r a k p : ℕ) :
    f (exterior (fun j => coeff R j H) (fun j => coeff R j (H^r)) r a k p) =
    exterior (fun j => coeff S j (map f H)) (fun j => coeff S j ((map f H)^r)) r a k p := by
  simp only [exterior,map_sum,← map_pow,coeff_map]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem map_classes (f : R →+* S) (H : PowerSeries R) (r L i : ℕ) :
    f (classes H r L i) = classes (map f H) r L i := by
  rw [classes,classes,← map_pow,coeff_map]

theorem map_exterior_zero {I : Ideal R} (h : topExterior H r L ≤ I)
    {k : ℕ} (hk : L+r ≤ k) (p : ℕ) :
    let q := Ideal.Quotient.mk I
    exterior (fun j => coeff _ j (map q H)) (fun j => coeff _ j ((map q H)^r)) r r k p = 0 := by
  dsimp only
  rw [← map_exterior]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h (mem_propagated _ _ _ _ _ hk))

theorem quotient_acts {I : Ideal R} (h : topExterior H r L ≤ I)
    (he : E*H = 1) (h0 : coeff R 0 H = 1) :
    let q := Ideal.Quotient.mk I
    Acts (map q H) ((mk 1)^r) (classes (map q H) r L) := by
  let q := Ideal.Quotient.mk I
  dsimp only
  unfold classes
  exact top_acts (map q H) (map q E) (fun j => coeff _ j ((map q H)^r)) r L
    (by rw [← map_mul,he,map_one]) (by rw [coeff_map,h0,map_one])
    (fun _ p hk => map_exterior_zero h hk p)

theorem exterior_of_acts {I : Ideal R} (he : E*H = 1)
    (ha : let q := Ideal.Quotient.mk I
          Acts (map q E) ((1-X)^r) (classes (map q H) r L)) :
    topExterior H r L ≤ I := by
  let q := Ideal.Quotient.mk I
  apply Ideal.span_le.mpr
  rintro _ ⟨k,p,hk,rfl⟩
  obtain ⟨i,hi⟩ : ∃ i, k = L+i+r := ⟨k-(L+r),by omega⟩
  subst k
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  rw [map_exterior]
  apply (isUnit_one.neg.pow r).mul_right_eq_zero.mp
  rw [finite_relation]
  have h : map q E * map q H = 1 := by rw [← map_mul,he,map_one]
  have ht : map q H * shifted ((1-X)^r) (classes (map q H) r L) i =
      C _ (classes (map q H) r L i) := by
    rw [← ha i,← mul_assoc,mul_comm (map q H),h,one_mul]
  unfold classes at ht
  rw [ht,coeff_succ_C]

theorem truncation_le [Algebra ℚ R] (hr : 2 ≤ r) (hc : Capped E r)
    (he : E*H = 1) (h0 : coeff R 0 H = 1) :
    tail (fun j => coeff R j H) (L+(r-1)*(r-1)) ≤ topExterior H r L := by
  let I := topExterior H r L
  let q := Ideal.Quotient.mk I
  apply tail_le.mpr
  intro j hj
  change coeff R j H ∈ I
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  rw [← coeff_map]
  exact truncation_zero hr (E := map q E) (H := map q H)
    (fun i hi => by rw [coeff_map,hc i hi,map_zero])
    (by rw [← map_mul,he,map_one]) (by rw [coeff_map,h0,map_one])
    (fun _ p hk => map_exterior_zero (le_refl I) hk p) j hj

end
end FQHEResearch.LaughlinE05
