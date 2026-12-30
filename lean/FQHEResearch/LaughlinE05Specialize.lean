import FQHEResearch.LaughlinE05Symmetric

namespace FQHEResearch.LaughlinE05
open PowerSeries
open FQHEResearch.LaughlinE04 (P Substitutes substitute_series)
noncomputable section

variable {a r L : ℕ}

def symHom {R : Type} [CommRing R] [Algebra ℝ R] {T : P a →ₗ[ℝ] R}
    (ht : Substitutes T) : Sym a →ₐ[ℝ] R :=
  AlgHom.ofLinearMap (T.comp (incl a).toLinearMap) ht.unit
    (fun p q => ht.mul _ _ p.property q.property)

theorem coordinate_substitution (a : ℕ) :
    ∃ f : Sym a →ₐ[ℝ] Coord ℝ, map f.toRingHom (symH a) = seriesH ℝ a := by
  obtain ⟨T,ht,hc⟩ := substitute_series (seriesE_capped ℝ a)
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_seriesE, elem_zero])
  let f := symHom ht
  have he : map f.toRingHom (symE a) = seriesE ℝ a := by
    ext1 i
    rw [coeff_map]
    change T ((incl a).toRingHom (coeff _ i (symE a))) = _
    rw [← coeff_map,map_symE,hc]
  refine ⟨f,?_⟩
  have h : seriesE ℝ a * map f.toRingHom (symH a) = 1 := by
    rw [← he,← map_mul,sym_inverse,map_one]
  calc
    _ = map f.toRingHom (symH a) * (seriesE ℝ a * seriesH ℝ a) := by
      rw [inverse_series,mul_one]
    _ = seriesH ℝ a := by rw [← mul_assoc,mul_comm _ (seriesE ℝ a),h,one_mul]

theorem top_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (H : PowerSeries R) (r L : ℕ) :
    topExterior H r L ≤ Ideal.comap f (topExterior (map f H) r L) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨k,p,hk,rfl⟩
  apply Ideal.mem_comap.mpr
  rw [map_exterior]
  exact mem_propagated _ _ _ _ _ hk

abbrev TopRing (r L : ℕ) := Sym r ⧸ topExterior (symH r) r L

def topMap (r L : ℕ) : Sym r →ₐ[ℝ] TopRing r L := Ideal.Quotient.mkₐ ℝ _

def newCondition (r L : ℕ) (i : Fin (L+1)) : TopRing r L :=
  topMap r L (symG r r (L+i.val))

theorem newCondition_independent (hr : 2 ≤ r) (L : ℕ) :
    LinearIndependent ℝ (newCondition r L) := by
  obtain ⟨f,hf⟩ := coordinate_substitution r
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm : ∑ i, c i • symG r r (L+i.val) ∈ topExterior (symH r) r L := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change topMap r L _ = 0
    rw [map_sum]
    simp only [map_smul]
    exact hc
  have he := top_map f.toRingHom (symH r) r L hm
  rw [Ideal.mem_comap,hf] at he
  change f _ ∈ _ at he
  have hv (i : Fin (L+1)) : f (symG r r (L+i.val)) = classes (seriesH ℝ r) r L i.val := by
    rw [← hf,← map_classes]
    rfl
  simp only [map_sum,map_smul,hv] at he
  exact test_sum hr c he

end
end FQHEResearch.LaughlinE05
