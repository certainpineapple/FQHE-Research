import FQHEResearch.LaughlinE05Samples
import FQHEResearch.LaughlinE04Polar
import FQHEResearch.LaughlinE05Duality

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04
open MvPolynomial Finset
noncomputable section

variable {a b m r L M u d S : ℕ}

def orbitalSpan (a b m L M S : ℕ) :=
  Submodule.span ℝ (Set.range (orbital a b m L M S).col)

theorem orbitalSpan_eq_spectral (a b m L M d : ℕ) :
    orbitalSpan a b m L M (m*a.choose 2+d) =
      Submodule.span ℝ (Set.range (spectral a b m L M d (m*(a+b-1))).col) := by
  rw [← schmidt_expansion,orbitalSpan]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨J,rfl⟩
    by_cases h : ∑ i, J.val i = m*b.choose 2+d
    · exact Submodule.subset_span ⟨⟨J.val,J.property.1,J.property.2,h⟩,rfl⟩
    have hz : (orbital a b m L M (m*a.choose 2+d)).col J = 0 := by
      funext I
      let T : Occupation b M (∑ i, J.val i) := ⟨J.val,J.property.1,J.property.2,rfl⟩
      exact schmidt_forbidden (m := m) (flux := m*(a+b-1)) (fun k => by omega) I T
    rw [hz]
    exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨J,rfl⟩
    exact Submodule.subset_span ⟨⟨J.val,J.property.1,J.property.2.1⟩,rfl⟩

theorem orbitalSpan_packets (h : Polar a b m r L M) (ha : 0 < a) (d : ℕ) :
    orbitalSpan a b m L M (m*a.choose 2+d) =
      (packet a m L d).map (slater a m L d (m*(a+b-1))) := by
  rw [orbitalSpan_eq_spectral]
  by_cases hw : r*(a-1) ≤ L
  · exact spectral_span h ha (Nat.sub_add_cancel hw).symm (by have := h.flux; omega)
  rw [spectral_zero h ha (by omega)]
  have h0 : readout a m L 1 = 0 := by
    have he := relation_vanish (p := (1 : Sym a)) (L := L) ha h.odd
    apply he
    rw [← symG_zero a r]
    exact mem_tail _ (by unfold firstIndex; omega)
  have hz (x : P a) : readout a m L x = 0 := by
    rw [← one_mul x,map_mul,h0,zero_mul]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.zero_mem _
  · rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
    simp [hz]

end
end FQHEResearch.LaughlinE05
