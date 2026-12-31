import FQHEResearch.JainK01Parent
import FQHEResearch.JainK01Crossing

/-! Paper II, Appendix A3. All lower total degrees follow from
the single angular test. No relative degree has been substituted
for the total pole degree in the definition of the test. -/

namespace FQHEResearch.JainK01Descent
open FQHEResearch
open JainK01Tensor JainK01Allowed JainK01Invariant JainK01Readout JainK01Parent
open JainK01Crossing JainA02PhysicalHilbert JainA02FluxBasis JainA02PhysicalRelative
open JainA06 JainA09Tensor JainA09Coefficients JainA09Pole JainA09Rule JainA09Average

variable {N k M p t : ℕ} {J : Type} [Fintype J] (e : Index N ≃ Index k ⊕ J)

theorem graded_le (k p t : ℕ) : graded k p t ≤ full k p := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,_,_,rfl⟩
  exact Submodule.subset_span ⟨a,rfl⟩

theorem pole_mem (x : H k M) :
    polynomial k M (pole Finset.univ t x) ∈ D k p t ↔
      pole Finset.univ t x ∈ localSpace k M p := by
  obtain ⟨f,rfl⟩ := (physicalEquiv k M).surjective x
  rw [pole,transport_apply,polynomial_apply,localSpace_mem]
  constructor
  · exact fun h => graded_le k p t h
  · intro h
    have he : JainA09Slice.slice Finset.univ t (poleFlux Finset.univ t f).val =
        (poleFlux Finset.univ t f).val := by
      change JainA09Slice.slice Finset.univ t (JainA09Slice.slice Finset.univ t f.val) =
        JainA09Slice.slice Finset.univ t f.val
      ext d
      simp only [JainA09Slice.coeff_slice]
      split <;> rfl
    rw [← he]
    exact slice_mem t h

variable [DecidableEq J]

theorem averaged_iff (p t : ℕ) (x : H N M) :
    averaged e p t x = 0 ↔ x ∈ accepted (cluster e) t (lifted e M p) := by
  apply twirl_pole
  intro g
  rw [LinearMap.coe_toContinuousLinearMap',rejection_zero,lifted_mem]
  simp_rw [extract_pole,pole_mem]

theorem averaged_space (hp : 1 ≤ p) (ht : 2*t ≤ (k+1)*M) (x : H N M) :
    averaged e p t x = 0 ↔
      x ∈ highRelativeSpan (cluster e) (t+1) ⊔ lifted e M p := by
  have hc : (cluster e).card = k+1 := by simp [cluster,Index]
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0 < (cluster e).card by omega)
  rw [averaged_iff,accepted_eq (lifted_invariant e hp) (by rw [hc]; exact ht) o ho]

theorem B_lower (hp : 1 ≤ p) (ht : 2*t ≤ (k+1)*M) {x : H N M}
    (hx : B k p t x = 0) (r : ℕ) (hr : r ≤ t) : B k p r x = 0 := by
  rw [B_zero] at hx ⊢
  intro S
  have h := hx S
  by_cases hs : S.card = k+1
  · rw [term,dif_pos hs,averaged_iff] at h ⊢
    have hc : (cluster (frame S hs)).card = k+1 := by simp [cluster]
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0 < (cluster (frame S hs)).card by omega)
    exact all_lower_poles (lifted_invariant _ hp) (by rw [hc]; exact ht) o ho hr h
  · rw [term,dif_neg hs]; rfl

end FQHEResearch.JainK01Descent
