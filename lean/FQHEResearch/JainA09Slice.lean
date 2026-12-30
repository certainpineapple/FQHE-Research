import FQHEResearch.JainA02OffsetScaling

/-! Paper I, §§26–27. The full pole coefficient map and the
common translation of a cluster preserve compatible gradings. -/

open MvPolynomial
namespace FQHEResearch.JainA09Slice
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling

variable {N : ℕ} {S T : Finset (Fin (N+1))} {o : Fin (N+1)}

noncomputable def slice (S : Finset (Fin (N+1))) (t : ℕ) : P N →ₗ[ℂ] P N where
  toFun f := (offsetScale S f).coeff t
  map_add' f g := by rw [map_add,Polynomial.coeff_add]
  map_smul' a f := by
    ext d
    simp only [scale_coeff_coeff,coeff_smul,RingHom.id_apply]
    split <;> simp

theorem coeff_slice (S : Finset (Fin (N+1))) (t : ℕ) (f : P N) (d : Fin (N+1) →₀ ℕ) :
    coeff d (slice S t f) = if subsetDegree S d = t then coeff d f else 0 :=
  scale_coeff_coeff _ _ _ _

theorem slice_support {t : ℕ} {f : P N} {d : Fin (N+1) →₀ ℕ}
    (h : coeff d (slice S t f) ≠ 0) : subsetDegree S d = t ∧ coeff d f ≠ 0 := by
  rw [coeff_slice] at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

theorem slice_ne {f : P N} {d : Fin (N+1) →₀ ℕ} (h : coeff d f ≠ 0)
    (S : Finset (Fin (N+1))) : slice S (subsetDegree S d) f ≠ 0 := by
  intro hz
  apply h
  have he := congrArg (coeff d) hz
  simpa only [coeff_slice,if_true,coeff_zero] using he

theorem scales_commute (h : ∀ i ∈ S, i ∈ T ↔ o ∈ T) (f : P N) :
    offsetScale T (centerMap S o f) = (offsetScale T f).map (centerMap S o) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [offsetScale,center_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,Polynomial.map_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,map_mul,Polynomial.map_mul,center_X]
    by_cases hi : i ∈ S
    · by_cases hio : i = o
      · subst i
        by_cases ht : o ∈ T <;> simp [offsetScale,center_X,ht]
      · by_cases ht : o ∈ T <;> simp [offsetScale,center_X,hi,hio,h i hi,ht,add_mul]
    · by_cases ht : i ∈ T <;> simp [offsetScale,center_X,hi,ht]

theorem center_slice (h : ∀ i ∈ S, i ∈ T ↔ o ∈ T) (t : ℕ) (f : P N) :
    slice T t (centerMap S o f) = centerMap S o (slice T t f) := by
  change (offsetScale T (centerMap S o f)).coeff t = _
  rw [scales_commute h,Polynomial.coeff_map]
  rfl

theorem support_center_iff (h : ∀ i ∈ S, i ∈ T ↔ o ∈ T)
    (f : P N) (B : ℕ → Prop) :
    (∀ d, coeff d (centerMap S o f) ≠ 0 → B (subsetDegree T d)) ↔
    (∀ d, coeff d f ≠ 0 → B (subsetDegree T d)) := by
  have aux (g : P N) : (∀ d, coeff d g ≠ 0 → B (subsetDegree T d)) ↔
      ∀ t, slice T t g ≠ 0 → B t := by
    constructor
    · intro hb t hn
      by_contra ht
      apply hn
      ext d
      rw [coeff_zero]
      by_contra hd
      obtain ⟨he,hg⟩ := slice_support hd
      exact ht (he ▸ hb d hg)
    · exact fun hb d hd => hb _ (slice_ne hd T)
  rw [aux,aux]
  simp only [center_slice h,ne_eq,map_eq_zero_iff _ (center_injective S o)]

theorem center_complement (S : Finset (Fin (N+1))) (o : Fin (N+1)) (f : P N) :
    centerMap Sᶜ o (centerMap S o f) = centerMap Finset.univ o f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [center_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,map_mul,center_X]
    by_cases hi : i ∈ S <;> by_cases ho : i = o <;>
      simp [center_X,hi,ho]

end FQHEResearch.JainA09Slice
