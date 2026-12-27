import FQHEResearch.JainA05LocalKernel
import FQHEResearch.JainA05RankStabilityClosure
import FQHEResearch.JainA05RankStabilityInternalSpan

/-! Paper I, §9, Lemma (min:closure). Among distinct ordinary rows
at most one has shifted weight zero and at most three have weight
below two. These two counts give all four cutoffs. -/

open MvPolynomial
namespace FQHEResearch.JainA05LocalOrders
open JainA02RelativeIdeal JainA02PhysicalH0 JainA02RelativeOrderExact
open JainA05LocalRows JainA05RankStability.Exterior

variable {m q p : ℕ}

private def rowIndex (b : Bool × ℕ) := if b.1 then 2*b.2 else 2*b.2+1

private theorem rowIndex_injective : Function.Injective rowIndex := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  cases a <;> cases b <;> simp [rowIndex] at h ⊢ <;> omega

private theorem low_count {b : Fin m → Bool × ℕ} (hb : Function.Injective b)
    (k : ℕ) :
    (∑ i, if ordinaryWeight (b i) < k then 1 else 0) ≤ 2*k-1 := by
  let s := Finset.univ.filter fun i => ordinaryWeight (b i) < k
  have hsub : s.image (rowIndex ∘ b) ⊆ Finset.range (2*k-1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have h := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_range,Function.comp_apply]
    unfold ordinaryWeight at h
    unfold rowIndex
    split_ifs at h ⊢ <;> omega
  have H := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (rowIndex_injective.comp hb),Finset.card_range] at H
  simpa [s] using H

theorem row_minimum {b : Fin m → Bool × ℕ} (hb : Function.Injective b) :
    m-1 + (m-3) ≤ ∑ i, ordinaryWeight (b i) := by
  have h (k : ℕ) : m - (2*k-1) ≤ ∑ i, if ordinaryWeight (b i) < k then 0 else 1 := by
    have ht := low_count hb k
    have hsum : (∑ i, if ordinaryWeight (b i) < k then 1 else 0) +
        (∑ i, if ordinaryWeight (b i) < k then 0 else 1) = m := by
      rw [← Finset.sum_add_distrib]
      simp [ite_add_ite]
    omega
  refine (Nat.add_le_add (h 1) (h 2)).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega

theorem ordinary_cutoff (hq : 1 ≤ q) (h5 : q ≤ 4)
    (b : Fin (q+1) → Bool × ℕ) (d : Fin (q+1) →₀ ℕ)
    (hd : coeff d (localDet p (ordinary ∘ b)) ≠ 0) :
    cutoff p (q+1) ≤ ∑ i, d i := by
  have hn : localDet p (ordinary ∘ b) ≠ 0 := by intro he; simp [he] at hd
  have hm := row_minimum (localDet_labels_injective p ordinary b hn)
  have H := localDet_coeff_grade p _ (ordinaryWeight ∘ b) (fun i => ordinary_grade (b i)) d hd
  simp only [Function.comp_apply] at H
  interval_cases q <;> norm_num [cutoff,Nat.choose] at H ⊢ <;> omega

theorem U_origin (hp : 1 ≤ p) (hq : 1 ≤ q) (h5 : q ≤ 4)
    {f : P q} (hf : f ∈ U q p) :
    orderAtLeast Finset.univ (cutoff p (q+1)) f := by
  intro d hd
  by_contra h
  let V := LinearMap.ker (MvPolynomial.lcoeff ℂ d)
  have hle : U q p ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    apply localDet_ordinary_span hp
    intro b
    change coeff d (localDet p (ordinary ∘ b)) = 0
    by_contra hb
    exact h (ordinary_cutoff hq h5 b d hb)
  exact hd (hle hf)

end FQHEResearch.JainA05LocalOrders
