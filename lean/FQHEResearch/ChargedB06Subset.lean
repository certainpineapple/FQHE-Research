import FQHEResearch.ChargedB06SmallDegree
import FQHEResearch.ChargedB06Homogeneous
import FQHEResearch.ChargedB06Specialize

/-! B.29 needs lower bounds on all subset sums in the monomial
support, including proper six- and seven-particle subclusters. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06.Radial
open JainA02RelativeIdeal JainA05LocalKernel JainA02OffsetScaling JainA02HighestWeightDegree

variable {m n : ℕ} {S : Finset (Fin (n+1))}

private theorem embed (hS : S.card = m+1) :
    ∃ e : Fin (m+1) ↪ Fin (n+1), ∀ i, i ∈ S ↔ i ∈ Set.range e := by
  let u : Fin (m+1) ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  refine ⟨u.toEmbedding.trans (Function.Embedding.subtype _), fun i => ⟨?_,?_⟩⟩
  · intro hi
    exact ⟨u.symm ⟨i,hi⟩, congrArg Subtype.val (u.apply_symm_apply _)⟩
  · rintro ⟨j,rfl⟩
    exact (u j).property

theorem select_scale (e : Fin (m+1) ↪ Fin (n+1)) (he : ∀ i, i ∈ S ↔ i ∈ Set.range e)
    (z : Fin (n+1) → ℂ) (v : P n) :
    scale (select e z v) = (offsetScale S v).map (select e z) := by
  induction v using MvPolynomial.induction_on with
  | C c => simp [offsetScale, select_C, scale_C]
  | add a b ha hb => simp [ha,hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha, map_mul (offsetScale _), Polynomial.map_mul]
    by_cases hi : i ∈ Set.range e
    · have hs := (he i).mpr hi
      obtain ⟨j,rfl⟩ := hi
      simp [offsetScale, hs, select_in, scale_X]
    · simp [offsetScale, mt (he i).mp hi, select_out _ _ hi, scale_C]

theorem subset_floor (hn : n+1 ≤ 8) {v : P n} (hv : Residual v)
    (a : Fin (n+1) →₀ ℕ) (ha : coeff a v ≠ 0) (hs : S.Nonempty) :
    lower S.card ≤ subsetDegree S a := by
  let d := subsetDegree S a
  have hne : (offsetScale S v).coeff d ≠ 0 := by
    intro hz
    have he := scale_coeff_coeff S v d a
    rw [hz, coeff_zero, if_pos rfl] at he
    exact ha he.symm
  obtain ⟨z,hz⟩ := not_forall.mp (mt (chargedMv_eval_zero _) hne)
  have hc := Finset.card_le_univ S
  rw [Fintype.card_fin] at hc
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hs).ne'
  obtain ⟨e,he⟩ := embed hm
  have h : (scale (select e z v)).coeff d ≠ 0 := by
    rw [select_scale e he, Polynomial.coeff_map]
    intro h0
    exact hz (by rw [← select_eval e, h0, map_zero])
  rw [hm]
  exact (small_degree (by omega) _ (part_residual (select_residual e z hv) d) h).trans_eq
    (height_part _ d h)

end FQHEResearch.ChargedB06.Radial
