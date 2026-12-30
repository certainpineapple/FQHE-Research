import FQHEResearch.ChargedB03Interpolation
import FQHEResearch.ChargedB03Residual

/-! B.23. At any stage of interpolation there are at least k−h
available centers, since a full center already uses two singletons. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CompactEq14 JainA02CollapseDegree

variable {k s h : ℕ}

def marks (a : Fin s → Fin k) (S : Finset (Fin s)) (i : Fin k) :=
  (S.filter fun t => a t = i).card

def partialPlace (a : Fin s → Fin k) (S : Finset (Fin s)) :
    Fin k ⊕ Fin s → Fin k ⊕ Fin s :=
  Sum.elim Sum.inl (fun t => if t ∈ S then Sum.inl (a t) else Sum.inr t)

noncomputable def place (a : Fin s → Fin k) (T : RPoly k s) : MvPolynomial (Fin k) ℂ :=
  rename (Sum.elim id a) T

theorem marks_sum (a : Fin s → Fin k) (S : Finset (Fin s)) :
    ∑ i, marks a S i = S.card := by
  simp only [marks,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem available (a : Fin s → Fin k) (S : Finset (Fin s)) (hs : S.card ≤ 2*h) :
    k ≤ (Finset.univ.filter (fun i => marks a S i < 2)).card + h := by
  have ht : 2*k ≤ 2*(Finset.univ.filter (fun i => marks a S i < 2)).card + S.card := by
    rw [← marks_sum a S,Finset.card_filter,Finset.mul_sum,← Finset.sum_add_distrib]
    conv_lhs => rw [mul_comm,← Fintype.card_fin k,← Finset.card_univ,← smul_eq_mul,
      ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  omega

theorem partial_degree (T : RPoly k s) (a : Fin s → Fin k) {S : Finset (Fin s)}
    {t : Fin s} (ht : t ∉ S) : degreeOf (Sum.inr t) (rename (partialPlace a S) T) ≤
      degreeOf (Sum.inr t) T := by
  have he : Finset.univ.filter (fun i => partialPlace a S i = Sum.inr t) =
      {Sum.inr t} := by
    ext i
    cases i with
    | inl i => simp [partialPlace]
    | inr u =>
      by_cases hu : u = t
      · simp [partialPlace,hu,ht]
      simp [partialPlace,hu,ite_eq_iff]
  apply (collapse_degree_bound _ T _ (fun i => le_refl (degreeOf i T)) _).trans
  rw [he,Finset.sum_singleton]

theorem partial_extend (a : Fin s → Fin k) {S : Finset (Fin s)} {t : Fin s} (ht : t ∉ S)
    (i : Fin k) :
    collapseAny (Sum.inl i) (Sum.inr t) ∘ partialPlace a S =
      partialPlace (Function.update a t i) (insert t S) := by
  funext x
  cases x with
  | inl j => simp [partialPlace,collapseAny]
  | inr u =>
    by_cases hu : u = t
    · simp [partialPlace,collapseAny,hu,ht]
    by_cases hm : u ∈ S <;> simp [partialPlace,collapseAny,hu,hm]

theorem marks_extend {a : Fin s → Fin k} {S : Finset (Fin s)} {t : Fin s} (ht : t ∉ S)
    (hm : ∀ j, marks a S j ≤ 2) {i : Fin k} (hi : marks a S i < 2) (j : Fin k) :
    marks (Function.update a t i) (insert t S) j ≤ 2 := by
  have he : S.filter (fun u => Function.update a t i u = j) = S.filter (fun u => a u = j) := by
    apply Finset.filter_congr
    intro u hu
    rw [Function.update_of_ne (show u ≠ t from fun e => ht (e ▸ hu))]
  unfold marks
  rw [Finset.filter_insert,he,Function.update_self]
  split
  · rename_i e
    subst j
    rw [Finset.card_insert_of_not_mem (by simp [ht])]
    exact hi
  exact hm j

end FQHEResearch.SingleHole
