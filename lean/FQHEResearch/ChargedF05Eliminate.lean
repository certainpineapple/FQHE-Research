import FQHEResearch.ChargedF05Boundary

/-! W.F. Elimination in the ordinary row basis. The sum of the
unshifted indices strictly drops at every use of an exact row. -/

open MvPolynomial Function
namespace FQHEResearch.OrbitalWindow
open JainA05LocalRows JainA05RankStability.Exterior

variable {p n : ℕ}

theorem eliminate (p : ℕ) (b : Fin (n+1) → Label)
    (hw : (∑ i, ordinaryWeight (b i)) + (n+1) ≤ (n+1).choose 2) :
    localDet p (ordinary ∘ b) ∈ boundary n p := by
  suffices ∀ s, ∀ a : Fin (n+1) → Label, (∑ i, (a i).2) = s →
      (∑ i, ordinaryWeight (a i)) + (n+1) ≤ (n+1).choose 2 →
      localDet p (ordinary ∘ a) ∈ boundary n p from this _ b rfl hw
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a ha h
    by_cases hz : localDet p (ordinary ∘ a) = 0
    · rw [hz]; exact Submodule.zero_mem _
    have hinj := localDet_labels_injective p ordinary a hz
    have hbad : ¬∀ i, (a i).1 = true → (a i).2 ≤ 1 :=
      fun h' => not_lt_of_ge h (reduced_weight hinj h')
    push_neg at hbad
    obtain ⟨i,h₁,h₂⟩ := hbad
    let j := (a i).2-2
    have hi : a i = (true,j+2) := Prod.ext h₁ (show (a i).2 = j+2 by unfold j; omega)
    apply replace_derivative p a i j hi
    intro v hv hv'
    have hle (l : Fin (n+1)) (_ : l ∈ Finset.univ) :
        ordinaryWeight (update a i v l) ≤ ordinaryWeight (a l) := by
      by_cases hl : l = i
      · rw [hl,update_self,hi]; exact hv
      · rw [update_of_ne hl]
    have hlt : (∑ l, (update a i v l).2) < ∑ l, (a l).2 := by
      refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i,Finset.mem_univ i,?_⟩
      · by_cases hl : l = i
        · rw [hl,update_self,hi]; exact hv'.le
        · rw [update_of_ne hl]
      · rw [update_self,hi]; exact hv'
    exact ih _ (hlt.trans_eq ha) _ rfl ((Nat.add_le_add_right (Finset.sum_le_sum hle) _).trans h)

theorem grade_le_boundary (hp : 1 ≤ p) (hn : 3 ≤ n+1) :
    Ugrade n p (target p (n+1)) ≤ boundary n p := by
  rw [Ugrade_ordinary hp]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b,rfl⟩
  change homogeneousComponent _ (localDet p (ordinary ∘ b)) ∈ boundary n p
  by_cases hz : homogeneousComponent (target p (n+1)) (localDet p (ordinary ∘ b)) = 0
  · rw [hz]; exact Submodule.zero_mem _
  rw [localDet_component_eq p _ (ordinary ∘ b) (ordinaryWeight ∘ b) (fun i => ordinary_grade (b i)) hz]
  exact eliminate p b (grade_weight hp hn b hz).le

end FQHEResearch.OrbitalWindow
