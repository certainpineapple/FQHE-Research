import FQHEResearch.JainA06Four

/-! §13. The two residual columns, up to scalar, are sums of
squared edge products. Repeated edges are permitted. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02GlobalRaise JainA02SingletRelative

abbrev Edges (n d : ℕ) := Fin d → Fin (n+1) × Fin (n+1)

variable {n d : ℕ} (E : Edges n d)

noncomputable def graphTerm (σ : Equiv.Perm (Fin (n+1))) : P n :=
  ∏ i, (X (σ (E i).1) - X (σ (E i).2))^2

noncomputable def symmetricGraph : P n :=
  ∑ σ : Equiv.Perm (Fin (n+1)), graphTerm E σ

theorem graph_peak : SymPeak (symmetricGraph E) (d*2) := by
  constructor
  · intro τ
    unfold symmetricGraph
    rw [map_sum,← Equiv.sum_comp (Equiv.mulLeft τ) (graphTerm E)]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [graphTerm,map_prod,map_pow,map_sub,rename_X]
    rfl
  · rw [symmetricGraph,globalRaise_sum]
    apply Finset.sum_eq_zero
    intro σ _
    exact globalRaise_prod_zero _ _ (fun _ _ => globalRaise_pow_zero _ (globalRaise_diff _ _) _)
  · apply IsHomogeneous.sum
    intro σ _
    simpa only [Fintype.card_fin] using diff_prod_grade (fun i => σ (E i).1)
      (fun i => σ (E i).2) 2

theorem graph_ne (hne : ∀ i, (E i).1 ≠ (E i).2) : symmetricGraph E ≠ 0 := by
  let z (i : Fin (n+1)) : ℝ := i.val
  have hi : Function.Injective z := fun i j h => Fin.ext (Nat.cast_injective (R:=ℝ) h)
  let a (σ : Equiv.Perm (Fin (n+1))) := ∏ i, (z (σ (E i).1) - z (σ (E i).2))^2
  have hp : 0 < ∑ σ, a σ := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro σ _
    apply Finset.prod_pos
    intro i _
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hi.ne (σ.injective.ne (hne i))))
  have he : eval (fun i => (z i:ℂ)) (symmetricGraph E) = ((∑ σ, a σ : ℝ):ℂ) := by
    simp [symmetricGraph,graphTerm,a]
  intro hz
  rw [hz,map_zero] at he
  exact hp.ne (by exact_mod_cast he)

def incidence (a : Fin (n+1)) :=
  ∑ i, ((if a = (E i).1 then 2 else 0) + (if a = (E i).2 then 2 else 0))

theorem graph_bound (b : ℕ) (hb : ∀ a, incidence E a ≤ b) (i : Fin (n+1)) :
    degreeOf i (symmetricGraph E) ≤ b := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro σ _
  obtain ⟨a,rfl⟩ := σ.surjective i
  apply (degreeOf_prod_le _ _ _).trans
  apply le_trans _ (hb a)
  apply Finset.sum_le_sum
  intro j _
  apply (degreeOf_pow_le _ _ _).trans
  apply le_trans (Nat.mul_le_mul_left _ (degreeOf_sub_le _ _ _))
  simp only [degreeOf_X,σ.injective.eq_iff]
  split_ifs <;> simp

def edgesFour : Edges 3 2 := ![(0,1),(2,3)]
def edgesFive : Edges 4 5 := ![(0,1),(1,2),(0,2),(3,4),(3,4)]

noncomputable def U4 := symmetricGraph edgesFour
noncomputable def U5 := symmetricGraph edgesFive

theorem U4_ne : U4 ≠ 0 := graph_ne edgesFour (by intro i; fin_cases i <;> decide)
theorem U5_ne : U5 ≠ 0 := graph_ne edgesFive (by intro i; fin_cases i <;> decide)

theorem U4_bound (i : Fin 4) : degreeOf i U4 ≤ 2 :=
  graph_bound edgesFour 2 (by intro a; fin_cases a <;> decide) i

theorem U5_bound (i : Fin 5) : degreeOf i U5 ≤ 4 :=
  graph_bound edgesFive 4 (by intro a; fin_cases a <;> decide) i

end FQHEResearch.JainA06
