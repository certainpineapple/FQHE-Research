import FQHEResearch.LaughlinE05OrderedTriple

namespace FQHEResearch.LaughlinE05
open Finset Module
noncomputable section

def tripleIndex (L : ℕ) (i : Fin (L-5+1)) : ℕ :=
  3*L - ((L-5)+i.val+3)

theorem tripleIndex_bounds (hL : 5 ≤ L) (i : Fin (L-5+1)) :
    L+7 ≤ tripleIndex L i ∧ tripleIndex L i ≤ 2*(L+1) ∧
      ((L-5)+i.val+3) + tripleIndex L i = 3*L := by
  unfold tripleIndex
  have := i.isLt
  omega

theorem tripleClass_eq (hL : 5 ≤ L) (i : Fin (L-5+1)) :
    conditionClass 3 L (symG 3 3 ((L-5)+i.val)) =
      (-3:ℝ) • (consequences 3 L 3).mkQ (tripleOp L (tripleIndex L i)) := by
  have he : theta 3 L (symG 3 3 ((L-5)+i.val)) =
      (-3:ℝ) • tripleOp L (tripleIndex L i) := by
    apply LinearMap.ext
    intro x
    rw [theta_triple L _ _ (tripleIndex_bounds hL i).2.2 x]
    rfl
  rw [conditionClass,LinearMap.comp_apply,he,map_smul]

theorem tripleOp_independent (hL : 5 ≤ L) :
    LinearIndependent ℝ (fun i : Fin (L-5+1) =>
      (consequences 3 L 3).mkQ (tripleOp L (tripleIndex L i))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have ht := top_independent_mod_old (r := 3) (B := L) (L := L-5)
    (by omega) (by omega : L+1 = (L-5)+3*(3-1))
  rw [Fintype.linearIndependent_iff] at ht
  apply ht c _ i
  simp only [tripleClass_eq hL,map_smul] 
  simp_rw [smul_comm (c _) (-3:ℝ)]
  rw [← Finset.smul_sum,hc,smul_zero]

end
end FQHEResearch.LaughlinE05
