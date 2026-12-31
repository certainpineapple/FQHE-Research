import FQHEResearch.JainK02Dual

/-! H1. The selected column has all pairs of Taylor powers and
derivative orders in {0,1,2}². One power at least three already
prevents this reading, even after antisymmetrisation. -/

open Equiv
namespace FQHEResearch.JainK02Test
open JainK01Rows JainK01Tensor JainK01Grade JainK01Allowed JainK01Alternant
open JainK01Witness JainK01Expansion JainK01Columns JainK02Dual JainA08Orbit
open JainK02Before (pre)

noncomputable def select : Coeffs 8 →ₗ[ℂ] ℂ :=
  (Classical.choose (dual 0)).comp (takeDegree 72)

theorem select_nine (j : Fin 9) : select (nine j) = if j = 0 then 1 else 0 := by
  have hg (x : Exp 8) (hx : nine j x ≠ 0) : ∑ i, x i = 72 :=
    Nat.add_right_cancel ((JainK02Before.pre_degree _ _ hx).trans (valid j).symm)
  rw [select,LinearMap.comp_apply,JainK02Before.fixed _ hg]
  exact Classical.choose_spec (dual 0) j

theorem perm (j : Fin 9) (σ : Perm (Index 8)) :
    JainK02Before.col (labels j ∘ σ) = character 2 σ • nine j := by
  funext x
  rw [nine,JainK02Before.col,JainK02Before.col,← Function.comp_assoc,
    slater_expansion,permute_rows,Pi.smul_apply,smul_eq_mul,slater_expansion]

theorem detected {a : Index 8 → Label} (h : select (JainK02Before.col a) ≠ 0) :
    ∃ σ : Perm (Index 8), a = labels 0 ∘ σ := by
  have ht : takeDegree 72 (JainK02Before.col a) ≠ 0 := by
    intro hz
    rw [select,LinearMap.comp_apply,hz,map_zero] at h
    contradiction
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  change (if ∑ i, x i = 72 then JainK02Before.col a x else 0) ≠ 0 at hx
  split at hx
  next he =>
    have hg : grade 2 72 a := he ▸ JainK02Before.pre_degree a x hx
    have ha : Function.Injective a := by
      intro i j hij
      by_contra hn
      exact hx (congrFun (duplicate_zero (pre ∘ a) _ hn (congrArg pre hij)) x)
    obtain ⟨j,σ,rfl⟩ := order ha hg
    by_cases hj : j = 0
    · exact ⟨σ,by rw [hj]⟩
    rw [perm,map_smul,select_nine,if_neg hj,smul_zero] at h
    contradiction
  contradiction

theorem high {a : Index 8 → Label} {i : Index 8} (hi : 3 ≤ (a i).1) :
    select (JainK02Before.col a) = 0 := by
  by_contra h
  obtain ⟨σ,rfl⟩ := detected h
  have hb (j : Index 8) : (labels 0 j).1 < 3 := by fin_cases j <;> decide
  exact (not_lt_of_ge hi) (hb (σ i))

theorem hit (σ : Perm (Index 8)) :
    select (JainK02Before.col (labels 0 ∘ σ)) = character 2 σ := by
  rw [perm,map_smul,select_nine,if_pos rfl,smul_eq_mul,mul_one]

end FQHEResearch.JainK02Test
