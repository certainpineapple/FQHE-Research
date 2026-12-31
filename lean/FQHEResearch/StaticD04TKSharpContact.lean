import FQHEResearch.StaticD04TKPatternSharp
import FQHEResearch.StaticD05ActualRowUniform

/-! Exact spectator-bit bijection and original D.2 sharp p=2
contact bound. Every physical pattern is used exactly once. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

abbrev TKBase (i j : Fin s) := {b : Pattern s // b i=false ∧ b j=false}

def tkPatternSplit {i j : Fin s} (hne : i≠j) :
    Pattern s ≃ TKBase i j × (Bool × Bool) where
  toFun b := (⟨setPair i j b false false,by simp [setPair,hne]⟩,(b i,b j))
  invFun z := setPair i j z.1.val z.2.1 z.2.2
  left_inv b := by
    funext k
    by_cases hi : k=i <;> by_cases hj : k=j <;>
      simp_all [setPair,Function.update_apply]
  right_inv z := by
    rcases z with ⟨⟨b,hb⟩,a,c⟩
    apply Prod.ext
    · apply Subtype.ext
      funext k
      by_cases hi : k=i <;> by_cases hj : k=j <;>
        simp_all [setPair,Function.update_apply,hb.1,hb.2]
    · simp [setPair,hne]

theorem tk_pattern_sum {i j : Fin s} (hne : i≠j) (Q : Pattern s → ℝ) :
    (∑ b : TKBase i j,(Q (setPair i j b.val false false)+
       Q (setPair i j b.val false true)+Q (setPair i j b.val true false)+
       Q (setPair i j b.val true true))) = ∑ b : Pattern s,Q b := by
  rw [← Equiv.sum_comp (tkPatternSplit hne).symm Q,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _=>?_
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,tkPatternSplit,Equiv.symm_apply_apply,
    Equiv.coe_fn_symm_mk]
  ring

theorem tk_contact_sum {i j : Fin s} (hne : i≠j) (F : Wave s) :
    contact i j 2 F = (1/2:ℝ)*∑ b : TKBase i j,
      (actualJetEnergy i j F b.val 1 0+actualJetEnergy i j F b.val 0 1) := by
  unfold contact
  have H (b : Pattern s) :
      (∑ o : Order 2,
        if b i=false ∧ b j=false ∧ (o.val.1.val+o.val.2.val+1)%2=2%2 then
          actualJetEnergy i j F b o.val.1.val o.val.2.val else 0)=
      if b i=false ∧ b j=false then
        actualJetEnergy i j F b 1 0+actualJetEnergy i j F b 0 1 else 0 := by
    by_cases h : b i=false ∧ b j=false
    · rw [if_pos h]
      simp only [h.1,h.2,true_and]
      exact tk_order_sum (actualJetEnergy i j F b)
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun o _=>?_
      exact if_neg (fun he=>h ⟨he.1,he.2.1⟩)
  have hsum : (∑ b : Pattern s,∑ o : Order 2,
      if b i=false ∧ b j=false ∧ (o.val.1.val+o.val.2.val+1)%2=2%2 then
        actualJetEnergy i j F b o.val.1.val o.val.2.val else 0) =
      ∑ b : Pattern s, if b i=false ∧ b j=false then
        actualJetEnergy i j F b 1 0+actualJetEnergy i j F b 0 1 else 0 :=
    Finset.sum_congr rfl fun b _=>H b
  change (planeWeight 2/2)*(∑ b : Pattern s,∑ o : Order 2,
    if b i=false ∧ b j=false ∧ (o.val.1.val+o.val.2.val+1)%2=2%2 then
      actualJetEnergy i j F b o.val.1.val o.val.2.val else 0)=_
  rw [hsum]
  rw [← Finset.sum_filter,Finset.sum_subtype
    (p:=fun b : Pattern s=>b i=false ∧ b j=false)
    (F:=inferInstanceAs (Fintype (TKBase i j)))
    (Finset.univ.filter (fun b : Pattern s=>b i=false ∧ b j=false)) (by simp)]
  norm_num [planeWeight]

theorem tk_sharp_contact_window {i j : Fin s} (hne : i≠j) (F : Wave s) :
    contact i j 2 F ≤ (9/2:ℝ)*∑ b,‖physicalPairWindow i j 4 (F b)‖^2 := by
  rw [tk_contact_sum hne]
  have H := Finset.sum_le_sum (s:=Finset.univ) fun b : TKBase i j=>fun _ =>
    tk_pattern_sharp hne F b.val
  rw [← Finset.mul_sum,tk_pattern_sum hne (fun b=>tkWindowMass i j (F b))] at H
  simp_rw [physical_pair_window_norm hne]
  change (1/2:ℝ)*(∑ b : TKBase i j,
    (actualJetEnergy i j F b.val 1 0+actualJetEnergy i j F b.val 0 1))≤
    (9/2:ℝ)*(∑ b : Pattern s,tkWindowMass i j (F b))
  linarith

theorem tk_sharp_contact_norm {i j : Fin s} (hne : i≠j) (F : Wave s) :
    contact i j 2 F≤(9/2:ℝ)*waveFischerMass F := by
  refine (tk_sharp_contact_window hne F).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun b _ =>
    pow_le_pow_left₀ (norm_nonneg _) (physical_pair_window_contractive hne 4 (F b)) 2

end
end FQHEResearch.StaticD05
