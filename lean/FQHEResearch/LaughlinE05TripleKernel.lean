import FQHEResearch.LaughlinE05TripleOps

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def triplePass (x : State 3 L) : Prop :=
  ∀ K, L+7 ≤ K → K ≤ 2*(L+1) → tripleOp L K x = 0

theorem triplePass_iff (hL : 5 ≤ L) (x : State 3 L) :
    x ∈ windowSupport 3 5 L (show 5+1=2*3 by decide) ↔
      (∀ t, contract 2 L t x ∈ windowSupport 2 5 L (show 5+1=2*3 by decide)) ∧
        triplePass x := by
  have hw : L+1 = (L-5)+3*(3-1) := by omega
  have hk (i : Fin (L-5+1)) : (L-5)+i.val+3 + (3*L-((L-5)+i.val+3)) = 3*L := by
    have := i.isLt
    omega
  constructor
  · intro hx
    refine ⟨fun t => contract_mem (by omega) _ hx t,?_⟩
    intro K hK hK'
    have he : (3*L-(K+3))+3+K=3*L := by omega
    have hj : symG 3 3 (3*L-(K+3)) ∈ relations 3 3 (L+1) := by
      rw [relations]
      exact mem_tail _ (by unfold firstIndex; omega)
    have hz := (theta_annihilates (by omega) (show 5+1=2*3 by decide) _).mpr hj x hx
    rw [theta_triple L _ K he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  · rintro ⟨hc,ht⟩
    apply (mem_windowSupport (by omega) (show 5+1=2*3 by decide) x).mpr
    intro p hp
    have ho := (previous_tests (by omega : 0 < 2) (show 5+1=2*3 by decide) x).mp hc
    have hnew : conditionClass 3 L p ∈ actualNew 3 L := ⟨p,hp,rfl⟩
    rw [top_span_mod_old (by omega) hw] at hnew
    obtain ⟨c,hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hnew
    have hd : conditionClass 3 L
        (p - ∑ i : Fin (L-5+1), c i • symG 3 3 ((L-5)+i.val)) = 0 := by
      rw [map_sub,map_sum]
      simp only [map_smul]
      rw [hc',sub_self]
    have hd' : p - ∑ i : Fin (L-5+1), c i • symG 3 3 ((L-5)+i.val) ∈ old 3 L 3 := by
      apply (theta_consequence (by omega) _).mp
      rw [← Submodule.Quotient.mk_eq_zero]
      exact hd
    have hz := ho _ hd'
    rw [map_sub,LinearMap.sub_apply,map_sum,LinearMap.sum_apply] at hz
    have hs (i : Fin (L-5+1)) : theta 3 L (symG 3 3 ((L-5)+i.val)) x = 0 := by
      have hi := i.isLt
      rw [theta_triple L _ _ (hk i),ht _ (by omega) (by omega),mul_zero]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hs,mul_zero,sum_const_zero,sub_zero] at hz
    exact hz

end
end FQHEResearch.LaughlinE05
