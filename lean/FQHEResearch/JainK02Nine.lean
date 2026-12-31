import FQHEResearch.JainK01PhysicalLine
import FQHEResearch.JainK02Slices

/-! H1, nine-particle test. The eight over-flux samples from
Appendix C, together with the nonzero physical state at n = 3,
give injectivity on all nine unrestricted columns at degree 72. -/

open MvPolynomial
namespace FQHEResearch.JainK02Nine
open JainK01Projection JainK01Line JainK01PhysicalLine JainK01Tensor
open JainK01Columns JainK01Inverse JainK01Small JainK01Invariant
open JainK02Slices JainK02Multiplier

theorem witness : ∃ v : Fin 9 → ℂ, Passed (expand v) ∧ expand v ≠ 0 := by
  let s : Shell 8 3 := filled 3 (by decide)
  have h : (wave s 2).val ∈ space 8 2 := by
    have hm := state_mem s
    rw [state,localSpace_mem] at hm
    exact hm
  have hg := component 72 h
  rw [homogeneousComponent_of_mem (homogeneous s (by decide) 2),if_pos (by decide)] at hg
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (all_columns hg)
  change expand v = coordinates 8 (wave s 2).val at hv
  refine ⟨v,hv.symm ▸ passed (wave s 2),?_⟩
  intro he
  rw [hv] at he
  exact wave_three s (Subtype.ext (coordinates_inj 8 (he.trans (map_zero _).symm)))

theorem detect_all {c : Fin 9 → ℂ} (hc : expand c = 0) : ∀ j, c j = 0 := by
  have hz : c (Fin.last 8) = 0 := by
    by_contra hn
    obtain ⟨v,hp,he⟩ := witness
    let z := v (Fin.last 8) / c (Fin.last 8)
    have h : expand (v - z • c) = expand v := by
      suffices expand (v - z • c) = expand v - z • expand c by rwa [hc,smul_zero,sub_zero] at this
      simp only [expand,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,mul_smul,
        Finset.sum_sub_distrib,Finset.smul_sum]
    exact he (h.symm.trans (last_detect (h.symm ▸ hp) (by
      simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self])))
  intro j
  refine Fin.lastCases hz (fun i => ?_) j
  apply detect (fun x => c x.castSucc)
  intro k
  have hk := congrFun hc (point k)
  rw [expand,Fin.sum_univ_castSucc,hz,zero_smul,add_zero] at hk
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,evaluated,Pi.zero_apply] using hk

theorem independent : LinearIndependent ℂ col := by
  rw [Fintype.linearIndependent_iff]
  exact fun _ => detect_all

end FQHEResearch.JainK02Nine
