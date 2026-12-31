import FQHEResearch.JainK01Columns
import FQHEResearch.JainK01Minor
import FQHEResearch.JainK01Inverse

/-! Appendix C. The physical cutoff annihilates eight independent
functionals on the nine-column space. Thus its intersection with
that space lies on the line of any nonzero physical solution. -/

namespace FQHEResearch.JainK01Line
open FQHEResearch
open JainK01Tensor JainK01Grade JainK01Allowed JainK01Witness JainK01Expansion
open JainK01Exact JainK01Numbers JainK01Integer JainK01Sample JainK01Entries
open JainK01Minor JainK01Columns JainK01Inverse

def point (i : Fin 8) : Exp 8 := select (outputs i.val) 9

theorem over_flux (i : Fin 8) : 16 < point i 0 := by
  fin_cases i <;> decide

theorem evaluated (i j : Fin 8) :
    col j.castSucc (point i) = (values i.val j.val : ℂ) := by
  have h := contract_eq ordinaryZ (outputs i.val) (rows j.val) (List.range 9) (List.range 9)
  rw [← sample_eq,exact_minor i j,show (outputs i.val).length = 9 from rfl,
    select_range,show castRow ordinaryZ = JainK01Rows.ordinary ∘ label from funext cast_ordinary] at h
  rw [col,column,slater_expansion]
  exact h.symm

def Passed (f : Coeffs 8) := ∀ i, f (point i) = 0

noncomputable def expand (c : Fin 9 → ℂ) := ∑ j, c j • col j

theorem last_detect {c : Fin 9 → ℂ} (h : Passed (expand c)) (hz : c (Fin.last 8) = 0) :
    expand c = 0 := by
  have he : ∀ j : Fin 8, c j.castSucc = 0 := by
    apply detect (fun j => c j.castSucc)
    intro k
    have hk := h k
    rw [expand,Fin.sum_univ_castSucc,hz,zero_smul,add_zero] at hk
    simpa only [Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,evaluated] using hk
  rw [expand,Fin.sum_univ_castSucc]
  simp only [he,hz,zero_smul,Finset.sum_const_zero,add_zero]

theorem proportional {f g : Coeffs 8} (hf : f ∈ graded 8 2 72) (hg : g ∈ graded 8 2 72)
    (pf : Passed f) (pg : Passed g) (hn : g ≠ 0) : ∃ z : ℂ, z • g = f := by
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (all_columns hf)
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (all_columns hg)
  change expand u = f at hu
  change expand v = g at hv
  have hb : v (Fin.last 8) ≠ 0 := by
    intro hz
    exact hn (hv.symm.trans (last_detect (hv.symm ▸ pg) hz))
  let z := u (Fin.last 8) / v (Fin.last 8)
  have he : expand (u - z • v) = f - z • g := by
    rw [← hu,← hv]
    simp only [expand,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,mul_smul,
      Finset.sum_sub_distrib,Finset.smul_sum]
  have hp : Passed (expand (u - z • v)) := by
    rw [he]
    intro i
    simp [pf i,pg i]
  have ht := last_detect hp (by simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    div_mul_cancel₀ _ hb,sub_self])
  rw [he,sub_eq_zero] at ht
  exact ⟨z,ht.symm⟩

end FQHEResearch.JainK01Line
