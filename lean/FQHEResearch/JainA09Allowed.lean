import FQHEResearch.JainA09Ell
import FQHEResearch.JainA09Top

/-! Paper I, §27. Intrinsic characterization of the two allowed
directions, before and after putting back the physical cap. -/

open MvPolynomial
namespace FQHEResearch.JainA09Allowed
open FQHEResearch
open JainA05RankStability.Exterior JainA05ProbeSpan
open JainA01OriginalHamiltonian JainA01LocalRieszDirection
open JainA02RelativeIdeal JainA02OriginalEq13 JainA02FluxBasis
open JainA09Profile JainA09Grade JainA09Rows JainA09First
open JainA09Top JainA09Eight JainA09Ell

variable {p : ℕ}

theorem native_six (hp : 1 ≤ p) : physicalNative 0 p ∈ L6 p := by
  rw [six_rows hp]
  have he : (0+3)*flux 0 p = sixCut p := by unfold flux sixCut; norm_num; omega
  rw [← he]
  exact ⟨physicalNative_U 0 p,native_grade 0 p⟩

theorem eliminate (hp : 1 ≤ p) {v f : P 5} (hm : v ∈ L6 p)
    (hn : coeff (label16 p false false) v ≠ 0) (hf : f ∈ allowedSix p) :
    ∃ b a : ℂ, f = b • (show P 5 from physicalNative 0 p) + a • v := by
  let d := label16 p false false
  let a := coeff d f / coeff d v
  have he : coeff d (f - a • v) = 0 := by
    rw [coeff_sub,coeff_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  have hu := (allowedSix p).sub_mem hf ((allowedSix p).smul_mem a (rows_allowed hp hm))
  obtain ⟨b,hb⟩ := cap_line hp hu (top_cap hp hu.1 he)
  exact ⟨b,a,sub_eq_iff_eq_add.mp hb⟩

theorem six_allowed (hp : 1 ≤ p) : L6 p = allowedSix p := by
  refine le_antisymm (rows_allowed hp) ?_
  intro f hf
  obtain ⟨v,hv,hn⟩ := eight_witness hp
  have hm : v ∈ L6 p := by rw [six_rows hp]; exact hv
  obtain ⟨b,a,rfl⟩ := eliminate hp hm hn hf
  exact (L6 p).add_mem ((L6 p).smul_mem b (native_six hp)) ((L6 p).smul_mem a hm)

theorem six_cap (hp : 1 ≤ p) {f : P 5} (hc : f ∈ FluxSpace 5 (5*p+1)) :
    f ∈ L6 p ↔ ∃ a : ℂ, f = a • physicalNative 0 p := by
  constructor
  · exact fun hf => cap_line hp (rows_allowed hp hf) hc
  · rintro ⟨a,rfl⟩
    exact (L6 p).smul_mem a (native_six hp)

theorem two_directions (hp : 1 ≤ p) : ∃ v ∈ L6 p, coeff (label16 p false false) v ≠ 0 ∧
    L6 p = Submodule.span ℂ {physicalNative 0 p,v} := by
  obtain ⟨v,hv,hn⟩ := eight_witness hp
  have hm : v ∈ L6 p := by rw [six_rows hp]; exact hv
  refine ⟨v,hm,hn,le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
  · intro f hf
    obtain ⟨b,a,rfl⟩ := eliminate hp hm hn (rows_allowed hp hf)
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro f hf
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact native_six hp
    · exact hm

end FQHEResearch.JainA09Allowed
