import FQHEResearch.ChargedB09Electronic
import FQHEResearch.ChargedB09Word
import FQHEResearch.ChargedB06Peaks
import FQHEResearch.JainA08Orbit

/-! Sorted coefficients of a fermionic eight-electron state.
The integer keys are only an encoding of strictly increasing tuples. -/

open MvPolynomial
namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal JainA02FluxBasis JainA02HighestWeightDegree
open JainA02GlobalRaise JainA02OriginalSinglet JainA08Occupation JainA08Orbit

noncomputable section

def atTuple (v : P 7) (a : Fin 8 → ℕ) : ℂ :=
  MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm a) v

def coord (v : P 7) (r : ℕ) : ℂ := by
  classical
  exact if h : ∃ a : Fin 8 → ℕ, StrictMono a ∧ code a = r then
    atTuple v h.choose else 0

theorem read_code (v : P 7) {a : Fin 8 → ℕ} (ha : StrictMono a) :
    coord v (code a) = atTuple v a := by
  have h : ∃ b : Fin 8 → ℕ, StrictMono b ∧ code b = code a := ⟨a,ha,rfl⟩
  rw [coord,dif_pos h,code_injective h.choose_spec.1 ha h.choose_spec.2]

theorem coord_zero {v : P 7} (hf : Statistics 2 v) (hz : coord v = 0) : v = 0 := by
  ext d
  rw [MvPolynomial.coeff_zero]
  by_contra hn
  let σ := Tuple.sort (⇑d)
  have hm : StrictMono (d ∘ σ) := (sorted_legal (by decide) hf hn).2 (by decide)
  have he := ChargedB06.coeff_permute v σ d
  rw [(statistics_iff _ _).mp hf, MvPolynomial.coeff_smul,
    show Finsupp.equivFunOnFinite.symm (⇑d) = d by ext; rfl] at he
  have hr := read_code v hm
  rw [hz, Pi.zero_apply] at hr
  unfold atTuple at hr
  rw [← hr,smul_zero] at he
  exact hn he.symm

theorem bounded {v : P 7} (hf : v ∈ FluxSpace 7 17)
    {a : Fin 8 → ℕ} (ha : atTuple v a ≠ 0) (i : Fin 8) : a i < 18 := by
  obtain ⟨b,hb⟩ := support_config ⟨_,hf⟩ _ ha
  have he : (b i).val = a i := congrArg (fun d : Fin 8 →₀ ℕ => d i) hb
  rw [← he]
  exact (b i).isLt

theorem coord_supported {v : P 7} {d : ℕ} (hf : v ∈ FluxSpace 7 17)
    (he : globalEuler v = C (d:ℂ)*v) : Electronic.Supported d (coord v) := by
  intro r hr
  unfold coord at hr
  split at hr
  · next h =>
    obtain ⟨hm,hc⟩ := h.choose_spec
    have hd : ∑ i, h.choose i = d :=
      euler_eigen_degree Finset.univ _ v he _ hr
    refine ⟨(List.ofFn h.choose).reverse,?_,?_,by simp,?_,?_⟩
    · exact List.pairwise_reverse.mpr (List.pairwise_ofFn.mpr hm)
    · simp only [List.mem_reverse,List.mem_ofFn,Set.mem_range]
      rintro _ ⟨i,rfl⟩
      exact bounded hf hr i
    · rw [List.sum_reverse,Fin.sum_ofFn,hd]
    · simpa only [word,List.map_reverse,List.sum_reverse] using hc
  · exact (hr rfl).elim

end
end FQHEResearch.ChargedB09.Electronic
