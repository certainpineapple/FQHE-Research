import FQHEResearch.JainA09Fermions
import FQHEResearch.JainA06SixWitness
import FQHEResearch.JainA06Projector

/-! Paper I, §28. At flux eleven the isolated six-body projector
removes a single vector from the 924-dimensional fermion space. -/

namespace FQHEResearch.JainA09Single
open FQHEResearch Module
open JainA02PhysicalHilbert JainA02FluxBasis JainA02PhysicalRelative
open JainA02FluxOperators JainA02FluxEigen JainA02LadderAlgebra
open JainA01LocalRieszDirection JainA01OriginalHamiltonian
open JainA09Exchange JainA09Multiplets JainA09Multiplicity JainA09SlaterRank
open JainA09Fermions
open JainA09Numbers JainA09Subsets JainA09Ladder JainA09Profile

variable {p M : ℕ}

noncomputable def singleKernel (p M : ℕ) := sector 5 p M ⊓
  LinearMap.ker (QAt (N:=5) (M:=M) p Finset.univ)

noncomputable def functional (p M : ℕ) : sector 5 p M →ₗ[ℂ] ℂ :=
  (innerₛₗ ℂ (localDirection p M)).comp (sector 5 p M).subtype

theorem no_descent {k : ℕ} (q : JainA06.Direction k M) (hn : q.v ≠ 0)
    (hm : 2*q.m = (k+1)*M) (r : ℕ) : JainA06.descendant q (r+1) = 0 := by
  have hh := q.peak
  obtain ⟨v,hv⟩ := (physicalEquiv k M).surjective q.v
  rw [← hv,peak_flux] at hh
  have hnv : v ≠ 0 := fun h => hn (by rw [← hv,h,(physicalEquiv k M).map_zero])
  have hu : ¬ (2*q.m+(r+1) ≤ (Finset.univ : Finset (Fin (k+1))).card*M) := by
    rw [hm,Finset.card_univ,Fintype.card_fin]
    omega
  have ht := not_ne_iff.mp (mt (ladder_nonzero hnv hh.1 hh.2 (r:=r+1)).mp hu)
  rw [JainA06.descendant,← hv,transported_descent,ht,(physicalEquiv k M).map_zero]

theorem single_iff (hp : 1 ≤ p) (hm : 2*sixCut p = 6*M) (x : sector 5 p M) :
    QAt p Finset.univ x.val = 0 ↔ functional p M x = 0 := by
  have he := x.prop
  obtain ⟨f,hf⟩ := (physicalEquiv 5 M).surjective x.val
  rw [← hf,sector_stats] at he
  change _ ↔ @inner ℂ _ _ (localDirection p M) x.val = 0
  rw [← hf,← JainA06.six_subset_iff,JainA06.subset_zero_iff]
  simp only [JainA06.full_pass_iff _ he]
  constructor
  · exact fun h => h (by decide) 0
  · intro h _ r
    cases r with
    | zero => exact h
    | succ r => rw [no_descent _ (JainA06.six_nonzero hp (by unfold sixCut at hm; omega)) hm,inner_zero_left]

theorem single_rank (hp : 1 ≤ p) (hm : 2*sixCut p = 6*M) :
    1 + finrank ℂ (singleKernel p M) = finrank ℂ (sector 5 p M) := by
  have he : singleKernel p M = (LinearMap.ker (functional p M)).map (sector 5 p M).subtype := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,hx.1⟩,(single_iff hp hm _).mp hx.2,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.prop,(single_iff hp hm y).mpr hy⟩
  have hr : LinearMap.range (functional p M) = ⊤ := by
    obtain ⟨f,hf,hn⟩ := JainA06.six_witness hp (show 5*p+1 ≤ M by unfold sixCut at hm; omega)
    let x : sector 5 p M := ⟨_,(sector_stats f).mpr hf.1⟩
    have hh : functional p M x ≠ 0 := hn
    apply eq_top_iff.mpr
    intro a _
    exact ⟨(a/functional p M x) • x,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hh]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (functional p M)
  rw [hr,finrank_top,finrank_self] at h
  rw [he,Submodule.finrank_map_subtype_eq]
  exact h

theorem single_dimension : finrank ℂ (singleKernel 2 11) = 923 := by
  have h := single_rank (p:=2) (M:=11) (by decide) (by decide)
  rw [total_fermions] at h
  omega

end FQHEResearch.JainA09Single

