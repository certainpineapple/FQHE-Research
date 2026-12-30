import FQHEResearch.JainA09Profile
import FQHEResearch.JainA05CoefficientDegree
import FQHEResearch.JainA01SpectatorLadders

/-! Paper I, §27. Relate the two orders of tensor factors in the
algebraic slice lemma and in the physical Hamiltonian. -/

open MvPolynomial
namespace FQHEResearch.JainA09PhysicalSlice
open FQHEResearch
open JainA05RankStability.Exterior JainA05Detector JainA05CoefficientDegree
open JainA01SpectatorTensor JainA01SpectatorLadders JainA02FluxBasis
open JainA02PhysicalAdjoint JainA02PhysicalHilbert JainA01LocalRieszDirection JainA09Profile

variable {N u M p : ℕ} (e : Split N u 5)

def flipFrame (e : Split N u 5) : Fin (N+1) ≃ Fin 6 ⊕ Fin (u+1) :=
  e.trans (Equiv.sumComm _ _)

theorem extraction (v : Config u M) (f : FluxSpace N M) :
    coefficient e (configExponent v) f.val = (spectatorExtract (flipFrame e) v f).val := by
  let y : FluxSpace 5 M := ⟨_,coefficient_flux e (configExponent v) f⟩
  suffices y = spectatorExtract (flipFrame e) v f from congrArg Subtype.val this
  apply coeffVector_injective
  funext a
  rw [spectatorExtract_coeff]
  let b := mergeCfg (flipFrame e) a v
  change coeff (configExponent a) (coefficient e (configExponent v) f.val) =
    coeff (configExponent b) f.val
  have hi : restrictExp (inIdx e) (configExponent b) = configExponent a := by
    ext i
    exact congrArg Fin.val (congrFun (inner_merge (flipFrame e) a v) i)
  have ho : restrictExp (outIdx e) (configExponent b) = configExponent v := by
    ext i
    exact congrArg Fin.val (congrFun (outer_merge (flipFrame e) a v) i)
  rw [coeff_separate e (configExponent b),hi,ho]

theorem outside (d : Exp u) (f : FluxSpace N M) (i) (hi : M < d i) :
    coefficient e d f.val = 0 := by
  ext b
  rw [coeff_zero]
  by_contra hn
  let a := Finsupp.mapDomain (outIdx e) d + Finsupp.mapDomain (inIdx e) b
  obtain ⟨ho,hb⟩ := (split_exp e d b a).mp rfl
  have hh : coeff a f.val ≠ 0 := by rw [coeff_separate e,← ho,← hb]; exact hn
  have h := (monomial_le_degreeOf (outIdx e i) (mem_support_iff.mpr hh)).trans (f.prop _)
  exact (not_le_of_gt hi) ((DFunLike.congr_fun ho i).le.trans h)

theorem read_ell (f : FluxSpace N M)
    (h : ∀ v, ellLocal p M (spectatorExtractH (flipFrame e) v (physicalEquiv _ _ f)) = 0)
    (d : Exp u) : ell p (coefficient e d f.val) = 0 := by
  by_cases hd : ∀ i, d i ≤ M
  · let v : Config u M := fun i => ⟨d i,Nat.lt_succ_of_le (hd i)⟩
    have he : d = configExponent v := by ext; rfl
    rw [he,extraction]
    have hv := h v
    rw [spectatorExtractH_apply,ellLocal,LinearEquiv.symm_apply_apply] at hv
    exact hv
  · obtain ⟨i,hi⟩ := not_forall.mp hd
    rw [outside e d f i (lt_of_not_ge hi),map_zero]

end FQHEResearch.JainA09PhysicalSlice
