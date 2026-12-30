import FQHEResearch.ChargedB06Observe
import FQHEResearch.JainA01OriginalHamiltonian

/-! Physical spectator extraction and the four ordinary coefficient
lookups of Eq. (16), with the complete Eq. (22) functional. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA01SpectatorTensor JainA01SpectatorLadders JainA01LocalRieszDirection
open JainPhysicalCalibration JainA02PhysicalAdjoint

variable {n M r : ℕ} (w : FluxSpace (n+5) M) (s : Fin n → Fin (M+1))

theorem sample_config (x : Config 5 M) :
    sample w.val (Sum.elim (fun i => ((x i).val:ℤ)) (fun i => ((s i).val:ℤ)) ∘ splitSix n) =
    coeff (configExponent x) (spectatorExtract (splitSix n) s w).val := by
  let z := mergeCfg (splitSix n) x s
  have he : Sum.elim (fun i => ((x i).val:ℤ)) (fun i => ((s i).val:ℤ)) ∘ splitSix n =
      fun i => ((z i).val:ℤ) := by
    funext i
    simp only [Function.comp_apply,z,mergeCfg]
    cases splitSix n i <;> rfl
  rw [he,sample_nat]
  exact (spectatorExtract_coeff (splitSix n) s w x).symm

theorem slice_read (h : 5*r+7 ≤ M) (a b : Bool) :
    cornerAt w.val r (fun i => (s i).val) (bit a) (bit b) =
      coeff (label16 (r+1) a b) (spectatorExtract (splitSix n) s w).val := by
  have hb (i : Fin 6) : label16 (r+1) a b i < M+1 := by
    have hu : core r (bit a) (bit b) i ≤ 5*(r:ℤ)+7 := by
      fin_cases i <;> cases a <;> cases b <;> simp [core,bit] <;> omega
    rw [core_label] at hu
    omega
  let x : Config 5 M := fun i => ⟨_,hb i⟩
  have he : core r (bit a) (bit b) = fun i => ((x i).val:ℤ) :=
    funext (core_label _ _ _)
  have he' : configExponent x = label16 (r+1) a b := by ext; rfl
  rw [cornerAt,target,he,sample_config,he']

theorem slice_observe (h : 5*r+7 ≤ M) :
    observe (↑(r+1:ℕ)) 0 r w.val (fun i => (s i).val) =
    ellLocal (r+1) M (spectatorExtractH (splitSix n) s (physicalEquiv _ _ w)) := by
  rw [ellLocal,spectatorExtractH_apply,LinearEquiv.symm_apply_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ← slice_read w s h,ellWeight,bit,observe]
  norm_num
  ring

theorem observe_all (h : 5*r+7 ≤ M) :
    (∀ u, observe (↑(r+1:ℕ)) 0 r w.val u = 0) ↔
    ∀ t, ellLocal (r+1) M (spectatorExtractH (splitSix n) t (physicalEquiv _ _ w)) = 0 := by
  refine ⟨fun hh t => (slice_observe w t h).symm.trans (hh _), fun hh u => ?_⟩
  by_cases hu : ∀ i, 0 ≤ u i ∧ u i ≤ M
  · let t : Fin n → Fin (M+1) := fun i => ⟨(u i).toNat,by have := hu i; omega⟩
    have he : (fun i => ((t i).val:ℤ)) = u := funext fun i => Int.toNat_of_nonneg (hu i).1
    rw [← he,slice_observe w t h,hh]
  · obtain ⟨i,hi⟩ := not_forall.mp hu
    have hz (a b : ℤ) : cornerAt w.val r u a b = 0 := by
      by_contra hn
      have ha := sample_nonneg hn
      rw [cornerAt,sample,if_pos ha] at hn
      have he := (monomial_le_degreeOf (outside n i) (mem_support_iff.mpr hn)).trans
        (w.property _)
      change (target r a b u (outside n i)).toNat ≤ M at he
      have hp := ha (outside n i)
      rw [target_out] at he hp
      omega
    simp [observe,hz]

end FQHEResearch.ChargedB06
