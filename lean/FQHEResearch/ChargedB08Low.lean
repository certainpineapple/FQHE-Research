import FQHEResearch.ChargedB08Ordinary

/-! Converse to the ordinary row restriction. The actual input spinors
are reconstructed as bounded coefficient polynomials before expanding. -/

namespace FQHEResearch.Promotion
open Polynomial

variable {m P : ℕ}

noncomputable def spinMap (P m : ℕ) : Op →ₗ[ℂ] Op where
  toFun R := spin P m R.1 R.2
  map_add' R S := by
    apply Prod.ext <;>
      simp only [spin,chargedB01SpinorA,chargedB01SpinorB,chargedB01AffineU,
        Prod.fst_add,Prod.snd_add,mul_add,derivative_add] <;> ring
  map_smul' z R := by
    apply Prod.ext <;>
      simp only [spin,chargedB01SpinorA,chargedB01SpinorB,chargedB01AffineU,
        Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,Polynomial.smul_eq_C_mul,
        Polynomial.algebraMap_eq,derivative_C_mul] <;> ring

theorem action_low (i : Fin (m+2)) (t : Bool) :
    action P m (spinMap P m (if t then X^i.val else 0, if t then 0 else X^i.val))
      ∈ band P m 1 := by
  rw [show spinMap P m _ = spin P m (if t then X^i.val else 0)
    (if t then 0 else X^i.val) from rfl, ← low_action]
  apply Submodule.smul_mem
  apply mode_mem
  cases t <;> simp [low,Mode.depth]

theorem action_mem {R : Op} (hR : R ∈ chargedOriginalRowSpace m (P:ℂ)) :
    action P m R ∈ band P m 1 := by
  obtain ⟨f,g,hfg,he⟩ := chargedB01SpinorRow_surjective m (P:ℂ) ⟨R,hR⟩
    (by exact_mod_cast (show P+m+2≠0 by omega))
  have hr : R = spinMap P m (f,g) := he.symm
  have hsum : (f,g) = ∑ i : Fin (m+2), (f.coeff i.val • (X^i.val,0) +
      g.coeff i.val • (0,X^i.val) : Op) := by
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.fst_add,Prod.smul_fst,smul_zero,add_zero,
        Polynomial.smul_eq_C_mul,Polynomial.algebraMap_eq]
      exact (chargedCoefficientPolynomial_reconstruct_bound (by omega) f hfg.1).symm
    · simp only [Prod.snd_sum,Prod.snd_add,Prod.smul_snd,smul_zero,zero_add,
        Polynomial.smul_eq_C_mul,Polynomial.algebraMap_eq]
      exact (chargedCoefficientPolynomial_reconstruct_bound (by omega) g hfg.2).symm
  rw [hr,hsum,map_sum,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  simp only [map_add,map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (action_low i true))
    (Submodule.smul_mem _ _ (action_low i false))

theorem band_eq_action (P m : ℕ) :
    band P m 1 = (chargedOriginalRowSpace m (P:ℂ)).map (action P m) := by
  refine le_antisymm (band_le_action P m) ?_
  rintro _ ⟨R,hR,rfl⟩
  exact action_mem hR

end FQHEResearch.Promotion
