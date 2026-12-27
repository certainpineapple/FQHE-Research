import FQHEResearch.ChargedB04ReadoutFactor

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

/-- Principal symbol C(w) of the occupied third-shell superposition. -/
noncomputable def symbol (m : ℕ) (f : Index m → ℂ) (w : ℂ) : ℂ :=
  ∑ S, f S * w^(chargedB02HighTuple S 0).val

private theorem symbol_eq (m : ℕ) (f : Index m → ℂ) (w : ℂ) :
    MvPolynomial.eval (chargedQPGroupCenters 0 1 (fun _=>w) (Fin.elim0 : Fin 0→ℂ))
      (chargedB02HighCombination f) = symbol m f w := by
  rw [chargedB02HighCombination,map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_mul,MvPolynomial.eval_C,chargedB02HighPoly_eval]
  congr 1
  exact Matrix.det_fin_one _

noncomputable def collision (s m : ℕ) (w : ℂ) (v : Fin (m+1) → ℂ) : State m →ₗ[ℂ] ℂ :=
  (chargedB02Eval (Fin.elim0 : Fin 0→ℂ)).comp
    ((pairs s m v).comp (trimers s (2*m+1) 1 (fun _=>w)))

private theorem differential_readout (s m : ℕ) (hs : 1≤s) (A B : Third m → ℂ[X])
    (f : Index m → ℂ) (w : ℂ) (v : Fin (m+1) → ℂ)
    (hv : Function.Injective v) (hw : ∀ j,w≠v j) :
    collision s m w v (mixedProjection s m 1 (m+5) ((s*slots m:ℕ):ℂ) A B f) =
      prefactor s m * cross s m w v * symbol m f w := by
  let z := fun _ : Fin 1=>w
  let u := chargedQPGroupCenters (m+1) 1 z v
  let b₀ := groupWeights s (m+1) 1 (fun _=>gamma s)
  let b := chargedQPWeightAt u b₀
  have hu : Function.Injective u := chargedQPGroupCenters_injective (m+1) 1 z v
    (fun _ _ _=>Subsingleton.elim _ _) hv (fun _=>hw)
  have hb (j : Fin (m+1+1)) : b (u j)=b₀ j := chargedQPWeightAt_eval u b₀ hu j
  have hsum : (∑ x∈Finset.univ.image u,(b x:ℂ))=
      ((1:ℕ):ℂ)*(beta s:ℂ)+((m+1:ℕ):ℂ)*(gamma s:ℂ) := by
    rw [chargedQPWeightAt_sum u b₀ hu]
    dsimp only [b₀]
    rw [groupWeights_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he := mixed_readout s hs m 1 (m+5) ((s*slots m:ℕ):ℂ) A B f z v hu b hb
  dsimp only [u] at hsum
  rw [hsum] at he
  change MvPolynomial.eval (Fin.elim0 : Fin 0→ℂ) (pairs s m v (trimers s (2*m+1) 1 z
    (mixedProjection s m 1 (m+5) ((s*slots m:ℕ):ℂ) A B f))) = _
  rw [he,MvPolynomial.eval_C,←factor_eq]
  rw [←symbol_eq]
  rfl

/-- B.26 with the mixed-partial readout (3s−3 derivatives in all)
and raw pair derivatives. The scalar factor is independent of the
particular orbital or superposition. -/
theorem readout (s m : ℕ) (hs : 1≤s)
    (U V W : Label m → Polynomial ℂ) (hUV : PhysicalRows (s*slots m) m U V W)
    (f : Index m → ℂ) (w : ℂ) (v : Fin (m+1) → ℂ)
    (hv : Function.Injective v) (hw : ∀ j,w≠v j) :
    scale s m * collision s m w v (project s m U V W f) =
      prefactor s m * cross s m w v * symbol m f w := by
  obtain ⟨A,B,h⟩ := physical_scaled (q:=slots m) s m U V W hUV
  have hp := chargedB02QPTrimerList_perm (2*m+1) 1
  have he : scale s m • project s m U V W f =
      mixedProjection s m 1 (m+5) ((s*slots m:ℕ):ℂ) A B f := by
    unfold project integralMap mixedProjection
    apply chargedB02Superpose_scale
    intro S
    exact h _ _ (hp.nodup_iff.mpr (List.nodup_finRange _))
      (fun i=>hp.mem_iff.mpr (by simp))
  have he' := congrArg (collision s m w v) he
  rw [map_smul,smul_eq_mul,differential_readout s m hs A B f w v hv hw] at he'
  exact he'

end FQHEResearch.SingleQP
