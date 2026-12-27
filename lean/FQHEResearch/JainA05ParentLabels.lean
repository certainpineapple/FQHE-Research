import FQHEResearch.JainA05FrameExchange

/-! Paper I, §8. The six-body orthogonal projection is independent
of the chosen coordinates on the group and on its complement. -/

namespace FQHEResearch.JainA05ParentLabels
open JainA02PhysicalHilbert JainA02FluxBasis JainA02LadderAlgebra
open JainA01LocalStatistics JainA01LocalRieszDirection JainA01OriginalHamiltonian
open JainA05FrameExchange JainA06

variable {n M p : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem six_perm (p M : ℕ) (σ : Equiv.Perm (Fin 6)) (r : ℕ) :
    permH σ (descendant (sixDirection p M) r) =
      (((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)) • descendant (sixDirection p M) r := by
  induction r with
  | zero => exact (exchange_mem p M _).mp (localDirection_mem p M).2 σ
  | succ r ih =>
    unfold descendant at ih ⊢
    rw [descent,permH_lower,ih,map_smul]

theorem six_pass (σ : Equiv.Perm (Fin 6)) {x : H 5 M}
    (h : Pass (sixDirection p M) x) : Pass (sixDirection p M) (permH σ x) := by
  intro r
  rw [← permH_inner σ.symm,permH_inverse,six_perm,inner_smul_left,h r,mul_zero]

theorem pass_le (e : Fin (n+1) ≃ Fin 6 ⊕ I) (f : Fin (n+1) ≃ Fin 6 ⊕ J)
    (he : Finset.univ.map (inside e) = Finset.univ.map (inside f)) :
    passSpace f (sixDirection p M) ≤ passSpace e (sixDirection p M) := by
  intro x hx
  simp only [passSpace,Submodule.mem_iInf,Submodule.mem_comap,excluded_orthogonal,
    forall_const] at hx ⊢
  intro v
  obtain ⟨σ,w,hw⟩ := change_slice e f he (M:=M) v
  rw [hw]
  exact six_pass σ (hx w)

theorem six_frame (e : Fin (n+1) ≃ Fin 6 ⊕ I) (p M : ℕ) :
    QAt (M:=M) p (Finset.univ.map (inside e)) = projector e (sixDirection p M) := by
  let S := Finset.univ.map (inside e)
  have hs : S.card = 5+1 := by simp [S]
  have h : Finset.univ.map (inside (frame S hs)) = Finset.univ.map (inside e) :=
    frame_set S hs
  have hu : passSpace (frame S hs) (sixDirection p M) = passSpace e (sixDirection p M) :=
    le_antisymm (pass_le _ _ h.symm) (pass_le _ _ h)
  rw [← six_subset_eq,onSubset,dif_pos hs]
  exact congrArg (fun U : Submodule ℂ (H n M) =>
    Uᗮ.subtype.comp Uᗮ.orthogonalProjection.toLinearMap) hu

end FQHEResearch.JainA05ParentLabels
