import FQHEResearch.JainA05DetectorSplit
import FQHEResearch.JainA01SpectatorLadders

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows MvPolynomial JainA05RankStability.Exterior JainA05Detector
open JainA02FluxBasis JainA02PhysicalAdjoint JainA01SpectatorLadders JainA01SpectatorTensor

variable {q r N M : ℕ} {J : Type*} [Fintype J]

noncomputable def joinExp (e : Split N q r) (d : Exp q) (b : Exp r) : Exp N :=
  Finsupp.mapDomain (outIdx e) d + Finsupp.mapDomain (inIdx e) b

theorem join_parts (e : Split N q r) (d : Exp q) (b : Exp r) :
    d = restrictExp (outIdx e) (joinExp e d b) ∧
    b = restrictExp (inIdx e) (joinExp e d b) := (split_exp _ _ _ _).mp rfl

theorem join_coeff (e : Split N q r) (d : Exp q) (b : Exp r) (F : P N) :
    coeff b (coefficient e d F) = coeff (joinExp e d b) F := by
  rw [coeff_separate e (joinExp e d b),← (join_parts e d b).1,← (join_parts e d b).2]

theorem ext_degree (e : Split N q r) (d : Exp q) (f : FluxSpace N M)
    (hd : coefficient e d f.val ≠ 0) (i : Fin (q+1)) : d i ≤ M := by
  obtain ⟨b,hb⟩ := MvPolynomial.ne_zero_iff.mp hd
  rw [join_coeff] at hb
  have he := monomial_le_degreeOf (outIdx e i) (mem_support_iff.mpr hb)
  exact (DFunLike.congr_fun (join_parts e d b).1 i).le.trans (he.trans (f.prop _))

theorem int_degree (e : Split N q r) (d : Exp q) (f : FluxSpace N M) :
    coefficient e d f.val ∈ FluxSpace r M := by
  intro i
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_iff,join_coeff] at hb
  have he := monomial_le_degreeOf (inIdx e i) (mem_support_iff.mpr hb)
  exact (DFunLike.congr_fun (join_parts e d b).2 i).le.trans (he.trans (f.prop _))

def sixSplit (e : Fin (N+1) ≃ Fin 6 ⊕ J) (a : J ≃ Fin (q+1)) : Split N q 5 :=
  e.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr a (Equiv.refl _)))

omit [Fintype J] in
theorem merge_exp (e : Fin (N+1) ≃ Fin 6 ⊕ J) (a : J ≃ Fin (q+1))
    (u : Config 5 M) (v : J → Fin (M+1)) :
    joinExp (sixSplit e a) (configExponent (v ∘ a.symm)) (configExponent u) =
      configExponent (mergeCfg e u v) := by
  apply (split_exp _ _ _ _).mpr
  constructor
  · ext i
    change (v (a.symm i)).val = (mergeCfg e u v (e.symm (Sum.inr (a.symm i)))).val
    simp [mergeCfg]
  · ext i
    change (u i).val = (mergeCfg e u v (e.symm (Sum.inl i))).val
    simp [mergeCfg]

/-- The physical spectator slice has the raw polynomial coefficients,
even though the spectator tensor is realized with sphere norms. -/
theorem extracted (e : Fin (N+1) ≃ Fin 6 ⊕ J) (a : J ≃ Fin (q+1))
    (v : J → Fin (M+1)) (f : FluxSpace N M) :
    (spectatorExtract e v f).val =
      coefficient (sixSplit e a) (configExponent (v ∘ a.symm)) f.val := by
  let d := configExponent (v ∘ a.symm)
  let g : FluxSpace 5 M := ⟨_,int_degree (sixSplit e a) d f⟩
  suffices spectatorExtract e v f = g from congrArg Subtype.val this
  apply coeffVector_injective
  funext u
  rw [spectatorExtract_coeff]
  change coeff (configExponent (mergeCfg e u v)) f.val = coeff (configExponent u)
    (coefficient (sixSplit e a) (configExponent (v ∘ a.symm)) f.val)
  rw [join_coeff,merge_exp]

end FQHEResearch.Exciton
