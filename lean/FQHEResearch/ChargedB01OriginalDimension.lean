import FQHEResearch.ChargedB01WedgeBasis
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FQHEResearch
open scoped BigOperators

theorem chargedAlt_zero_of_repeat {I : Type*} {s : ℕ} (T : (Fin s→I)→ℂ)
    (hAlt : chargedTensorAlt T) (u : Fin s→I) (i j : Fin s) (hne : i≠j)
    (he : u i=u j) : T u=0 := by
  have hswap : u ∘ Equiv.swap i j=u := by
    funext k
    by_cases hi : k=i
    · subst k
      simpa using he.symm
    · by_cases hj : k=j
      · subst k
        simpa using he
      · simp [Function.comp_def,Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := hAlt u i j hne
  rw [hswap] at h
  have hz : (2:ℂ)*T u=0 := by
    calc
      _ = T u+T u := by ring
      _ = -T u+T u := congrArg (fun x=>x+T u) h
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem chargedAlt_zero_on_perm {I : Type*} {s : ℕ}
    (T : (Fin s→I)→ℂ) (hAlt : chargedTensorAlt T)
    (u : Fin s→I) (hu : T u=0) (π : Equiv.Perm (Fin s)) :
    T (u ∘ π)=0 := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => simpa using hu
  | mul_swap π i j hne ih =>
    change T ((u ∘ π) ∘ Equiv.swap i j)=0
    rw [hAlt _ i j hne,ih,neg_zero]

theorem chargedWedgeTuple_perm_of_injective {a s : ℕ}
    (u : Fin s→Fin 2 × Fin a) (hu : Function.Injective u) :
    ∃ (S : chargedWedgeIndex a s) (π : Equiv.Perm (Fin s)),
      u=chargedWedgeTuple S ∘ π := by
  classical
  let S0 := (Finset.univ : Finset (Fin s)).image u
  have hs : S0.card=s := by
    rw [Finset.card_image_of_injective _ hu,Finset.card_univ,Fintype.card_fin]
  let S : chargedWedgeIndex a s := ⟨S0,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩⟩
  let f : Fin s→Fin s := fun i=>(chargedWedgeEnum S).symm ⟨u i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j h
    apply hu
    exact congrArg Subtype.val ((chargedWedgeEnum S).symm.injective h)
  let π : Equiv.Perm (Fin s) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨S,π,?_⟩
  funext i
  exact (congrArg Subtype.val ((chargedWedgeEnum S).apply_symm_apply
    ⟨u i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)).symm

theorem chargedWedgeRestrict_injective (a s : ℕ) :
    Function.Injective (chargedWedgeRestrict a s) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro T hT
  apply Subtype.ext
  funext u
  by_cases hu : Function.Injective u
  · obtain ⟨S,π,rfl⟩ := chargedWedgeTuple_perm_of_injective u hu
    have hz : T.val (chargedWedgeTuple S)=0 :=
      congrFun (show chargedWedgeRestrict a s T=0 from hT) S
    exact chargedAlt_zero_on_perm T.val T.property _ hz π
  · have hex : ∃ i j, u i=u j ∧ i≠j := by
      by_contra! hh
      apply hu
      intro i j hij
      exact hh i j hij
    obtain ⟨i,j,hij,hne⟩ := hex
    exact chargedAlt_zero_of_repeat T.val T.property u i j hne hij

noncomputable def chargedWedgeCoordinateEquiv (a s : ℕ) :
    chargedAlternatingTensorSpace a s≃ₗ[ℂ](chargedWedgeIndex a s→ℂ) :=
  LinearEquiv.ofBijective (chargedWedgeRestrict a s)
    ⟨chargedWedgeRestrict_injective a s,chargedWedgeRestrict_surjective a s⟩

theorem chargedAlternatingTensorSpace_finrank (a s : ℕ) :
    Module.finrank ℂ (chargedAlternatingTensorSpace a s)=Nat.choose (2*a) s := by
  rw [(chargedWedgeCoordinateEquiv a s).finrank_eq,Module.finrank_pi_fintype]
  simp only [Module.finrank_self,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,chargedWedgeIndex_card]
  simp

theorem chargedAlternatingTensorSpace_zero_above_capacity (a s : ℕ) (h : 2*a<s)
    (T : (Fin s→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T) : T=0 := by
  funext u
  have hnot : ¬Function.Injective u := by
    intro hi
    have hcard := Fintype.card_le_of_injective u hi
    simp at hcard
    omega
  have hex : ∃ i j, u i=u j ∧ i≠j := by
    by_contra! hh
    apply hnot
    intro i j hij
    exact hh i j hij
  obtain ⟨i,j,hij,hne⟩ := hex
  exact chargedAlt_zero_of_repeat T hAlt u i j hne hij

theorem chargedB01PhysicalImage_finrank (a s : ℕ) (ha : a+2≤s) :
    Module.finrank ℂ (LinearMap.range (chargedB01PhysicalMap a s))=Nat.choose (2*a) s := by
  rw [←(LinearEquiv.ofInjective _ (chargedB01PhysicalMap_injective a s ha)).finrank_eq,
    chargedAlternatingTensorSpace_finrank]

/-- Original B01 dimension in its N=2n,m=n−2+d specialization. -/
theorem chargedB01_Cd_finrank (n d : ℕ) (hn : d+2≤n) :
    Module.finrank ℂ (LinearMap.range (chargedB01PhysicalMap (n+d) (2*n))) =
      Nat.choose (2*n+2*d) (2*d) := by
  rw [chargedB01PhysicalImage_finrank (n+d) (2*n) (by omega)]
  have he : 2*(n+d)=2*n+2*d := by omega
  rw [he]
  have hh := Nat.choose_symm (by omega : 2*d≤2*n+2*d)
  rw [show (2*n+2*d)-2*d=2*n by omega] at hh
  exact hh

end FQHEResearch
