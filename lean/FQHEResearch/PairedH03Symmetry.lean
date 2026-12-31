import FQHEResearch.PairedH03Extension

/-! Separate invariance is exactly the image of the extended generators. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial

variable {I J : Type} (n : ℕ)

theorem iter_sym (p : Poly (Fin n ⊕ J)) (σ : Equiv.Perm (Fin n)) :
    sumAlgEquiv ℂ (Fin n) J (rename (Sum.map σ id) p) =
      rename σ (sumAlgEquiv ℂ (Fin n) J p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sumAlgEquiv_apply,sumToIter_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    cases i <;> simp [sumAlgEquiv_apply,sumToIter_Xl,sumToIter_Xr]

theorem iter_tail (p : Poly (Fin n ⊕ J)) (f : J → J) :
    sumAlgEquiv ℂ (Fin n) J (rename (Sum.map id f) p) =
      MvPolynomial.map (rename (R:=ℂ) f).toRingHom (sumAlgEquiv ℂ (Fin n) J p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sumAlgEquiv_apply,sumToIter_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    cases i <;> simp [sumAlgEquiv_apply,sumToIter_Xl,sumToIter_Xr]

def InImage (g : I → Poly J) (p : Poly J) : Prop := ∃ q : Poly I, aeval g q = p

theorem image_map_iff (g : I → Poly J) (p : MvPolynomial (Fin n) (Poly J)) :
    (∃ q : MvPolynomial (Fin n) (Poly I), MvPolynomial.map (aeval g).toRingHom q = p) ↔
      ∀ d, InImage g (coeff d p) := by
  constructor
  · rintro ⟨q,rfl⟩ d
    exact ⟨coeff d q,(coeff_map _ _ _).symm⟩
  · intro h
    choose q hq using h
    refine ⟨∑ d ∈ p.support, monomial d (q d),?_⟩
    rw [map_sum]
    simpa only [map_monomial,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hq] using p.as_sum.symm

theorem extend_iff (g : I → Poly J) (D : Set (J → J))
    (hd : ∀ p, InImage g p ↔ ∀ f ∈ D, rename f p = p) (p : Poly (Fin n ⊕ J)) :
    InImage (extend n g) p ↔
      (∀ σ : Equiv.Perm (Fin n), rename (Sum.map σ id) p = p) ∧
      ∀ f ∈ D, rename (Sum.map id f) p = p := by
  let E := sumAlgEquiv ℂ (Fin n) J
  have H (q : MvPolynomial (Fin n) (Poly J)) (hq : symEval n _ q = E p) :
      (∀ f ∈ D, rename (Sum.map id f) p = p) ↔ ∀ d, InImage g (coeff d q) := by
    simp_rw [hd]
    have he (f : J → J) : rename (Sum.map id f) p = p ↔
        MvPolynomial.map (rename (R:=ℂ) f).toRingHom q = q := by
      rw [← E.injective.eq_iff, show E (rename (Sum.map id f) p) = _ from iter_tail _ _ _,
        ← hq, symEval_map, (symEval_inj _ _).eq_iff]
    simp_rw [he]
    constructor
    · intro h d f hf
      simpa only [coeff_map] using congrArg (coeff d) (h f hf)
    · intro h f hf
      ext1 d
      rw [coeff_map]
      exact h d f hf
  constructor
  · rintro ⟨r,hr⟩
    let q := MvPolynomial.map (aeval (R:=ℂ) g).toRingHom (sumAlgEquiv ℂ (Fin n) I r)
    have hq : symEval n _ q = E p := (iter_extend n g r).symm.trans (congrArg E hr)
    refine ⟨fun σ => E.injective ?_,(H q hq).mpr ((image_map_iff n g q).mp ⟨_,rfl⟩)⟩
    exact (iter_sym _ _ σ).trans (((symEval_iff _ _).mp ⟨_,hq⟩) σ)
  · rintro ⟨hs,ht⟩
    have hp : (E p).IsSymmetric := fun σ => (iter_sym _ _ σ).symm.trans (congrArg E (hs σ))
    obtain ⟨q,hq⟩ := (symEval_iff _ _).mpr hp
    obtain ⟨r,hr⟩ := (image_map_iff n g q).mpr ((H q hq).mp ht)
    refine ⟨(sumAlgEquiv ℂ (Fin n) I).symm r,E.injective ?_⟩
    unfold E
    rw [iter_extend, AlgEquiv.apply_symm_apply, hr,hq]

end FQHEResearch.PairedH03
