import FQHEResearch.PairedH03Grading

/-! Adjoin a fresh alphabet to a family of symmetric generators. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial

variable {I J K : Type} (n : ℕ)

def elementary (i : Fin n) := esymm (Fin n) ℂ (i.val+1)

def extend (g : I → Poly J) : Fin n ⊕ I → Poly (Fin n ⊕ J) :=
  Sum.elim (fun i => rename Sum.inl (elementary n i)) (fun i => rename Sum.inr (g i))

def symEval (A : Type) [CommRing A] : MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin n) A :=
  aeval (fun i : Fin n => esymm (Fin n) A (i.val+1))

theorem symEval_inj (A : Type) [CommRing A] : Function.Injective (symEval n A) := by
  intro p q h
  apply esymmAlgHom_injective (σ:=Fin n) A (le_of_eq (Fintype.card_fin n).symm)
  apply Subtype.ext
  rwa [esymmAlgHom_apply,esymmAlgHom_apply]

theorem symEval_iff {A : Type} [CommRing A] (p : MvPolynomial (Fin n) A) :
    (∃ q, symEval n A q = p) ↔ p.IsSymmetric := by
  constructor
  · rintro ⟨q,rfl⟩
    rw [symEval,← esymmAlgHom_apply]
    exact (esymmAlgHom _ _ _ _).prop
  · intro h
    obtain ⟨q,hq⟩ := esymmAlgHom_surjective (σ:=Fin n) A
      (le_of_eq (Fintype.card_fin n)) ⟨p,h⟩
    refine ⟨q,?_⟩
    rw [symEval,← esymmAlgHom_apply,hq]

theorem symEval_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (p : MvPolynomial (Fin n) A) :
    MvPolynomial.map f (symEval n A p) = symEval n B (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [symEval]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp [symEval,map_esymm]

theorem iter_left (p : Poly I) :
    sumAlgEquiv ℂ I J (rename Sum.inl p) = MvPolynomial.map (C : ℂ →+* Poly J) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sumAlgEquiv_apply,sumToIter_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,rename_X,map_X]
    rw [sumAlgEquiv_apply, sumToIter_Xl]

theorem iter_right (p : Poly J) :
    sumAlgEquiv ℂ I J (rename Sum.inr p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sumAlgEquiv_apply,sumToIter_C]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,rename_X]
    rw [sumAlgEquiv_apply, sumToIter_Xr]

theorem iter_extend (g : I → Poly J) (p : Poly (Fin n ⊕ I)) :
    sumAlgEquiv ℂ (Fin n) J (aeval (extend n g) p) =
      symEval n (Poly J) (MvPolynomial.map (aeval (R:=ℂ) g).toRingHom
        (sumAlgEquiv ℂ (Fin n) I p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sumAlgEquiv_apply,sumToIter_C,symEval,algebraMap_eq]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,aeval_X]
    congr 1
    cases i <;> simp only [extend,Sum.elim_inl,Sum.elim_inr,iter_left,iter_right] <;>
      simp only [sumAlgEquiv_apply,sumToIter_Xl,sumToIter_Xr,map_X,map_C]
    · simp [elementary,symEval,map_esymm]
    · simp [symEval]

theorem extend_inj {g : I → Poly J} (hg : Function.Injective (aeval (R:=ℂ) g)) :
    Function.Injective (aeval (R:=ℂ) (extend n g)) := by
  intro p q h
  have he := congrArg (sumAlgEquiv ℂ (Fin n) J) h
  rw [iter_extend,iter_extend] at he
  exact (sumAlgEquiv ℂ (Fin n) I).injective
    (MvPolynomial.map_injective (aeval (R:=ℂ) g).toRingHom hg (symEval_inj _ _ he))

end FQHEResearch.PairedH03
