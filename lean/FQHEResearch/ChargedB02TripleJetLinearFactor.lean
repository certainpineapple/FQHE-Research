import FQHEResearch.ChargedB02TripleIteratedPartial
import FQHEResearch.ChargedB02TripleExtractSpectator

namespace FQHEResearch
open MvPolynomial

/-- Actual three-head derivative jet at common center w.  Indices
a,b,c denote numbers of derivatives at the first three slots.
All other coordinates remain symbolic. -/
noncomputable def chargedTripleJet (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) : MvPolynomial (Fin q) ℂ :=
  chargedTripleSpecialize q w
    (@chargedIterPartial (q+2) (0 : Fin (q+3)) a
      (@chargedIterPartial (q+2) (1 : Fin (q+3)) b
        (@chargedIterPartial (q+2) (2 : Fin (q+3)) c H)))

theorem chargedTripleJet_add (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H K : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c (H+K)=
      chargedTripleJet q w a b c H+chargedTripleJet q w a b c K := by
  unfold chargedTripleJet
  rw [@chargedIterPartial_add (q+2) 2 c,@chargedIterPartial_add (q+2) 1 b,
    @chargedIterPartial_add (q+2) 0 a,map_add]

theorem chargedTripleJet_Cmul (q : ℕ) (w : ℂ) (a b c : ℕ) (z : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b c (MvPolynomial.C z*H)=
      MvPolynomial.C z*chargedTripleJet q w a b c H := by
  unfold chargedTripleJet
  rw [@chargedIterPartial_Cmul (q+2) 2 c,@chargedIterPartial_Cmul (q+2) 1 b,
    @chargedIterPartial_Cmul (q+2) 0 a,map_mul,chargedTripleSpecialize_C]

private theorem chargedIterPartial_zero_fin (q : ℕ) (i : Fin (q+3))
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    @chargedIterPartial (q+2) i 0 H = H := by
  rfl

private theorem chargedTripleFin_ne01 (q : ℕ) : (0 : Fin (q+3))≠1 := by
  intro h; have hv := congrArg Fin.val h; change 0=1 at hv; omega
private theorem chargedTripleFin_ne02 (q : ℕ) : (0 : Fin (q+3))≠2 := by
  intro h; have hv := congrArg Fin.val h; change 0=2 at hv; omega
private theorem chargedTripleFin_ne12 (q : ℕ) : (1 : Fin (q+3))≠2 := by
  intro h; have hv := congrArg Fin.val h; change 1=2 at hv; omega

theorem chargedTripleJet_zero0 (q : ℕ) (w : ℂ) (b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w 0 b c ((MvPolynomial.X (0 : Fin (q+3))-MvPolynomial.C w)*H)=0 := by
  unfold chargedTripleJet
  rw [@chargedIterPartial_linear_other (q+2) 2 0 (chargedTripleFin_ne02 q) w c]
  rw [@chargedIterPartial_linear_other (q+2) 1 0 (chargedTripleFin_ne01 q) w b]
  rw [chargedIterPartial_zero_fin q 0]
  simp only [map_mul,map_add,map_sub,chargedTripleSpecialize_X0,
    chargedTripleSpecialize_C,sub_self,zero_mul,zero_add]


theorem chargedTripleJet_succ0 (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w (a+1) b c ((MvPolynomial.X (0 : Fin (q+3))-MvPolynomial.C w)*H)=
      MvPolynomial.C ((a+1:ℕ):ℂ)*chargedTripleJet q w a b c H := by
  unfold chargedTripleJet
  rw [@chargedIterPartial_linear_other (q+2) 2 0 (chargedTripleFin_ne02 q) w c]
  rw [@chargedIterPartial_linear_other (q+2) 1 0 (chargedTripleFin_ne01 q) w b]
  rw [@chargedIterPartial_linear_same_succ (q+2) 0 w a]
  simp only [map_mul,map_add,map_sub,chargedTripleSpecialize_X0,
    chargedTripleSpecialize_C,sub_self,zero_mul,zero_add]


theorem chargedTripleJet_zero1 (q : ℕ) (w : ℂ) (a c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a 0 c ((MvPolynomial.X (1 : Fin (q+3))-MvPolynomial.C w)*H)=0 := by
  unfold chargedTripleJet
  rw [@chargedIterPartial_linear_other (q+2) 2 1 (chargedTripleFin_ne12 q) w c]
  rw [chargedIterPartial_zero_fin q 1]
  rw [@chargedIterPartial_linear_other (q+2) 0 1 (Ne.symm (chargedTripleFin_ne01 q)) w a]
  simp only [map_mul,map_add,map_sub,chargedTripleSpecialize_X1,
    chargedTripleSpecialize_C,sub_self,zero_mul,zero_add]


theorem chargedTripleJet_succ1 (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a (b+1) c ((MvPolynomial.X (1 : Fin (q+3))-MvPolynomial.C w)*H)=
      MvPolynomial.C ((b+1:ℕ):ℂ)*chargedTripleJet q w a b c H := by
  unfold chargedTripleJet
  rw [@chargedIterPartial_linear_other (q+2) 2 1 (chargedTripleFin_ne12 q) w c]
  rw [@chargedIterPartial_linear_same_succ (q+2) 1 w b]
  rw [@chargedIterPartial_add (q+2) 0,
    @chargedIterPartial_linear_other (q+2) 0 1 (Ne.symm (chargedTripleFin_ne01 q)) w a,
    @chargedIterPartial_Cmul (q+2) 0]
  simp only [map_mul,map_add,map_sub,chargedTripleSpecialize_X1,
    chargedTripleSpecialize_C,sub_self,zero_mul,zero_add]


theorem chargedTripleJet_zero2 (q : ℕ) (w : ℂ) (a b : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b 0 ((MvPolynomial.X (2 : Fin (q+3))-MvPolynomial.C w)*H)=0 := by
  unfold chargedTripleJet
  rw [chargedIterPartial_zero_fin q 2]
  rw [@chargedIterPartial_linear_other (q+2) 1 2 (Ne.symm (chargedTripleFin_ne12 q)) w b]
  rw [@chargedIterPartial_linear_other (q+2) 0 2 (Ne.symm (chargedTripleFin_ne02 q)) w a]
  simp only [map_mul,map_add,map_sub,chargedTripleSpecialize_X2,
    chargedTripleSpecialize_C,sub_self,zero_mul,zero_add]


theorem chargedTripleJet_succ2 (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleJet q w a b (c+1) ((MvPolynomial.X (2 : Fin (q+3))-MvPolynomial.C w)*H)=
      MvPolynomial.C ((c+1:ℕ):ℂ)*chargedTripleJet q w a b c H := by
  unfold chargedTripleJet
  rw [@chargedIterPartial_linear_same_succ (q+2) 2 w c]
  rw [@chargedIterPartial_add (q+2) 1,
    @chargedIterPartial_linear_other (q+2) 1 2 (Ne.symm (chargedTripleFin_ne12 q)) w b,
    @chargedIterPartial_Cmul (q+2) 1]
  rw [@chargedIterPartial_add (q+2) 0,
    @chargedIterPartial_linear_other (q+2) 0 2 (Ne.symm (chargedTripleFin_ne02 q)) w a,
    @chargedIterPartial_Cmul (q+2) 0]
  simp only [map_mul,map_add,map_sub,chargedTripleSpecialize_X2,
    chargedTripleSpecialize_C,sub_self,zero_mul,zero_add]


/-- The actual previously accepted extraction is 1/2 times this
particular derivative jet, not an unstated coefficient convention. -/
theorem chargedTripleExtract_eq_jet (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w H=MvPolynomial.C (1/2 : ℂ)*chargedTripleJet q w 0 1 2 H := by
  rfl

end FQHEResearch
