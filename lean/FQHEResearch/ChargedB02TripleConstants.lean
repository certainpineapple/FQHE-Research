import FQHEResearch.ChargedPairJets
import FQHEResearch.ChargedDeltaHeadFactor
import Mathlib.Tactic.NormNum

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

abbrev ChargedTriplePoly := MvPolynomial (Fin 3) ℂ

noncomputable def chargedTripleMonomial (a b c : ℕ) : ChargedTriplePoly :=
    MvPolynomial.X (0 : Fin 3)^a*MvPolynomial.X (1 : Fin 3)^b*MvPolynomial.X (2 : Fin 3)^c

theorem chargedTripleDelta_three :
    (chargedVandermonde : ChargedTriplePoly) =
      (MvPolynomial.X (1 : Fin 3)-MvPolynomial.X (0 : Fin 3))*
      (MvPolynomial.X (2 : Fin 3)-MvPolynomial.X (0 : Fin 3))*
      (MvPolynomial.X (2 : Fin 3)-MvPolynomial.X (1 : Fin 3)) := by
  classical
  rw [chargedVandermonde_nested]
  norm_num [Fin.prod_univ_succ,chargedDifference,show (0:Fin 3)<1 by decide,
    show (0:Fin 3)<2 by decide,show (1:Fin 3)<2 by decide,show ¬(2:Fin 3)<1 by decide] <;> ring

theorem chargedTripleDeltaSq_expansion :
    (chargedVandermonde : ChargedTriplePoly)^2 =
      MvPolynomial.C (1 : ℂ)*chargedTripleMonomial 4 2 0
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 4 1 1
      + MvPolynomial.C (1 : ℂ)*chargedTripleMonomial 4 0 2
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 3 3 0
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 3 2 1
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 3 1 2
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 3 0 3
      + MvPolynomial.C (1 : ℂ)*chargedTripleMonomial 2 4 0
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 2 3 1
      + MvPolynomial.C (-6 : ℂ)*chargedTripleMonomial 2 2 2
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 2 1 3
      + MvPolynomial.C (1 : ℂ)*chargedTripleMonomial 2 0 4
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 1 4 1
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 1 3 2
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 1 2 3
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 1 1 4
      + MvPolynomial.C (1 : ℂ)*chargedTripleMonomial 0 4 2
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 0 3 3
      + MvPolynomial.C (1 : ℂ)*chargedTripleMonomial 0 2 4 := by
  rw [chargedTripleDelta_three]
  simp only [chargedTripleMonomial,map_one,map_neg,map_ofNat]
  ring

theorem chargedTriplePartial_Cmul (i : Fin 3) (c : ℂ) (H : ChargedTriplePoly) :
    chargedPartial i (MvPolynomial.C c*H)=MvPolynomial.C c*chargedPartial i H := by
  rw [chargedPartial_mul,chargedPartial_C,zero_mul,zero_add]

theorem chargedTriplePartial_zero (a b c : ℕ) :
    chargedPartial (0 : Fin 3) (chargedTripleMonomial a b c) =
      MvPolynomial.C (a:ℂ)*chargedTripleMonomial (a-1) b c := by
  simp only [chargedTripleMonomial,chargedPartial_mul,chargedPartial_Xpow,
    if_pos rfl,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,if_false,if_true,
    mul_zero,zero_add,add_zero,map_natCast]
  ring

theorem chargedTriplePartial_one (a b c : ℕ) :
    chargedPartial (1 : Fin 3) (chargedTripleMonomial a b c) =
      MvPolynomial.C (b:ℂ)*chargedTripleMonomial a (b-1) c := by
  simp only [chargedTripleMonomial,chargedPartial_mul,chargedPartial_Xpow,
    if_pos rfl,show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide,if_false,if_true,
    mul_zero,zero_mul,zero_add,add_zero,map_natCast]
  ring

theorem chargedTriplePartial_two (a b c : ℕ) :
    chargedPartial (2 : Fin 3) (chargedTripleMonomial a b c) =
      MvPolynomial.C (c:ℂ)*chargedTripleMonomial a b (c-1) := by
  simp only [chargedTripleMonomial,chargedPartial_mul,chargedPartial_Xpow,
    if_pos rfl,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,if_false,if_true,
    mul_zero,zero_mul,zero_add,add_zero,map_natCast]
  ring

noncomputable def chargedTripleD12 (i j : Fin 3) (H : ChargedTriplePoly) :
    ChargedTriplePoly :=
  chargedPartial i (chargedPartial j (chargedPartial j H))

/-- The six signed row assignments of (1,∂,∂²), in increasing
coordinate order, not a stipulated scalar. -/
noncomputable def chargedTripleAlt012 (H : ChargedTriplePoly) : ChargedTriplePoly :=
  chargedTripleD12 1 2 H-chargedTripleD12 2 1 H-chargedTripleD12 0 2 H+
    chargedTripleD12 2 0 H+chargedTripleD12 0 1 H-chargedTripleD12 1 0 H

/-- The six signed row assignments of (z∂,∂,∂²). -/
noncomputable def chargedTripleAltE12 (H : ChargedTriplePoly) : ChargedTriplePoly :=
  MvPolynomial.X (0 : Fin 3)*chargedPartial 0 (chargedTripleD12 1 2 H)-
  MvPolynomial.X (0 : Fin 3)*chargedPartial 0 (chargedTripleD12 2 1 H)-
  MvPolynomial.X (1 : Fin 3)*chargedPartial 1 (chargedTripleD12 0 2 H)+
  MvPolynomial.X (1 : Fin 3)*chargedPartial 1 (chargedTripleD12 2 0 H)+
  MvPolynomial.X (2 : Fin 3)*chargedPartial 2 (chargedTripleD12 0 1 H)-
  MvPolynomial.X (2 : Fin 3)*chargedPartial 2 (chargedTripleD12 1 0 H)

private theorem chargedTriple_d0 :
    chargedPartial (0 : Fin 3) ((chargedVandermonde : ChargedTriplePoly)^2)=
      MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 3 2 0
      + MvPolynomial.C (-8 : ℂ)*chargedTripleMonomial 3 1 1
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 3 0 2
      + MvPolynomial.C (-6 : ℂ)*chargedTripleMonomial 2 3 0
      + MvPolynomial.C (6 : ℂ)*chargedTripleMonomial 2 2 1
      + MvPolynomial.C (6 : ℂ)*chargedTripleMonomial 2 1 2
      + MvPolynomial.C (-6 : ℂ)*chargedTripleMonomial 2 0 3
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 1 4 0
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 1 3 1
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 1 2 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 1 1 3
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 1 0 4
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 0 4 1
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 0 3 2
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 0 2 3
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 0 1 4 := by
  rw [chargedTripleDeltaSq_expansion]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_zero]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d00 :
    chargedPartial (0 : Fin 3) (chargedPartial (0 : Fin 3) ((chargedVandermonde : ChargedTriplePoly)^2))=
      MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 2 0
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 2 1 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 0 2
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 1 3 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 1 2 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 1 1 2
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 1 0 3
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 0 4 0
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 0 3 1
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 0 2 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 0 1 3
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 0 0 4 := by
  rw [chargedTriple_d0]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_zero]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d100 :
    chargedTripleD12 1 0 ((chargedVandermonde : ChargedTriplePoly)^2)=
      MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 2 1 0
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 2 0 1
      + MvPolynomial.C (-36 : ℂ)*chargedTripleMonomial 1 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 1 0 2
      + MvPolynomial.C (8 : ℂ)*chargedTripleMonomial 0 3 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 2 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 0 1 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 0 0 3 := by
  unfold chargedTripleD12
  rw [chargedTriple_d00]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_one]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d2100 :
    chargedPartial (2 : Fin 3) (chargedTripleD12 1 0 ((chargedVandermonde : ChargedTriplePoly)^2))=
      MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 2 0 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 0 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 2 0
      + MvPolynomial.C (-48 : ℂ)*chargedTripleMonomial 0 1 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 0 2 := by
  rw [chargedTriple_d100]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_two]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d200 :
    chargedTripleD12 2 0 ((chargedVandermonde : ChargedTriplePoly)^2)=
      MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 2 1 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 2 0 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 1 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 1
      + MvPolynomial.C (-36 : ℂ)*chargedTripleMonomial 1 0 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 0 3 0
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 0 2 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 1 2
      + MvPolynomial.C (8 : ℂ)*chargedTripleMonomial 0 0 3 := by
  unfold chargedTripleD12
  rw [chargedTriple_d00]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_two]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d1200 :
    chargedPartial (1 : Fin 3) (chargedTripleD12 2 0 ((chargedVandermonde : ChargedTriplePoly)^2))=
      MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 2 0 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 0 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 2 0
      + MvPolynomial.C (-48 : ℂ)*chargedTripleMonomial 0 1 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 0 2 := by
  rw [chargedTriple_d200]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_one]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d1 :
    chargedPartial (1 : Fin 3) ((chargedVandermonde : ChargedTriplePoly)^2)=
      MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 4 1 0
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 4 0 1
      + MvPolynomial.C (-6 : ℂ)*chargedTripleMonomial 3 2 0
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 3 1 1
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 3 0 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 2 3 0
      + MvPolynomial.C (6 : ℂ)*chargedTripleMonomial 2 2 1
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 2 1 2
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 2 0 3
      + MvPolynomial.C (-8 : ℂ)*chargedTripleMonomial 1 3 1
      + MvPolynomial.C (6 : ℂ)*chargedTripleMonomial 1 2 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 1 1 3
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 1 0 4
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 0 3 2
      + MvPolynomial.C (-6 : ℂ)*chargedTripleMonomial 0 2 3
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 0 1 4 := by
  rw [chargedTripleDeltaSq_expansion]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_one]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d11 :
    chargedPartial (1 : Fin 3) (chargedPartial (1 : Fin 3) ((chargedVandermonde : ChargedTriplePoly)^2))=
      MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 4 0 0
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 3 1 0
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 3 0 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 2 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 1 1
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 2 0 2
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 1 2 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 1 1 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 1 0 3
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 2 2
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 0 1 3
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 0 0 4 := by
  rw [chargedTriple_d1]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_one]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d011 :
    chargedTripleD12 0 1 ((chargedVandermonde : ChargedTriplePoly)^2)=
      MvPolynomial.C (8 : ℂ)*chargedTripleMonomial 3 0 0
      + MvPolynomial.C (-36 : ℂ)*chargedTripleMonomial 2 1 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 0 1
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 1 0 2
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 0 2 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 1 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 0 0 3 := by
  unfold chargedTripleD12
  rw [chargedTriple_d11]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_zero]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d2011 :
    chargedPartial (2 : Fin 3) (chargedTripleD12 0 1 ((chargedVandermonde : ChargedTriplePoly)^2))=
      MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 0 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 0
      + MvPolynomial.C (-48 : ℂ)*chargedTripleMonomial 1 0 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 0 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 0 1 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 0 2 := by
  rw [chargedTriple_d011]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_two]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d211 :
    chargedTripleD12 2 1 ((chargedVandermonde : ChargedTriplePoly)^2)=
      MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 3 0 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 1 0
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 2 0 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 1 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 1 0 2
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 0 2 1
      + MvPolynomial.C (-36 : ℂ)*chargedTripleMonomial 0 1 2
      + MvPolynomial.C (8 : ℂ)*chargedTripleMonomial 0 0 3 := by
  unfold chargedTripleD12
  rw [chargedTriple_d11]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_two]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d0211 :
    chargedPartial (0 : Fin 3) (chargedTripleD12 2 1 ((chargedVandermonde : ChargedTriplePoly)^2))=
      MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 0 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 0
      + MvPolynomial.C (-48 : ℂ)*chargedTripleMonomial 1 0 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 0 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 0 1 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 0 2 := by
  rw [chargedTriple_d211]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_zero]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d2 :
    chargedPartial (2 : Fin 3) ((chargedVandermonde : ChargedTriplePoly)^2)=
      MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 4 1 0
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 4 0 1
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 3 2 0
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 3 1 1
      + MvPolynomial.C (-6 : ℂ)*chargedTripleMonomial 3 0 2
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 2 3 0
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 2 2 1
      + MvPolynomial.C (6 : ℂ)*chargedTripleMonomial 2 1 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 2 0 3
      + MvPolynomial.C (-2 : ℂ)*chargedTripleMonomial 1 4 0
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 1 3 1
      + MvPolynomial.C (6 : ℂ)*chargedTripleMonomial 1 2 2
      + MvPolynomial.C (-8 : ℂ)*chargedTripleMonomial 1 1 3
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 0 4 1
      + MvPolynomial.C (-6 : ℂ)*chargedTripleMonomial 0 3 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 0 2 3 := by
  rw [chargedTripleDeltaSq_expansion]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_two]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d22 :
    chargedPartial (2 : Fin 3) (chargedPartial (2 : Fin 3) ((chargedVandermonde : ChargedTriplePoly)^2))=
      MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 4 0 0
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 3 1 0
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 3 0 1
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 2 2 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 1 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 0 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 1 3 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 1 2 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 1 1 2
      + MvPolynomial.C (2 : ℂ)*chargedTripleMonomial 0 4 0
      + MvPolynomial.C (-12 : ℂ)*chargedTripleMonomial 0 3 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 2 2 := by
  rw [chargedTriple_d2]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_two]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d022 :
    chargedTripleD12 0 2 ((chargedVandermonde : ChargedTriplePoly)^2)=
      MvPolynomial.C (8 : ℂ)*chargedTripleMonomial 3 0 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 1 0
      + MvPolynomial.C (-36 : ℂ)*chargedTripleMonomial 2 0 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 1 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 1
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 0 2
      + MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 0 3 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 2 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 0 1 2 := by
  unfold chargedTripleD12
  rw [chargedTriple_d22]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_zero]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d1022 :
    chargedPartial (1 : Fin 3) (chargedTripleD12 0 2 ((chargedVandermonde : ChargedTriplePoly)^2))=
      MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 0 0
      + MvPolynomial.C (-48 : ℂ)*chargedTripleMonomial 1 1 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 0 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 0 1 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 0 0 2 := by
  rw [chargedTriple_d022]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_one]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d122 :
    chargedTripleD12 1 2 ((chargedVandermonde : ChargedTriplePoly)^2)=
      MvPolynomial.C (4 : ℂ)*chargedTripleMonomial 3 0 0
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 2 1 0
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 0 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 1 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 1 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 1 0 2
      + MvPolynomial.C (8 : ℂ)*chargedTripleMonomial 0 3 0
      + MvPolynomial.C (-36 : ℂ)*chargedTripleMonomial 0 2 1
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 0 1 2 := by
  unfold chargedTripleD12
  rw [chargedTriple_d22]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_one]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

private theorem chargedTriple_d0122 :
    chargedPartial (0 : Fin 3) (chargedTripleD12 1 2 ((chargedVandermonde : ChargedTriplePoly)^2))=
      MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 2 0 0
      + MvPolynomial.C (-48 : ℂ)*chargedTripleMonomial 1 1 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 1 0 1
      + MvPolynomial.C (12 : ℂ)*chargedTripleMonomial 0 2 0
      + MvPolynomial.C (24 : ℂ)*chargedTripleMonomial 0 1 1
      + MvPolynomial.C (-24 : ℂ)*chargedTripleMonomial 0 0 2 := by
  rw [chargedTriple_d122]
  simp only [chargedPartial_add,chargedTriplePartial_Cmul,chargedTriplePartial_zero]
  norm_num [chargedTripleMonomial,map_natCast,map_neg,map_ofNat] <;> ring

/-- Literal first original Eq7/L96 normalization. -/
theorem chargedTriple_132 :
    chargedTripleAlt012 ((chargedVandermonde : ChargedTriplePoly)^2) =
      MvPolynomial.C (132 : ℂ)*(chargedVandermonde : ChargedTriplePoly) := by
  simp only [chargedTripleAlt012]
  rw [chargedTriple_d122,chargedTriple_d211,chargedTriple_d022,chargedTriple_d200,chargedTriple_d011,chargedTriple_d100]
  simp only [chargedTripleDelta_three,chargedTripleMonomial,map_one,map_neg,map_ofNat]
  ring

/-- Literal second original Eq7/L96 normalization. -/
theorem chargedTriple_108 :
    chargedTripleAltE12 ((chargedVandermonde : ChargedTriplePoly)^2) =
      MvPolynomial.C (108 : ℂ)*(chargedVandermonde : ChargedTriplePoly) := by
  simp only [chargedTripleAltE12]
  rw [chargedTriple_d0122,chargedTriple_d0211,chargedTriple_d1022,chargedTriple_d1200,chargedTriple_d2011,chargedTriple_d2100]
  simp only [chargedTripleDelta_three,chargedTripleMonomial,map_one,map_neg,map_ofNat]
  ring

end FQHEResearch
