import FQHEResearch.ChargedB02TripleConstants
import FQHEResearch.ChargedResidueHeadMaps

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

/-- Specialize all three leading particle positions to the SAME
center, retaining every other variable.  This is a ring homomorphism. -/
noncomputable def chargedTripleSpecialize (q : ℕ) (w : ℂ) :
    MvPolynomial (Fin (q+3)) ℂ →+* MvPolynomial (Fin q) ℂ :=
  (chargedResidueHeadSpecialize q w).comp (chargedPairSpecialize (q+1) w)

theorem chargedTripleSpecialize_C (q : ℕ) (w c : ℂ) :
    chargedTripleSpecialize q w (MvPolynomial.C c)=MvPolynomial.C c := by
  simp only [chargedTripleSpecialize,RingHom.comp_apply,chargedPairSpecialize_C,
    chargedResidueHeadSpecialize_C]

theorem chargedTripleSpecialize_X0 (q : ℕ) (w : ℂ) :
    chargedTripleSpecialize q w (MvPolynomial.X 0)=MvPolynomial.C w := by
  simp only [chargedTripleSpecialize,RingHom.comp_apply,chargedPairSpecialize_X_zero,
    chargedResidueHeadSpecialize_C]

theorem chargedTripleSpecialize_X1 (q : ℕ) (w : ℂ) :
    chargedTripleSpecialize q w (MvPolynomial.X (1 : Fin (q+3)))=MvPolynomial.C w := by
  simp only [chargedTripleSpecialize,RingHom.comp_apply,chargedPairSpecialize_X_one,
    chargedResidueHeadSpecialize_C]

theorem chargedTripleSpecialize_X2 (q : ℕ) (w : ℂ) :
    chargedTripleSpecialize q w (MvPolynomial.X (2 : Fin (q+3)))=MvPolynomial.C w := by
  change chargedResidueHeadSpecialize q w
    (chargedPairSpecialize (q+1) w (MvPolynomial.X (0 : Fin (q+1)).succ.succ))=_
  rw [chargedPairSpecialize_X_tail,chargedResidueHeadSpecialize_X_zero]

theorem chargedTripleSpecialize_Xtail (q : ℕ) (w : ℂ) (j : Fin q) :
    chargedTripleSpecialize q w (MvPolynomial.X j.succ.succ.succ)=MvPolynomial.X j := by
  change chargedResidueHeadSpecialize q w
    (chargedPairSpecialize (q+1) w (MvPolynomial.X j.succ.succ.succ))=_
  rw [chargedPairSpecialize_X_tail,chargedResidueHeadSpecialize_X_succ]

theorem chargedTripleSpecialize_rename_tail (q : ℕ) (w : ℂ)
    (p : MvPolynomial (Fin q) ℂ) :
    chargedTripleSpecialize q w (MvPolynomial.rename (fun j : Fin q=>j.succ.succ.succ) p)=p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [chargedTripleSpecialize_C]
  | add p r hp hr => simp only [map_add,hp,hr]
  | mul_X p j hp => simp only [map_mul,MvPolynomial.rename_X,hp,chargedTripleSpecialize_Xtail]

noncomputable def chargedTripleLocalDelta (q : ℕ) : MvPolynomial (Fin (q+3)) ℂ :=
  (MvPolynomial.X 1-MvPolynomial.X 0)*
  (MvPolynomial.X 2-MvPolynomial.X 0)*
  (MvPolynomial.X 2-MvPolynomial.X 1)

/-- The actual coefficient extraction for the lowest alternating
order: ∂_1∂_2²/2 then common-center specialization. This is NOT an
assumption of divisibility or a formal symbolic quotient. -/
noncomputable def chargedTripleExtract (q : ℕ) (w : ℂ)
    (p : MvPolynomial (Fin (q+3)) ℂ) : MvPolynomial (Fin q) ℂ :=
  MvPolynomial.C (1/2 : ℂ)*
    chargedTripleSpecialize q w (chargedPartial (1 : Fin (q+3))
      (chargedPartial (2 : Fin (q+3)) (chargedPartial (2 : Fin (q+3)) p)))

/-- Exact normalization for an arbitrary symbolic spectator H.
No derivatives on H contribute because every lower derivative of
the local Δ vanishes at the triple coincidence. -/
theorem chargedTripleExtract_delta_product (q : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w (chargedTripleLocalDelta q*H)=
      chargedTripleSpecialize q w H := by
  have h01 : (0 : Fin (q+3))≠1 := by
    intro h; have hv := congrArg Fin.val h; change 0=1 at hv; omega
  have h02 : (0 : Fin (q+3))≠2 := by
    intro h; have hv := congrArg Fin.val h; change 0=2 at hv; omega
  have h12 : (1 : Fin (q+3))≠2 := by
    intro h; have hv := congrArg Fin.val h; change 1=2 at hv; omega
  have hz (i : Fin (q+3)) : chargedPartial i 0=0 := by
    simpa using chargedPartial_C i 0
  have ho (i : Fin (q+3)) : chargedPartial i 1=0 := by
    simpa using chargedPartial_C i 1
  have hdneg (i : Fin (q+3)) (p : MvPolynomial (Fin (q+3)) ℂ) : chargedPartial i (-p) = -chargedPartial i p := by
    rw [←zero_sub p,chargedPartial_sub,hz,zero_sub]
  simp only [chargedTripleExtract,chargedTripleLocalDelta,chargedPartial_mul,
    chargedPartial_sub,chargedPartial_add,hdneg,chargedPartial_X,if_pos rfl,if_true,if_false,
    h01,h02,h12,Ne.symm h01,Ne.symm h02,Ne.symm h12,hz,ho,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,zero_sub,sub_zero,
    map_mul,map_add,map_sub,map_neg,map_one,map_zero,
    chargedTripleSpecialize_X0,chargedTripleSpecialize_X1,chargedTripleSpecialize_X2,
    sub_self,neg_zero]
  have hc : (MvPolynomial.C (1/2 : ℂ) : MvPolynomial (Fin q) ℂ)*MvPolynomial.C (2:ℂ)=1 := by
    rw [←map_mul]
    norm_num
  calc
    _ = MvPolynomial.C (1/2 : ℂ)*MvPolynomial.C (2:ℂ)*chargedTripleSpecialize q w H := by
      simp only [map_ofNat]
      ring
    _ = _ := by rw [hc,one_mul]

noncomputable def chargedTripleCross (q : ℕ) : MvPolynomial (Fin (q+3)) ℂ :=
  ∏ j : Fin q,
    ((MvPolynomial.X j.succ.succ.succ-MvPolynomial.X 0)*
    (MvPolynomial.X j.succ.succ.succ-MvPolynomial.X 1)*
    (MvPolynomial.X j.succ.succ.succ-MvPolynomial.X 2))

noncomputable def chargedTripleSpectatorFactor (q : ℕ) : MvPolynomial (Fin (q+3)) ℂ :=
  (chargedTripleCross q)^2*
    (MvPolynomial.rename (fun j : Fin q=>j.succ.succ.succ)
      (chargedVandermonde : MvPolynomial (Fin q) ℂ))^2

/-- Exact decomposition of the global Jastrow at the three head slots. -/
theorem chargedVandermonde_three_heads (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ) =
      chargedTripleLocalDelta q*chargedTripleCross q*
        MvPolynomial.rename (fun j : Fin q=>j.succ.succ.succ)
          (chargedVandermonde : MvPolynomial (Fin q) ℂ) := by
  classical
  rw [chargedVandermonde_two_heads (q+1),chargedVandermonde_head q]
  simp only [chargedPairCross,Fin.prod_univ_succ,map_mul,map_prod,MvPolynomial.rename_rename,
    MvPolynomial.rename_X,Fin.succ_zero_eq_one,Function.comp_def,chargedDifference,map_sub,
    chargedTripleLocalDelta,chargedTripleCross,Finset.prod_mul_distrib]
  have h2 : (1 : Fin (q+2)).succ = (2 : Fin (q+3)) := by apply Fin.ext; rfl
  simp only [h2]
  ring

theorem chargedVandermonde_sq_three_heads (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ)^2 =
      (chargedTripleLocalDelta q)^2*chargedTripleSpectatorFactor q := by
  rw [chargedVandermonde_three_heads]
  unfold chargedTripleSpectatorFactor
  ring

/-- The spectator cross factor is power six per remaining electron. -/
theorem chargedTripleSpecialize_spectator (q : ℕ) (w : ℂ) :
    chargedTripleSpecialize q w (chargedTripleSpectatorFactor q)=
      (∏ j : Fin q,((MvPolynomial.X j : MvPolynomial (Fin q) ℂ)-MvPolynomial.C w)^6)*
      (chargedVandermonde : MvPolynomial (Fin q) ℂ)^2 := by
  classical
  simp only [chargedTripleSpectatorFactor,chargedTripleCross,map_mul,map_pow,map_prod,map_sub,
    chargedTripleSpecialize_X0,chargedTripleSpecialize_X1,chargedTripleSpecialize_X2,
    chargedTripleSpecialize_Xtail,chargedTripleSpecialize_rename_tail]
  have he : (∏ j : Fin q,
      (((MvPolynomial.X j : MvPolynomial (Fin q) ℂ)-MvPolynomial.C w)*
      (MvPolynomial.X j-MvPolynomial.C w)*(MvPolynomial.X j-MvPolynomial.C w)))^2 =
      ∏ j : Fin q,((MvPolynomial.X j : MvPolynomial (Fin q) ℂ)-MvPolynomial.C w)^6 := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j hj
    ring
  rw [he]

end FQHEResearch
