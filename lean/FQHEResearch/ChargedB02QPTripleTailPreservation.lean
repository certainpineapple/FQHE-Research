import FQHEResearch.ChargedB02QPOneHighTrimerPhysical

namespace FQHEResearch
open Polynomial

/-- A spectator polynomial renamed exclusively into other coordinates
is genuinely independent of the physical derivative at i. -/
theorem chargedQPPartial_rename_independent {q t : ℕ}
    (i : Fin (q+1)) (f : Fin t→Fin (q+1)) (hf : ∀ j,f j≠i)
    (P : MvPolynomial (Fin t) ℂ) :
    chargedPartial i (MvPolynomial.rename f P)=0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.rename_C,chargedPartial_C]
  | add P Q hP hQ => simp only [map_add,chargedPartial_add,hP,hQ,add_zero]
  | mul_X P j hP =>
    simp only [map_mul,MvPolynomial.rename_X,chargedPartial_mul,hP,
      chargedPartial_X,if_neg (hf j),zero_mul,mul_zero,add_zero]

theorem chargedSecondRowAt_mul_independent {q : ℕ} (i : Fin (q+1))
    (A B C : ℂ[X]) (P H : MvPolynomial (Fin (q+1)) ℂ)
    (hP : chargedPartial i P=0) :
    chargedSecondRowAt i A B C (P*H)=P*chargedSecondRowAt i A B C H := by
  simp only [chargedSecondRowAt,chargedRowAt_mul_independent i A B P H hP,
    chargedPartial_mul,hP,zero_mul,zero_add]
  ring

private theorem chargedQPTriple_tail_ne0 {q : ℕ} (j : Fin q) :
    j.succ.succ.succ≠(0 : Fin (q+3)) := Fin.succ_ne_zero _

private theorem chargedQPTriple_tail_ne1 {q : ℕ} (j : Fin q) :
    j.succ.succ.succ≠(1 : Fin (q+3)) := by
  intro he
  have hv := congrArg Fin.val he
  change j.val+1+1+1=1 at hv
  omega

private theorem chargedQPTriple_tail_ne2 {q : ℕ} (j : Fin q) :
    j.succ.succ.succ≠(2 : Fin (q+3)) := by
  intro he
  have hv := congrArg Fin.val he
  change j.val+1+1+1=2 at hv
  omega

/-- Actual trimer extraction commutes with multiplication by any
polynomial in the remaining coordinates; in particular the entire
remaining-electron Jastrow is untouched. -/
theorem chargedQPTripleExtract_mul_rename_tail (q : ℕ) (w : ℂ)
    (P : MvPolynomial (Fin q) ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w (MvPolynomial.rename (fun j : Fin q=>j.succ.succ.succ) P*H)=
      P*chargedTripleExtract q w H := by
  have h1 := chargedQPPartial_rename_independent (1 : Fin (q+3))
    (fun j : Fin q=>j.succ.succ.succ) chargedQPTriple_tail_ne1 P
  have h2 := chargedQPPartial_rename_independent (2 : Fin (q+3))
    (fun j : Fin q=>j.succ.succ.succ) chargedQPTriple_tail_ne2 P
  simp only [chargedTripleExtract,chargedPartial_mul,h1,h2,zero_mul,zero_add,
    map_mul,chargedTripleSpecialize_rename_tail]
  ring

/-- Every head row assignment, including two or three highest-shell
rows, preserves the actual tail polynomial as a factor. No one-high
assumption is needed. The exact high-count induction can therefore
discard multi-high blocks using only the lower count on the tail,
even though their new spectator need not be a product of W factors. -/
theorem chargedQPTripleRows_preserve_tail (q : ℕ) (w : ℂ)
    (A B C : Fin 3→ℂ[X]) (P : MvPolynomial (Fin q) ℂ)
    (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w
      (chargedSecondRowAt 0 (A 0) (B 0) (C 0)
        (chargedSecondRowAt 1 (A 1) (B 1) (C 1)
          (chargedSecondRowAt 2 (A 2) (B 2) (C 2)
            (MvPolynomial.rename (fun j : Fin q=>j.succ.succ.succ) P*H))))=
      P*chargedTripleExtract q w
      (chargedSecondRowAt 0 (A 0) (B 0) (C 0)
        (chargedSecondRowAt 1 (A 1) (B 1) (C 1)
          (chargedSecondRowAt 2 (A 2) (B 2) (C 2) H))) := by
  let Q := MvPolynomial.rename (fun j : Fin q=>j.succ.succ.succ) P
  have h0 : chargedPartial (0 : Fin (q+3)) Q=0 :=
    chargedQPPartial_rename_independent 0 _ chargedQPTriple_tail_ne0 P
  have h1 : chargedPartial (1 : Fin (q+3)) Q=0 :=
    chargedQPPartial_rename_independent 1 _ chargedQPTriple_tail_ne1 P
  have h2 : chargedPartial (2 : Fin (q+3)) Q=0 :=
    chargedQPPartial_rename_independent 2 _ chargedQPTriple_tail_ne2 P
  change chargedTripleExtract q w
      (chargedSecondRowAt 0 (A 0) (B 0) (C 0)
        (chargedSecondRowAt 1 (A 1) (B 1) (C 1)
          (chargedSecondRowAt 2 (A 2) (B 2) (C 2) (Q*H))))=_
  rw [chargedSecondRowAt_mul_independent 2 _ _ _ Q H h2,
      chargedSecondRowAt_mul_independent 1 _ _ _ Q _ h1,
      chargedSecondRowAt_mul_independent 0 _ _ _ Q _ h0]
  exact chargedQPTripleExtract_mul_rename_tail q w P _

/-- Exact tail Δ² factor survives ANY trimer head row assignment when
the actual incoming polynomial is Δ² times an arbitrary spectator. -/
theorem chargedQPTripleRows_deltaSq_tail (q : ℕ) (w : ℂ)
    (A B C : Fin 3→ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    ∃ R : MvPolynomial (Fin q) ℂ,
    chargedTripleExtract q w
      (chargedSecondRowAt 0 (A 0) (B 0) (C 0)
        (chargedSecondRowAt 1 (A 1) (B 1) (C 1)
          (chargedSecondRowAt 2 (A 2) (B 2) (C 2)
            ((chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ)^2*H))))=
      (chargedVandermonde : MvPolynomial (Fin q) ℂ)^2*R := by
  let P := (chargedVandermonde : MvPolynomial (Fin q) ℂ)^2
  let S := (chargedTripleLocalDelta q)^2*(chargedTripleCross q)^2*H
  have he : (chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ)^2*H =
      MvPolynomial.rename (fun j : Fin q=>j.succ.succ.succ) P*S := by
    rw [chargedVandermonde_three_heads]
    simp only [P,S,map_pow]
    ring
  rw [he]
  exact ⟨_,chargedQPTripleRows_preserve_tail q w A B C P S⟩

end FQHEResearch
