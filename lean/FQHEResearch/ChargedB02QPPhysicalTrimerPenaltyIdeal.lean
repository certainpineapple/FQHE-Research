import FQHEResearch.ChargedB02QPPhysicalQuadraticBridge
import FQHEResearch.JainA02PhysicalH0

namespace FQHEResearch
open scoped BigOperators
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert JainA02PhysicalH0

/-- Head three-electron cluster in the actual N=q+2 sphere Hilbert
space. The previously verified relative ideal uses the same anchor. -/
def chargedQPHeadTriple (q : ℕ) : Finset (Fin (q+3)) := {0,1,2}

private theorem chargedQPTripleJet_zero_poly (q : ℕ) (w : ℂ) (a b c : ℕ) :
    chargedTripleJet q w a b c 0=0 := by
  have h := chargedTripleJet_Cmul q w a b c 0 (0 : MvPolynomial (Fin (q+3)) ℂ)
  simpa using h

private theorem chargedQPTripleJet_relFactor_zero1 (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ)
    (hH : ∀ i j k,i+j+k<a+b+c→chargedTripleJet q w i j k H=0) :
    chargedTripleJet q w a b c
      ((MvPolynomial.X (1 : Fin (q+3))-MvPolynomial.X 0)*H)=0 := by
  have he : ((MvPolynomial.X (1 : Fin (q+3))-MvPolynomial.X 0)*H)=
      (MvPolynomial.X 1-MvPolynomial.C w)*H-(MvPolynomial.X 0-MvPolynomial.C w)*H := by ring
  rw [he,chargedTripleJet_sub]
  cases a <;> cases b <;>
    simp (disch := omega) only [chargedTripleJet_zero0,chargedTripleJet_zero1,
      chargedTripleJet_succ0,chargedTripleJet_succ1,hH,mul_zero,zero_sub,sub_zero,neg_zero]

private theorem chargedQPTripleJet_relFactor_zero2 (q : ℕ) (w : ℂ) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ)
    (hH : ∀ i j k,i+j+k<a+b+c→chargedTripleJet q w i j k H=0) :
    chargedTripleJet q w a b c
      ((MvPolynomial.X (2 : Fin (q+3))-MvPolynomial.X 0)*H)=0 := by
  have he : ((MvPolynomial.X (2 : Fin (q+3))-MvPolynomial.X 0)*H)=
      (MvPolynomial.X 2-MvPolynomial.C w)*H-(MvPolynomial.X 0-MvPolynomial.C w)*H := by ring
  rw [he,chargedTripleJet_sub]
  cases a <;> cases c <;>
    simp (disch := omega) only [chargedTripleJet_zero0,chargedTripleJet_zero2,
      chargedTripleJet_succ0,chargedTripleJet_succ2,hH,mul_zero,zero_sub,sub_zero,neg_zero]

/-- Every c-fold product of actual relative differences has zero jet
of smaller total order, with arbitrary polynomial spectator H. -/
theorem chargedQPTripleJet_relativeGenerator_zero (q t : ℕ) (w : ℂ)
    (r : Fin t→{i // i∈chargedQPHeadTriple q}) (a b c : ℕ)
    (H : MvPolynomial (Fin (q+3)) ℂ) (h : a+b+c<t) :
    chargedTripleJet q w a b c
      (relativeGenerator (0 : Fin (q+3)) (chargedQPHeadTriple q) r*H)=0 := by
  classical
  induction t generalizing a b c H with
  | zero => omega
  | succ t ih =>
    let R := relativeGenerator (0 : Fin (q+3)) (chargedQPHeadTriple q) (Fin.tail r)*H
    have he : relativeGenerator (0 : Fin (q+3)) (chargedQPHeadTriple q) r*H=
        diff (0 : Fin (q+3)) (r 0).val*R := by
      unfold relativeGenerator R
      rw [Fin.prod_univ_succ]
      simp only [relativeGenerator,Fin.tail,mul_assoc]
    rw [he]
    have hmem : (r 0).val=0 ∨ (r 0).val=1 ∨ (r 0).val=2 := by
      have hp := (r 0).prop
      simpa only [chargedQPHeadTriple,Finset.mem_insert,Finset.mem_singleton] using hp
    rcases hmem with h0|h1|h2
    · rw [h0]
      simp only [diff,sub_self,zero_mul,chargedQPTripleJet_zero_poly]
    · rw [h1]
      apply chargedQPTripleJet_relFactor_zero1
      intro i j k hj
      exact ih (Fin.tail r) i j k H (by omega)
    · rw [h2]
      apply chargedQPTripleJet_relFactor_zero2
      intro i j k hj
      exact ih (Fin.tail r) i j k H (by omega)

/-- The actual trimer readout kills the genuine order-five relative
ideal, including arbitrary ideal coefficients. This is the exact
forbidden angular momentum filtration of the original positive term. -/
theorem chargedQPTripleExtract_relativeIdeal_zero (q : ℕ) (w : ℂ)
    (P : MvPolynomial (Fin (q+3)) ℂ)
    (hP : P∈relativeIdeal (0 : Fin (q+3)) (chargedQPHeadTriple q) 5) :
    chargedTripleExtract q w P=0 := by
  classical
  have hstrong : ∀ H : MvPolynomial (Fin (q+3)) ℂ,chargedTripleJet q w 0 1 2 (P*H)=0 := by
    unfold relativeIdeal at hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨r,rfl⟩ := hP
      intro H
      exact chargedQPTripleJet_relativeGenerator_zero q 5 w r 0 1 2 H (by decide)
    | zero => intro H; simp only [zero_mul,chargedQPTripleJet_zero_poly]
    | add P Q hP hQ hI hJ =>
      intro H
      rw [add_mul,chargedTripleJet_add,hI H,hJ H,add_zero]
    | smul r P hP hI =>
      intro H
      change chargedTripleJet q w 0 1 2 ((r*P)*H)=0
      rw [mul_comm r P,mul_assoc]
      exact hI (r*H)
  rw [chargedTripleExtract_eq_jet]
  have hz : chargedTripleJet q w 0 1 2 P=0 := by simpa only [mul_one] using hstrong 1
  rw [hz,mul_zero]

/-- Literal actual positive trimer angular projector has zero readout
on every physical flux state in its kernel, at every center. The
projector/relative-ideal equivalence is the previously verified
physical A02 theorem, reused with cutoff five and head cluster. -/
theorem chargedQPPhysicalTrimerPenalty_zero_extract (q M : ℕ)
    (f : FluxSpace (q+2) M)
    (hf : lowProjector (chargedQPHeadTriple q) 5 (physicalEquiv (q+2) M f)=0)
    (w : ℂ) : chargedTripleExtract q w f.val=0 := by
  have hm : (0 : Fin (q+3))∈chargedQPHeadTriple q := by simp [chargedQPHeadTriple]
  exact chargedQPTripleExtract_relativeIdeal_zero q w f.val
    ((lowProjector_zero_iff (chargedQPHeadTriple q) 0 hm 5 f).mp hf)

end FQHEResearch
