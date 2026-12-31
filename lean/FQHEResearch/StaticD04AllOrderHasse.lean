import FQHEResearch.StaticD04AllOrderJet

/-! Hasse (coefficient) derivative of the physical pair shift.
The entire polynomial coefficient is retained, with no factorial
ambiguity or limit hypothesis. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section
variable {s : ℕ}

def pairHassePoint (i j : Fin s) (k : Fin s) : Polynomial (P s) :=
  if k=i then Polynomial.C (X k)-Polynomial.X
  else if k=j then Polynomial.C (X k)+Polynomial.X
  else Polynomial.C (X k)

def pairHasse (i j : Fin s) : P s →+* Polynomial (P s) :=
  eval₂Hom (Polynomial.C.comp MvPolynomial.C) (pairHassePoint i j)

def pairHasseJet (i j : Fin s) (a : ℕ) (f : P s) : P s :=
  (pairHasse i j f).coeff a

theorem pairOrd_hasse (i j : Fin s) (z : Fin s→ℂ) (f : P s) :
    pairOrd i j z f = (pairHasse i j f).map (pairCenterEval i j z) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pairOrd,pairHasse,pairCenterEval]
  | add f g hf hg => simp [map_add,hf,hg]
  | mul_X f k hf =>
    have hX : pairOrd i j z (X k) =
        (pairHasse i j (X k)).map (pairCenterEval i j z) := by
      simp only [pairOrd,pairHasse,eval₂Hom_X',pairPointOrd,pairHassePoint]
      split_ifs <;> simp_all [pairCenterEval]
    rw [map_mul,map_mul,Polynomial.map_mul,hf,hX]

theorem pairOrdJet_hasse (i j : Fin s) (z : Fin s→ℂ) (a : ℕ) (f : P s) :
    pairOrdJet i j z a f = pairCenterEval i j z (pairHasseJet i j a f) := by
  rw [pairOrdJet,pairOrd_hasse,Polynomial.coeff_map,pairHasseJet]

theorem pairHasseJet_add (i j : Fin s) (a : ℕ) (f g : P s) :
    pairHasseJet i j a (f+g)=pairHasseJet i j a f+pairHasseJet i j a g := by
  simp [pairHasseJet]

theorem pairHasseJet_scale (i j : Fin s) (a : ℕ) (c : ℂ) (f : P s) :
    pairHasseJet i j a (C c*f)=C c*pairHasseJet i j a f := by
  simp [pairHasseJet,pairHasse,Polynomial.coeff_C_mul]

theorem pairHasseJet_factor {i j : Fin s} {a : ℕ} {f : P s}
    (hf : pairHasse i j f=Polynomial.C f) (g : P s) :
    pairHasseJet i j a (f*g)=f*pairHasseJet i j a g := by
  simp [pairHasseJet,map_mul,hf,Polynomial.coeff_C_mul]

theorem pairHasseJet_factor_pow {i j : Fin s} {a : ℕ} {f : P s}
    (hf : pairHasse i j f=Polynomial.C f) (g : P s) (m : ℕ) :
    pairHasseJet i j a (f^m*g)=f^m*pairHasseJet i j a g := by
  apply pairHasseJet_factor
  rw [map_pow,hf,map_pow]

end
end FQHEResearch.StaticD05
