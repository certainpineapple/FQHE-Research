import FQHEResearch.StaticD05ActualPairRowBinding

/-! Exact all-orders D.2 jet readout. In contrast to the p=1,2
readout, every holomorphic index and all three anti-indices are
retained, without using the first-order pairJetDerive shortcut. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD01 MvPolynomial
noncomputable section
variable {s : ℕ}

def pairPointOrd (i j : Fin s) (z : Fin s → ℂ) (k : Fin s) : Polynomial ℂ :=
  if k=i then Polynomial.C (z i)-Polynomial.X
  else if k=j then Polynomial.C (z i)+Polynomial.X
  else Polynomial.C (z k)

def pairOrd (i j : Fin s) (z : Fin s → ℂ) : P s →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (pairPointOrd i j z)

theorem atPair_map (i j : Fin s) (z : Fin s → ℂ) (f : P s) :
    atPair i j z f = (pairOrd i j z f).map (Polynomial.C : ℂ →+* Polynomial ℂ) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [atPair,pairOrd]
  | add f g hf hg => simp [map_add,hf,hg]
  | mul_X f k hf =>
    have hX : atPair i j z (X k) =
        (pairOrd i j z (X k)).map (Polynomial.C : ℂ →+* Polynomial ℂ) := by
      simp only [atPair,pairOrd,eval₂Hom_X',point,pairPointOrd]
      split_ifs <;> simp [StaticD01.Plane.c]
    rw [map_mul,map_mul,Polynomial.map_mul,hf,hX]

/-- Actual holomorphic jet, with no restriction on a. -/
def pairOrdJet (i j : Fin s) (z : Fin s → ℂ) (a : ℕ) (f : P s) : ℂ :=
  (pairOrd i j z f).coeff a

theorem atPair_all_jet (i j : Fin s) (z : Fin s → ℂ) (a : ℕ) (f : P s) :
    (atPair i j z f).coeff a = Polynomial.C (pairOrdJet i j z a f) := by
  rw [atPair_map,Polynomial.coeff_map,pairOrdJet]

theorem pairOrdJet_add (i j : Fin s) (z : Fin s → ℂ) (a : ℕ) (f g : P s) :
    pairOrdJet i j z a (f+g)=pairOrdJet i j z a f+pairOrdJet i j z a g := by
  simp [pairOrdJet]

theorem pairOrdJet_scale (i j : Fin s) (z : Fin s → ℂ) (a : ℕ) (c : ℂ) (f : P s) :
    pairOrdJet i j z a (C c*f)=c*pairOrdJet i j z a f := by
  simp [pairOrdJet,pairOrd,Polynomial.coeff_C_mul]

theorem pair_series_all_jet (i j : Fin s) (F : Wave s) (b : Pattern s)
    (z : Fin s → ℂ) (a : ℕ) :
    let V := fun f => pairOrdJet i j z a f
    let w := star (z i)
    (series i j F b z).coeff a =
      Polynomial.C (V (regular i j F b)+w*V (leftBar i j F b)+
        w*V (rightBar i j F b)+w*w*V (F (setPair i j b true true))) +
      Polynomial.C (V (rightBar i j F b)-V (leftBar i j F b))*Polynomial.X -
      Polynomial.C (V (F (setPair i j b true true)))*Polynomial.X^2 := by
  dsimp only
  unfold series
  simp only [StaticD01.Plane.c,
    ← map_sub (Polynomial.C : Polynomial ℂ →+* Series ℂ),
    ← map_add (Polynomial.C : Polynomial ℂ →+* Series ℂ),
    ← map_mul (Polynomial.C : Polynomial ℂ →+* Series ℂ),
    Polynomial.coeff_add,Polynomial.coeff_C_mul,atPair_all_jet]
  simp only [map_add,map_sub,map_mul]
  ring

theorem pair_series_all_coeff (i j : Fin s) (F : Wave s) (b : Pattern s)
    (z : Fin s → ℂ) (a c : ℕ) :
    let V := fun f => pairOrdJet i j z a f
    let w := star (z i)
    ((series i j F b z).coeff a).coeff c =
      if c=0 then V (regular i j F b)+w*V (leftBar i j F b)+
        w*V (rightBar i j F b)+w*w*V (F (setPair i j b true true))
      else if c=1 then V (rightBar i j F b)-V (leftBar i j F b)
      else if c=2 then -V (F (setPair i j b true true))
      else 0 := by
  dsimp only
  rw [pair_series_all_jet]
  cases c with
  | zero => simp [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
      Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_X_pow]
  | succ c =>
    cases c with
    | zero => simp [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
        Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_X_pow]
    | succ c =>
      cases c with
      | zero => simp [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
          Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_X_pow]
      | succ c =>
        simp [Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
          Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_X_pow]

end
end FQHEResearch.StaticD05
