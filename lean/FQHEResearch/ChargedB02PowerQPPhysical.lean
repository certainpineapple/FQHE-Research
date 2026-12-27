import FQHEResearch.ChargedB02PowerQPIntegral

namespace FQHEResearch.PowerQP
open Polynomial JainSphereChart JainSphereProjectionActual

/-- A common bounded spinor lift. The lower rows are exactly the two
filled shells in the Eq. 6 coordinates. In the upper rows C is the
specified monomial. Their lower coefficients may vary arbitrarily. -/
def PhysicalRows {c a : ℕ} (P m : ℕ) (U V W : ChargedQPLabel c a → ℂ[X]) : Prop :=
  (∀ r, Bounds m (U r) (V r) (W r)) ∧
  ∃ Ahi Bhi : Fin a → ℂ[X], ∀ r,
    chargedQPSecondPhysicalA ((P+m+2:ℕ):ℂ) (U r) (V r) (W r) =
      chargedQPLabelA c a (P:ℂ) Ahi r ∧
    chargedQPSecondPhysicalB ((P+m+2:ℕ):ℂ) (U r) (V r) (W r) =
      chargedQPLabelB c a Bhi r ∧
    chargedB02HighestC (U r) (V r) (W r) = chargedQPLabelC c a r

theorem physicalRows_exists (P n d : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    {c : ℕ} (hc : c=(n-2-d)+2) :
    ∃ U V W : ChargedQPLabel c (n+3-d) → ℂ[X], PhysicalRows P (n-2-d) U V W := by
  subst c
  obtain ⟨F0,F1,F2,hF⟩ := chargedQPPhysicalHighBasis_exists n d hd hn
  obtain ⟨U,V,W,h⟩ := chargedQPLabelQuadraticPhysical_exists P (n-2-d) (n+3-d) F0 F1 F2
    (fun i=>⟨(hF i).1,(hF i).2.1,(hF i).2.2.1⟩) (fun i=>(hF i).2.2.2)
  exact ⟨U,V,W,(fun r=>⟨(h r).1,(h r).2.1,(h r).2.2.1⟩),_,_,fun r=>(h r).2.2.2⟩

/-- A single choice of A,B works for all input tensors and all complete
orders of the differential operators. The normalization comes from the
quadratic one-particle integral in each slot. -/
theorem physical_scaled {c a q : ℕ} (s m : ℕ)
    (U V W : ChargedQPLabel c a → ℂ[X]) (h : PhysicalRows (s*q) m U V W) :
    ∃ Ahi Bhi : Fin a → ℂ[X],
    ∀ (T : (Fin (q+1)→ChargedQPLabel c a)→ℂ) (l : List (Fin (q+1))),
      l.Nodup → (∀ i,i∈l) →
      MvPolynomial.C ((chargedQPQuadraticDen (s*q+m))^(q+1))*
        actualProjection s m U V W T =
        chargedQPProjectOnList (chargedQPLabelA c a ((s*q:ℕ):ℂ) Ahi)
          (chargedQPLabelB c a Bhi) (chargedQPLabelC c a) T l (chargedVandermonde^s) := by
  obtain ⟨hb,Ahi,Bhi,hr⟩ := h
  refine ⟨Ahi,Bhi,?_⟩
  intro T l hn hall
  let P := s*q
  let A := chargedQPLabelA c a (P:ℂ) Ahi
  let B := chargedQPLabelB c a Bhi
  let C₀ := chargedQPLabelC c a
  have hrow (r : ChargedQPLabel c a) (k : ℕ) (hk : k≤P) :
      (chargedQPRowAction (A r) (B r) (C₀ r) (X^k)).natDegree≤P+m := by
    dsimp only [A,B,C₀,P]
    rw [←(hr r).1,←(hr r).2.1,←(hr r).2.2]
    exact chargedQPSecondPhysicalRow_degree P m k (U r) (V r) (W r) hk
      (hb r).1 (hb r).2.1 (hb r).2.2
  have hW (r : ChargedQPLabel c a) (k : ℕ) (j : Fin (P+m+1)) (hk : k≤P) :
      chargedQPQuadraticDen (P+m)*chargedQPPhysicalLabelCoeff (P+m) U V W r k j=
        (chargedQPRowAction (A r) (B r) (C₀ r) (X^k)).coeff j.val := by
    dsimp only [A,B,C₀,P]
    rw [←(hr r).1,←(hr r).2.1,←(hr r).2.2]
    exact chargedQPPhysicalLabelCoeff_scaled P m U V W hb r k hk j
  rw [actualProjection_eq s m U V W hb]
  exact chargedPowerPhysicalTensorPolynomial_scaled A B C₀ T l hn hall le_rfl hrow _ _ hW

/-- Linear extension of the literal product-sphere integrals to
occupation amplitudes. -/
noncomputable def integralMap {q b c a : ℕ} (s m : ℕ)
    (T : chargedB02HighIndex b a→(Fin (q+1)→ChargedQPLabel c a)→ℂ)
    (U V W : ChargedQPLabel c a→ℂ[X]) :
    (chargedB02HighIndex b a→ℂ)→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ :=
  chargedB02Superpose fun S=>actualProjection s m U V W (T S)

theorem physical_recover {m a c b r h : ℕ} (s : ℕ)
    (T : chargedB02HighIndex b a→(Fin (r+3*h+1)→ChargedQPLabel c a)→ℂ)
    (D : MvPolynomial (Fin (r+3*h+1)) ℂ→ₗ[ℂ](chargedB02HighIndex b a→ℂ))
    (hD : ∀ Ahi Bhi : Fin a→ℂ[X],∀ f : chargedB02HighIndex b a→ℂ,
      D (∑ S,MvPolynomial.C (f S)*
        chargedQPProjectOnList (chargedQPLabelA c a ((s*(r+3*h):ℕ):ℂ) Ahi)
          (chargedQPLabelB c a Bhi) (chargedQPLabelC c a) (T S)
          (chargedQPTrimerList r h) (chargedVandermonde^s))=f)
    (U V W : ChargedQPLabel c a→ℂ[X]) (hUV : PhysicalRows (s*(r+3*h)) m U V W) :
    let flux := s*(r+3*h)+m
    Function.LeftInverse ((chargedQPQuadraticDen flux)^(r+3*h+1) • D)
      (integralMap s m T U V W) ∧
    Module.finrank ℂ (LinearMap.range (integralMap s m T U V W))=Nat.choose a b := by
  obtain ⟨Ahi,Bhi,hproj⟩ := physical_scaled (q:=r+3*h) s m U V W hUV
  refine chargedB02ScaledRecovery _ D _ ?_
  intro f
  have hp := chargedB02QPTrimerList_perm r h
  refine Eq.trans (congrArg D ?_) (hD Ahi Bhi f)
  exact chargedB02Superpose_scale
    (fun S=>actualProjection s m U V W (T S))
    (fun S=>chargedQPProjectOnList (chargedQPLabelA c a ((s*(r+3*h):ℕ):ℂ) Ahi)
      (chargedQPLabelB c a Bhi) (chargedQPLabelC c a) (T S)
      (chargedQPTrimerList r h) (chargedVandermonde^s)) _
    (fun S=>hproj (T S) _ (hp.nodup_iff.mpr (List.nodup_finRange _))
      (fun i=>hp.mem_iff.mpr (by simp))) f

end FQHEResearch.PowerQP
