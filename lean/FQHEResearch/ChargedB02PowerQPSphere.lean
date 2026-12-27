import FQHEResearch.ChargedB02PowerQPPhysical

namespace FQHEResearch.PowerQP
open Polynomial

/-- Particle, shell and actual flux counts, existence of physical lifts,
and one explicit left inverse valid for every such common lift. -/
def SphereStatement (s n d : ℕ) {b c q : ℕ}
    (T : chargedB02HighIndex b (n+3-d)→(Fin (q+1)→ChargedQPLabel c (n+3-d))→ℂ)
    (D : MvPolynomial (Fin (q+1)) ℂ→ₗ[ℂ](chargedB02HighIndex b (n+3-d)→ℂ)) : Prop :=
  let m := n-2-d
  let P := s*(2*n-1)
  q+1=2*n ∧ c=m+2 ∧ b=2*d ∧
  (∃ U V W : ChargedQPLabel c (n+3-d)→ℂ[X], PhysicalRows P m U V W) ∧
  ∀ U V W : ChargedQPLabel c (n+3-d)→ℂ[X], PhysicalRows P m U V W →
    Function.LeftInverse ((chargedQPQuadraticDen (P+m))^(2*n) • D)
      (integralMap s m T U V W) ∧
    Module.finrank ℂ (LinearMap.range (integralMap s m T U V W))=Nat.choose (n+3-d) (2*d)

theorem sphere_of_grid (s n d : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    {b c r h : ℕ} (hc : c=(n-2-d)+2) (hb : b=2*d) (hq : r+3*h+1=2*n)
    (T : chargedB02HighIndex b (n+3-d)→(Fin (r+3*h+1)→ChargedQPLabel c (n+3-d))→ℂ)
    (D : MvPolynomial (Fin (r+3*h+1)) ℂ→ₗ[ℂ](chargedB02HighIndex b (n+3-d)→ℂ))
    (hD : ∀ Ahi Bhi : Fin (n+3-d)→ℂ[X],∀ f : chargedB02HighIndex b (n+3-d)→ℂ,
      D (∑ S,MvPolynomial.C (f S)*
        chargedQPProjectOnList (chargedQPLabelA c (n+3-d) (originalP s n) Ahi)
          (chargedQPLabelB c (n+3-d) Bhi) (chargedQPLabelC c (n+3-d)) (T S)
          (chargedQPTrimerList r h) (chargedVandermonde^s))=f) :
    SphereStatement s n d T D := by
  refine ⟨hq,hc,hb,physicalRows_exists _ n d hd hn hc,?_⟩
  intro U V W hUV
  have hi : 2*n-1=r+3*h := by omega
  unfold originalP at hD
  rw [hi] at hD hUV
  obtain ⟨hleft,hdim⟩ := physical_recover (r:=r) (h:=h) s T D hD U V W hUV
  refine ⟨?_,?_⟩
  · simpa only [hi,hq] using hleft
  · rw [hdim,hb]

/-- B.11 for every positive Jastrow exponent, including n = 3d.
For s ≥ 3 the left inverse uses a sequential trimer coefficient
(see trimer_local), so the normalization differs from B.5–B.10.
The input and output of the LLL projection are unchanged. -/
theorem sphere (s n d : ℕ) (hs : 1≤s) (hd : 1≤d) (hn : 3*d≤n) :
    let P := originalP s n
    (n=3*d → SphereStatement s n d
      (chargedB02QPAllTensors (2*d-1) (n+3-d))
      (allDecoder s (2*d-1) (n+3-d) P)) ∧
    (3*d<n → SphereStatement s n d
      (chargedB02QPMixedTensors (n-3*d-1) (2*d) (n+3-d))
      (mixedDecoder s (n-3*d-1) (2*d) (n+3-d) P)) := by
  constructor
  · intro he
    apply sphere_of_grid s n d hd hn (r:=2) (h:=2*d-1) (by omega) (by omega) (by omega)
    intro Ahi Bhi f
    exact (recovery s n d hs hd hn Ahi Bhi).1 he f
  · intro he
    apply sphere_of_grid s n d hd hn (r:=2*(n-3*d-1)+1) (h:=2*d)
      (by omega) (by omega) (by omega)
    intro Ahi Bhi f
    exact (recovery s n d hs hd hn Ahi Bhi).2 he f

end FQHEResearch.PowerQP
