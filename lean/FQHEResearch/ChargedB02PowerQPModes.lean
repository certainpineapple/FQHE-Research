import FQHEResearch.ChargedB02PowerQPRecovery

namespace FQHEResearch.PowerQP
open Polynomial JainSphereChart JainSphereProjectionActual

/-!
The B.4 input uses one conjugate spinor. For the branch with a third
shell, replace that input by the three components ū², ūv̄ and v̄².
Their coefficients are the same U,V,W for every occupied Slater.
-/

abbrev Mode (D : ℕ) := Fin 3 × Fin (D+3)

noncomputable def component {I : Type*} (U V W : I → ℂ[X]) (r : I) (b : Fin 3) : ℂ[X] :=
  ![U r,V r,W r] b

noncomputable def amplitude {I : Type*} (D : ℕ)
    (U V W : I → ℂ[X]) (r : I) (k : ℕ) (l : Mode D) : ℂ :=
  (component U V W r l.1 * X^k).coeff l.2.val

noncomputable def mode (D : ℕ) (l : Mode D) (x φ : ℝ) : ℂ :=
  star (hol (2-l.1.val) l.1.val x φ) * hol (D+2-l.2.val) l.2.val x φ

def modeR (D : ℕ) (l : Mode D) : ℕ := 2-l.1.val+(D+2-l.2.val)
def modeS (D : ℕ) (l : Mode D) : ℕ := l.1.val+l.2.val
def modeK (D : ℕ) (l : Mode D) : ℤ := -(l.1.val:ℤ)+l.2.val

theorem mode_exact (D : ℕ) (l : Mode D) (x φ : ℝ) :
    chartMode (modeR D l) (modeS D l) (modeK D l) x φ = mode D l x φ := by
  simp only [mode,hol,chartMode_conj,chartMode_mul,modeR,modeS,modeK]

theorem labelCoeff_sum {I : Type*} (D : ℕ)
    (U V W : I → ℂ[X]) (r : I) (k : ℕ) (j : Fin (D+1)) :
    chargedQPPhysicalLabelCoeff D U V W r k j =
      ∑ l : Mode D, amplitude D U V W r k l * chargedQPQuadraticBasisCoeff D l.2.val l.1.val j := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  rfl

noncomputable def spinor (m : ℕ) (U V W : ℂ[X]) (x φ : ℝ) : ℂ :=
  star (hol 2 0 x φ)*chargedB01HomogeneousEval (m+2) U x φ +
  star (hol 1 1 x φ)*chargedB01HomogeneousEval (m+2) V x φ +
  star (hol 0 2 x φ)*chargedB01HomogeneousEval (m+2) W x φ

def Bounds (m : ℕ) (U V W : ℂ[X]) : Prop :=
  chargedCoeffBound (m+3) U ∧ chargedCoeffBound (m+3) V ∧ chargedCoeffBound (m+3) W

theorem spinor_sum {I : Type*} (P m k : ℕ) (hk : k ≤ P)
    (U V W : I → ℂ[X]) (r : I) (hb : Bounds m (U r) (V r) (W r)) (x φ : ℝ) :
    (∑ l : Mode (P+m), amplitude (P+m) U V W r k l * mode (P+m) l x φ) =
      spinor m (U r) (V r) (W r) x φ * hol (P-k) k x φ := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  have he (p : ℂ[X]) (hp : chargedCoeffBound (m+3) p) (c : ℂ) :
      (∑ i : Fin (P+m+3), (p*X^k).coeff i.val*
        (c*hol (P+m+2-i.val) i.val x φ)) =
      c*chargedB01HomogeneousEval (m+2) p x φ * hol (P-k) k x φ := by
    rw [mul_assoc,←chargedB01HomogeneousEval_mul_X _ _ _ hk _
      ((chargedQP_degree_iff_coeff (m+2) p).2 hp),show m+2+P=P+m+2 by omega]
    unfold chargedB01HomogeneousEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  unfold spinor
  rw [add_mul,add_mul,←he _ hb.1,←he _ hb.2.1,←he _ hb.2.2]
  rfl

end FQHEResearch.PowerQP
