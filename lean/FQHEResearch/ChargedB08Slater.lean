import FQHEResearch.ChargedB08Mode
import FQHEResearch.ChargedB01PowerLiteralSphereInput

/-! Mixed-level Slater determinants. The Jastrow power is multiplied
before taking the normalized many-particle orthogonal projection. -/

namespace FQHEResearch.Promotion
open JainSphereChart JainSphereProjectionActual

variable {p q m : ℕ}

abbrev State (q : ℕ) := MvPolynomial (Fin (q+1)) ℂ
abbrev Output (p q m : ℕ) := Fin (q+1) → Fin (p*q+m+1)

def input (π : chargedPowerCopies p (q+1)) (i : Fin (q+1)) : Fin (p*q+1) :=
  ⟨chargedPowerInputExponent π i, Nat.lt_succ_of_le (chargedPowerInputExponent_bound π i)⟩

noncomputable def matrix (W : Fin (q+1) → Row (p*q) m)
    (π : chargedPowerCopies p (q+1)) (j : Output p q m) :
    Matrix (Fin (q+1)) (Fin (q+1)) ℂ :=
  Matrix.of fun r i => W r (input π i) (j i)

noncomputable def slater (p : ℕ) (W : Fin (q+1) → Row (p*q) m) : State q :=
  ∑ j : Output p q m, MvPolynomial.monomial (chargedExponentVector fun i => (j i).val)
    (∑ π : chargedPowerCopies p (q+1), chargedPowerCopySign π * (matrix W π j).det)

noncomputable def wave (p : ℕ) (w : Fin (q+1) → Mode m)
    (x φ : Fin (q+1) → ℝ) : ℂ :=
  (chargedB01SphereVandermonde q x φ)^p *
    (Matrix.of fun r i => (w r).spinor (x i) (φ i)).det

noncomputable def coeff (w : Fin (q+1) → Mode m) (j : Output p q m) : ℂ :=
  chargedB01TensorIntegral (q+1) (fun x φ =>
    star (∏ i, hol (p*q+m-(j i).val) (j i).val (x i) (φ i)) * wave p w x φ) /
      ∏ i, chartInner (hol (p*q+m-(j i).val) (j i).val)
        (hol (p*q+m-(j i).val) (j i).val)

noncomputable def projected (p : ℕ) (w : Fin (q+1) → Mode m) : State q :=
  ∑ j : Output p q m, MvPolynomial.monomial (chargedExponentVector fun i => (j i).val)
    (coeff w j)

abbrev Labels (p q : ℕ) := chargedPowerCopies p (q+1) × Equiv.Perm (Fin (q+1))

noncomputable def weight (l : Labels p q) : ℂ :=
  chargedPowerCopySign l.1 * ((Equiv.Perm.sign l.2 : ℤ):ℂ)

theorem wave_expand (w : Fin (q+1) → Mode m) (x φ : Fin (q+1) → ℝ) :
    wave p w x φ = ∑ l : Labels p q, weight l * ∏ i,
      chartMode ((w (l.2 i)).R (p*q) (input l.1 i))
        ((w (l.2 i)).S (input l.1 i)) ((w (l.2 i)).K (input l.1 i)) (x i) (φ i) := by
  rw [wave,chargedB01SphereVandermonde_power,Matrix.det_apply,Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro π _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [weight,Matrix.of_apply,Units.smul_def,zsmul_eq_mul,← Mode.mul,
    Finset.prod_mul_distrib,input]
  ring

theorem coeff_eq (w : Fin (q+1) → Mode m) (j : Output p q m) :
    coeff w j = ∑ π : chargedPowerCopies p (q+1),
      chargedPowerCopySign π * (matrix (fun r => (w r).row (p*q)) π j).det := by
  unfold coeff
  simp_rw [wave_expand]
  rw [chargedB01TensorProjection_integral,Fintype.sum_prod_type]
  simp only [weight,Matrix.det_apply,Units.smul_def,zsmul_eq_mul,matrix,
    Matrix.of_apply,Mode.row,Finset.mul_sum,mul_assoc]

theorem projected_eq (w : Fin (q+1) → Mode m) :
    projected p w = slater p (fun r => (w r).row (p*q)) := by
  simp only [projected,slater,coeff_eq]

end FQHEResearch.Promotion
