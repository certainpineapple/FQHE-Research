import FQHEResearch.ChargedF05Permanent
import FQHEResearch.ChargedF05PowerGradient
import FQHEResearch.ChargedF05Parameters
import FQHEResearch.ChargedF05Divide

/-! Apply the principal-symbol formula to the actual two-copy rows. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows
variable {n k j : ℕ}

def multiplier (p r : ℕ) : ℂ := -c p * ((r:ℂ)+1)

def lifted (i : Fin (n+1)) (W : Uni) : Twin (n+1) :=
  chargedLiftRow (chargedDoubleSlot (n+1) i 0) W

def system (p n : ℕ) (q : Chart k j) : First (Twin (n+1)) (Fin (n+1)) where
  P := gen q (n+1)
  row i := chargedPowerResidueLocalRow 1 (c p) (W q) (N q p) i 1
  coeff i r := C (multiplier p r) *
    (lifted i (W q) *
      (X (chargedDoubleSlot (n+1) i 0) : Twin (n+1))^r)
  diff i f g := by
    simp only [chargedPowerResidueLocalRow,one_ne_zero,if_false,chargedPowerClearedMixed,
      chargedPartial_sub]
    ring
  leibniz i r f := by
    simp only [chargedPowerResidueLocalRow,one_ne_zero,if_false,chargedPowerClearedMixed,
      chargedPartial_mul,grad,if_pos,lifted,multiplier,map_mul,map_neg]
    ring!

theorem seq_rows (p : ℕ) (q : Chart k j) (l : List (Fin (n+1))) (f : Twin (n+1)) :
    sequence (system p n q) l f = chargedPowerResidueRows 1 (c p) (W q) (N q p) 1 l f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (system p n q).row i (sequence (system p n q) l f) = _
    rw [ih]
    rfl

theorem diag_lift (i : Fin (n+1)) (f : Uni) :
    diag (n+1) (chargedLiftRow (chargedDoubleSlot (n+1) i 0) f) = chargedLiftRow i f := by
  induction f using Polynomial.induction_on' with
  | add f g h e => simp only [chargedLiftRow,Polynomial.eval₂_add,map_add] at *; rw [h,e]
  | monomial m a =>
    simp [diag,chargedLiftRow,Polynomial.eval₂_monomial,chargedDoubleDiag_slot]
    exact MvPolynomial.rename_C _ _

theorem lift_W (q : Chart k j) (i : Fin (n+1)) :
    chargedLiftRow i (W q) = ∏ l, (X i - C (q.w l)) := by
  simp [W,chargedLiftRow,Polynomial.eval₂_finset_prod]

def orbit (d : Fin n → ℕ) : V n :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, (X i : V n) ^ d (σ i)

theorem principal (p : ℕ) (q : Chart k j) (d : Fin (n+1) → ℕ) :
    diag (n+1) (permSum (system p n q) id d) =
      C (∏ i, multiplier p (d i)) * (wall (n+1) q * orbit d) := by
  rw [permSum,map_sum,orbit,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have h (i : Fin (n+1)) : diag (n+1) ((system p n q).coeff i (d (σ i))) =
      C (multiplier p (d (σ i))) * ((∏ l, (X i - C (q.w l))) * X i ^ d (σ i)) := by
    simp only [system,map_mul,map_pow]
    unfold lifted
    erw [diag_lift,lift_W]
    simp [diag,chargedDoubleDiag_slot]
  simp only [id_eq,map_prod,h,Finset.prod_mul_distrib]
  have he : (∏ i, multiplier p (d (σ i))) = ∏ i, multiplier p (d i) :=
    Equiv.prod_comp σ (fun i => multiplier p (d i))
  rw [← map_prod,he,map_prod,wall,Fintype.prod_prod_type]
  rfl

end FQHEResearch.OrbitalWindow.Mark
