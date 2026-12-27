import FQHEResearch.JainA05RankStabilityOrdinary
import FQHEResearch.JainA05Detector

namespace FQHEResearch.JainA10Probe
open Polynomial JainA02RelativeIdeal JainA05RankStability.Exterior JainA05Detector
open JainA05LocalRows JainA05RowSweep JainA05RowProducts

variable {q p : ℕ}

/-- The shifted weight counts A-monomials with +1 and B-monomials
with +0. It handles a constant derivative row without truncating −1. -/
def Bound (R : Row) (w : ℕ) : Prop :=
  (R.1 ≠ 0 → R.1.natDegree < w) ∧ R.2.natDegree ≤ w

noncomputable def rowPiece (R : Row) (j : ℕ) : Row :=
  (if j = 0 then 0 else monomial (j-1) (R.1.coeff (j-1)), monomial j (R.2.coeff j))

theorem rowPiece_grade (R : Row) (j : ℕ) : RowGrade (rowPiece R j) j := by
  constructor
  · intro k hk
    by_cases hj : j = 0
    · simp [rowPiece,hj] at hk
    by_cases he : j-1 = k
    · omega
    · simp [rowPiece,hj,coeff_monomial,he,Ne.symm he] at hk
  · intro k hk
    by_contra he
    simp [rowPiece,coeff_monomial,he,Ne.symm he] at hk

theorem rowPiece_sum (R : Row) (w : ℕ) (h : Bound R w) :
    (∑ j ∈ Finset.range (w+1), rowPiece R j) = R := by
  apply Prod.ext
  · rw [Prod.fst_sum,Finset.sum_range_succ']
    simp only [rowPiece,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_true,add_zero]
    by_cases hz : R.1 = 0
    · simp [hz]
    exact (R.1.as_sum_range' w (h.1 hz)).symm
  · rw [Prod.snd_sum]
    exact (R.2.as_sum_range' (w+1) (Nat.lt_succ_of_le h.2)).symm

theorem det_bound (hp : 1 ≤ p) (r : Fin (q+1) → Row) (w : Fin (q+1) → ℕ)
    (hr : ∀ i, Bound (r i) (w i)) {D : ℕ}
    (hD : (∑ i, w i) + p*(q+1).choose 2 ≤ D+(q+1)) :
    (localDet p r).totalDegree ≤ D := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro d hd
  have hn := MvPolynomial.mem_support_iff.mp hd
  let F := (JainA05Alternant.exchange q p).compMultilinearMap
    (sweepRows ((chargedVandermonde : P q)^p))
  have he : (fun i => ∑ j ∈ Finset.range (w i + 1), rowPiece (r i) j) = r :=
    funext fun i => rowPiece_sum _ _ (hr i)
  rw [JainA05Alternant.localDet_exchange hp] at hn
  change MvPolynomial.coeff d (F r) ≠ 0 at hn
  rw [← he,F.map_sum_finset (α := fun _ => ℕ)
    (fun i j => rowPiece (r i) j) (fun i => Finset.range (w i+1)),MvPolynomial.coeff_sum] at hn
  obtain ⟨b,hb,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hle : ∑ i, b i ≤ ∑ i, w i :=
    Finset.sum_le_sum fun i _ =>
      Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i))
  have hv : MvPolynomial.coeff d (localDet p (fun i => rowPiece (r i) (b i))) ≠ 0 := by
    rw [JainA05Alternant.localDet_exchange hp]
    exact hne
  have hg := localDet_coeff_grade p _ b (fun i => rowPiece_grade _ _) d hv
  change d.degree ≤ D
  rw [degree_eq_sum]
  omega

end FQHEResearch.JainA10Probe
