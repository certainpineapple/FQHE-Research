import FQHEResearch.JainA05SingleLiftRead

/-! One E row and four D rows. The first contraction extracts f(w).
The second vanishes because the two left slot factors both need E. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02PhysicalDelta
open JainA05FiveChart JainA05FiveRead JainA05DoublePair JainA05LocalOrders
open JainA05PairSum JainA05PairSweep JainA05PairJet JainA05LocalRows JainA05LocalKernel

variable {p : ℕ}

noncomputable def rows (p : ℕ) (f : Polynomial ℂ) : Fin 5 → Row :=
  Fin.cons (E f) (fun i : Fin 4 => D p (Polynomial.X^i.val))

noncomputable def lift (p : ℕ) (f : Polynomial ℂ) : P 4 := localDet p (rows p f)

theorem rows_nonzero (p : ℕ) (f : Polynomial ℂ) {i : Fin 5} (hi : i ≠ 0) :
    rows p f i = D p (Polynomial.X^(i.val-1)) := by
  cases i using Fin.cases
  · contradiction
  · simp [rows]

theorem weight_zero (p : ℕ) (w : ℂ) (f : Polynomial ℂ) (σ : Perm (Fin 5))
    (hσ : σ 0 ≠ 0) : weight p w (rows p f) σ = 0 := by
  simp [weight,rows_nonzero p f hσ]

theorem tail_eq (p : ℕ) (f : Polynomial ℂ) (σ : Perm (Fin 5)) (hσ : σ 0 = 0) :
    tail (rows p f ∘ σ) = tail (rows p 1 ∘ σ) := by
  funext i
  have hn : σ i.succ.succ ≠ 0 := by
    rw [← hσ]
    exact σ.injective.ne (Fin.succ_ne_zero _)
  simp only [tail,Function.comp_apply,rows_nonzero p _ hn]

theorem first_lift (hp : 1 ≤ p) (w : ℂ) (f : Polynomial ℂ) :
    chargedPowerPairReduction p 3 w (lift p f) =
      f.eval w • chargedPowerPairReduction p 3 w (lift p 1) := by
  rw [lift,lift,first_pair hp,first_pair hp,smul_comm (f.eval w)]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : σ 0 = 0
  · have hn : σ 1 ≠ 0 := by rw [← hσ]; exact σ.injective.ne (by decide)
    rw [tail_eq p f σ hσ,smul_smul]
    congr 1
    rw [weight,weight,hσ,rows_nonzero p f hn,rows_nonzero p 1 hn]
    simp only [rows,Fin.cons_zero,left_E,Polynomial.eval_one]
    ring
  · simp only [weight_zero p _ _ _ hσ,zero_smul,smul_zero]

theorem second_lift (hp : 1 ≤ p) (u v : ℂ) (f : Polynomial ℂ) :
    readTwo p u v (lift p f) = 0 := by
  rw [lift,readTwo_det hp]
  suffices (jetMatrix p u v (rows p f)).det = 0 by
    rw [this,smul_zero]
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  apply mul_eq_zero_of_right
  by_cases h : σ 0 = 0
  · have hi : σ 2 ≠ 0 := by rw [← h]; exact σ.injective.ne (by decide)
    apply Finset.prod_eq_zero (Finset.mem_univ 2)
    simp [jetMatrix,rows_nonzero p f hi]
  · apply Finset.prod_eq_zero (Finset.mem_univ 0)
    simp [jetMatrix,rows_nonzero p f h]

theorem lift_residual (hp : 1 ≤ p) (f : Polynomial ℂ) :
    ∃ Q : P 4, lift p f = Delta 4^(p-1)*Q ∧ Residual Q ∧ rename double Q = 0 := by
  obtain ⟨Q,hQ,hs⟩ := K_division hp (U_le_K 4 p hp (localDet_mem p (rows p f)))
  refine ⟨Q,hQ,hs,?_⟩
  rw [← map_zero (rename (R := ℂ) double),(double_eq_iff p Q 0)]
  intro u v
  rw [← hQ,mul_zero,map_zero]
  exact second_lift hp u v f

end FQHEResearch.JainA05SingleLift
