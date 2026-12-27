import FQHEResearch.JainA05RankStabilityPhase

/-! Paper I, §11. Exact Laplace expansion of the underlying
differential determinant on any separated polynomial input.
Each block is again the ordered differential determinant. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA02OperatorDeterminant JainA02RelativeIdeal

variable {q r N : ℕ}

noncomputable def detOn (R : Fin (N+1) → Row) (H : P N) : P N :=
  operatorDet (fun a i => localRow (R a) i) (List.finRange (N+1)) H

theorem detOn_sum (R : Fin (N+1) → Row) (H : P N) :
    detOn R H = ∑ σ : Perm (Fin (N+1)), parity σ • sweepRows H (R ∘ σ) := rfl

private theorem joined_term (e : Split N q r) (R : Fin (N+1) → Row)
    (B : Fin (N+1) → Row) (A : Perm (Fin (N+1)) → Fin (N+1) → Row)
    (hin : ∀ σ, A σ ∘ inIdx e = (R ∘ σ) ∘ inIdx e)
    (hout : ∀ σ, A σ ∘ outIdx e = (B ∘ σ) ∘ outIdx e)
    (F : P q) (G : P r) (S : BlockRows (N+1) (r+1)) (α : Perm (Fin (r+1)))
    (β : Perm (Fin (q+1))) :
    parity (joined e (S,α,β)) •
      sweepRows (rename (outIdx e) F * rename (inIdx e) G) (A (joined e (S,α,β))) =
    layoutPhase e • orientation S.val •
      (rename (outIdx e) (parity β • sweepRows F ((B ∘ outside e S) ∘ β)) *
       rename (inIdx e) (parity α • sweepRows G ((R ∘ inside S) ∘ α))) := by
  have hi : (R ∘ joined e (S,α,β)) ∘ inIdx e = (R ∘ inside S) ∘ α := by
    funext i
    simp only [Function.comp_apply,inIdx,joined_in]
  have ho : (B ∘ joined e (S,α,β)) ∘ outIdx e = (B ∘ outside e S) ∘ β := by
    funext i
    simp only [Function.comp_apply,outIdx,joined_out]
  rw [parity_joined, sweep_split, hin, hout, hi, ho, map_smul, map_smul, smul_mul_assoc,
    mul_smul_comm]
  simp only [smul_smul]
  congr 1
  ring

theorem assigned_split (e : Split N q r) (R B : Fin (N+1) → Row)
    (A : Perm (Fin (N+1)) → Fin (N+1) → Row)
    (hin : ∀ σ, A σ ∘ inIdx e = (R ∘ σ) ∘ inIdx e)
    (hout : ∀ σ, A σ ∘ outIdx e = (B ∘ σ) ∘ outIdx e) (F : P q) (G : P r) :
    (∑ σ, parity σ • sweepRows (rename (outIdx e) F * rename (inIdx e) G) (A σ)) =
    layoutPhase e • ∑ S : BlockRows (N+1) (r+1), orientation S.val •
      (rename (outIdx e) (detOn (B ∘ outside e S) F) *
       rename (inIdx e) (detOn (R ∘ inside S) G)) := by
  rw [← Equiv.sum_comp (shuffleEquiv e), Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_prod_type, detOn_sum, detOn_sum, map_sum, map_sum, Finset.mul_sum,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun β _ => joined_term e R B A hin hout F G S α β

theorem detOn_split (e : Split N q r) (R : Fin (N+1) → Row) (F : P q) (G : P r) :
    detOn R (rename (outIdx e) F * rename (inIdx e) G) =
    layoutPhase e • ∑ S : BlockRows (N+1) (r+1), orientation S.val •
      (rename (outIdx e) (detOn (R ∘ outside e S) F) *
       rename (inIdx e) (detOn (R ∘ inside S) G)) :=
  assigned_split e R R (fun σ => R ∘ σ) (fun _ => rfl) (fun _ => rfl) F G

theorem coefficient_detOn_split (e : Split N q r) (R : Fin (N+1) → Row)
    (F : P q) (G : P r) (d : Exp q) :
    coefficient e d (detOn R (rename (outIdx e) F * rename (inIdx e) G)) =
    layoutPhase e • ∑ S : BlockRows (N+1) (r+1), orientation S.val •
      coeff d (detOn (R ∘ outside e S) F) • detOn (R ∘ inside S) G := by
  rw [detOn_split, map_smul, map_sum]
  exact congrArg (layoutPhase e • ·) (Finset.sum_congr rfl fun S _ => by
    rw [map_smul, coefficient_pure])

end FQHEResearch.JainA05RankStability.Exterior
