import FQHEResearch.ChargedB03Selection

/-! The leading polynomial with all spectators fixed. This
formulation also allows the spectators to coincide. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02GroupingShiftBridge
open JainA05PairMap JainA02FiveShiftFactors

variable {N m n k s : ℕ}

def Probe (m : ℕ) (Q : P N) : Prop :=
  ∀ (e : Fin 6 ↪ Fin (N+1)) (z : Fin (N+1) → ℂ) (c : ℂ), (∀ i, z (e i) = c) →
    ∃ S : P 5, Six.Seed S ∧ Six.test (m+1) (Delta 5 ^ m * S) = 0 ∧
      ∀ u : Fin (N+1) → ℂ, (∀ l, l ∉ Set.range e → u l = 0) →
        eval (u ∘ e) S = (line z u Q).coeff 18

theorem Six.eval_fuse (w : Fin 3 → ℂ) (F : P 5) :
    eval w (fuse F) = eval ![0,0,w 0,w 0,w 1,w 2] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [fuse]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf,eval_X]
    congr 1
    fin_cases i <;> simp [fuse]

theorem Probe.matches {Q : P N} (H : Probe m Q)
    {f : Fin (N+1) → Site k s} (hf : Paired f)
    {T : RPoly k s} (ht : rename f Q = Eq14GroupedFactor k s*T) : Matches m T := by
  intro q z hz
  obtain ⟨e,he,ho⟩ := q.select hf
  have he' (l) : f (e l) = q.six l := congrFun he l
  obtain ⟨S,hs,hb,hu⟩ := H e (z ∘ f) (z (.inl q.i)) (by
    intro l
    rw [Function.comp_apply,he',q.six_equal hz])
  refine ⟨S,hs,hb,fun w => ?_⟩
  rw [← ht,line_rename,Six.eval_fuse,← hu (q.velocity 0 (w 0) (w 1) (w 2) ∘ f) (fun l hl => ho l hl _ _ _ _)]
  congr 2
  funext l
  simp only [Function.comp_apply,he',Sites.six_velocity]

theorem contact_of_probe {f : P (2*n)}
    (H : ∀ Q, f = Delta (2*n)^m*Q → Probe m Q) : Contact n (m+1) f := by
  intro Q he k h _ _ u hu T ht L
  exact ((H Q he).matches hu ht).exchange L

end FQHEResearch.SingleHole
