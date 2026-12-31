import FQHEResearch.ChargedB07Grid
import FQHEResearch.JainA06PairDegree

/-! The raw product excludes every non-designated coincidence.
Its value on the designated pairs is invariant under permutations
of centers and singletons. -/

open MvPolynomial
namespace FQHEResearch.TwoHoles.Grid
open JainA02GroupingShiftBridge

variable {k b : ℕ} {I : Type}

noncomputable def raw (k b : ℕ) : MvPolynomial (V k b) ℂ :=
  ∏ u, ∏ v, (X u-X v)^edges u v

theorem raw_ne (f : V k b → I) :
    rename f (raw k b) ≠ 0 ↔ ∀ u v, f u = f v → merge u = merge v := by
  classical
  simp only [raw,map_prod,map_pow,map_sub,rename_X]
  constructor
  · intro hn u v h
    have he (x y : V k b) (e : f x = f y) : edges x y = 0 := by
      by_contra hm
      apply hn
      apply Finset.prod_eq_zero (Finset.mem_univ x)
      apply Finset.prod_eq_zero (Finset.mem_univ y)
      rw [e,sub_self,zero_pow hm]
    exact (edges_zero _ _).mp ⟨he _ _ h,he _ _ h.symm⟩
  · intro h
    apply Finset.prod_ne_zero_iff.mpr
    intro u _
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    by_cases e : f u = f v
    · rw [((edges_zero _ _).mpr (h _ _ e)).1,pow_zero]; exact one_ne_zero
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun h => e (MvPolynomial.X_injective h)))

noncomputable def grouped (k b : ℕ) : RPoly k b := rename merge (raw k b)

theorem grouped_ne (k b : ℕ) : grouped k b ≠ 0 :=
  (raw_ne merge).mpr (fun _ _ h => h)

def relabel (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin b)) : Equiv.Perm (V k b) :=
  Equiv.sumCongr σ (Equiv.sumCongr σ τ)

theorem edges_relabel (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin b)) (u v : V k b) :
    edges (relabel σ τ u) (relabel σ τ v) = edges u v := by
  rcases u with i|i|t <;> rcases v with j|j|r <;> simp [edges,relabel]

theorem grouped_sym (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin b)) :
    rename (Sum.map σ τ) (grouped k b) = grouped k b := by
  let π := relabel σ τ
  have he (u) : Sum.map σ τ (merge u) = merge (π u) := by
    rcases u with i|i|t <;> rfl
  simp only [grouped,rename_rename,raw,map_prod,map_pow,map_sub,rename_X,
    Function.comp_apply,he]
  refine Fintype.prod_equiv π _ _ fun u => Fintype.prod_equiv π _ _ fun v => ?_
  rw [show edges (π u) (π v) = edges u v from edges_relabel σ τ u v]

end FQHEResearch.TwoHoles.Grid
