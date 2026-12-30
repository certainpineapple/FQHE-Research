import FQHEResearch.StaticD03Embedding
import FQHEResearch.StaticD03Core

/-! The retained matrix elements in the embedded three-by-two sector.
The two Kronecker conditions are imposed on the complete spectator
occupation, including upper-level excitations. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {l d e : ℕ}

def contribution (p N A B : ℕ) (keep : Bool) (x y : Five → Orb) :=
  entry p (worldG N) (partK p N A B keep) x y

def clusterEntry (p : ℕ) (u : ι → Word 3) (v : κ → Word 2) (t : ℝ)
    (x y : ι × κ) :=
  Chart.entry p (u x.1) (u y.1) t * (if x.2 = y.2 then metric (v x.2) t else 0) +
  Chart.entry p (v x.2) (v y.2) t * (if x.1 = y.1 then metric (u x.1) t else 0)

theorem core_entry {u : ι → Word 3} {v : κ → Word 2}
    (hu : Basis l d u) (hv : Basis l e v) (a b : ι × κ) :
    ∀ᶠ N : ℕ in atTop, contribution (l+1) N (d+3) (e+2) true
      (join N (u a.1) (v a.2)) (join N (u b.1) (v b.2)) =
      clusterEntry (l+1) u v (1/N) a b := by
  filter_upwards [
    entry_local (l+1) (d+3) (e+2) true _ (u b.1) (hu.degree a.1) rfl,
    entry_local (l+1) (d+3) (e+2) false _ (v b.2) (hv.degree a.2) rfl,
    overlap_local l true (u a.1) (u b.1), overlap_local l false (v a.2) (v b.2),
    eventually_all.mpr fun i => place_eventual true (u a.1 i),
    eventually_all.mpr fun i => place_eventual true (u b.1 i),
    eventually_all.mpr fun i => place_eventual false (v a.2 i),
    eventually_all.mpr fun i => place_eventual false (v b.2 i),
    eventually_ge_atTop (2*(d+e+5))] with N ha hb hc hd hx hy hz hw hN
  have hk := part_tags (l+1) N (d+3) (e+2) (by omega) (by omega)
  have he := factor_entry (l+1) (worldG N) _ _ hk
    (place N true ∘ u a.1) (place N true ∘ u b.1)
    (place N false ∘ v a.2) (place N false ∘ v b.2)
    (fun i => (hx i).2.1) (fun i => (hy i).2.1) (fun i => (hz i).2.1) (fun i => (hw i).2.1)
  rw [ha, hb, hc, hd] at he
  exact he.trans (congrArg₂ (· + ·)
    (congrArg (_ * ·) (metric_sum v hv.separated (1/N) a.2 b.2))
    (congrArg (_ * ·) (metric_sum u hu.separated (1/N) a.1 b.1)))

theorem isolated {p N A B : ℕ} {x y : Five → Orb} (hx : legal N x) (hy : legal N y)
    (hN : A+B < N+2) (h : ¬ (core (N+2) A B (ledger x) ↔ core (N+2) A B (ledger y))) :
    contribution p N A B true x y = 0 := by
  rw [contribution, entry, occupation_eq p (labelled_invariant _ _)]
  refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
  unfold labelled
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_contra hn
  have he := piece_channel (worldG N) (partK p N A B true) (part_momentum p N A B) hN
    hx (show legal N (y ∘ σ) from fun k => hy (σ k)) hn
  rw [ledger_perm] at he
  exact h he

end
end FQHEResearch.StaticD03.Sphere