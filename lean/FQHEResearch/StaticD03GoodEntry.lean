import FQHEResearch.StaticD03GoodMoment
import FQHEResearch.StaticD03ChartBlock

/-! Positivity from the raw matrix entries, without a rank assumption
or the calculation of any eigenvalues. -/

namespace FQHEResearch.StaticD03.Chart
open Filter Topology
noncomputable section

variable {s : ℕ}

theorem normSq_eventually (o : Orb) : ∀ᶠ n : ℕ in atTop, 0 ≤ normSq o (1/n) := by
  have hp : 0 < normSq o 0 := by rw [normSq_zero]; exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact ((normSq_regular o).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).eventually
    (le_mem_nhds hp)

theorem with_spectators (p : ℕ) (e : StaticD01.Pair s) (S : Finset (Fin s)) :
    Good (fun t x y => contact p (extract x e) (extract y e) t *
      ∏ i ∈ S, spectator x y e i t) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    exact (good_contact p).pull fun x => extract x e
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    by_cases h : i = e.val.1 ∨ i = e.val.2
    · have ht (t : ℝ) (x y : Word s) : spectator x y e i t = 1 := if_pos h
      simpa only [ht, one_mul] using ih
    · have ht (t : ℝ) (x y : Word s) :
          spectator x y e i t = if x i = y i then normSq (x i) t else 0 := if_neg h
      have hg := ih.gate (fun x => x i) (fun t o => normSq o t) normSq_eventually
      simp only [ht]
      convert hg using 1
      funext t x y
      ring

theorem good_labelled (p s : ℕ) : Good (fun t (u v : Word s) => labelled p u v t) :=
  Good.sum (fun e : StaticD01.Pair s => fun t x y =>
    contact p (extract x e) (extract y e) t * ∏ i, spectator x y e i t)
    (fun e => with_spectators p e Finset.univ)

theorem good_entry (p s : ℕ) : Good (fun t (u v : Word s) => entry p u v t) := by
  have hg := (good_labelled p s).combine
    (fun (u : Word s) (σ : Equiv.Perm (Fin s)) => u ∘ σ)
    (fun _ _ σ => exchange p σ)
  have hw : ∀ᶠ _n : ℕ in atTop, 0 ≤ (Nat.factorial s : ℝ)⁻¹ :=
    Eventually.of_forall fun _ => by positivity
  have h := hg.scale (a := fun _ => (Nat.factorial s : ℝ)⁻¹) hw
  simpa only [entry, inv_mul_eq_div] using h

/-- Direct chart construction of a regular block. -/
def orbitalBlock {ι : Type} [Fintype ι] (p : ℕ) (words : ι → Word s)
    (a : ι → ℝ) (ha : Low (lowest words) a)
    (hv : ∃ i ∈ lowest words, a i ≠ 0) : Block ι :=
  block p words a ha hv (good_entry p s ι words)

end
end FQHEResearch.StaticD03.Chart