import FQHEResearch.StaticD03ChartContact
import Mathlib.GroupTheory.Perm.Sign

/-! Orbital occupation sums in the same normalization as series_clusters.
A Slater or permanent is the signed sum over assignments divided by √(s!).
For repeated occupations its norm includes the stabilizer order. -/

namespace FQHEResearch.StaticD03.Chart
open Filter Topology
noncomputable section

abbrev Word (s : ℕ) := Fin s → Orb

variable {s : ℕ}

def repetitions (x : Word s) :=
  Fintype.card {π : Equiv.Perm (Fin s) // x ∘ π = x}

theorem repetitions_pos (x : Word s) : 0 < repetitions x := by
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨Equiv.refl _, rfl⟩⟩

def metric (x : Word s) (t : ℝ) : ℝ :=
  repetitions x * ∏ i, normSq (x i) t

theorem metric_zero (x : Word s) :
    metric x 0 = repetitions x * ∏ i, (Nat.factorial (x i).2 : ℝ) := by
  simp [metric, normSq_zero]

theorem metric_pos (x : Word s) : 0 < metric x 0 := by
  rw [metric_zero]
  exact mul_pos (Nat.cast_pos.mpr (repetitions_pos _))
    (Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem metric_regular (x : Word s) : ContinuousAt (metric x) 0 := by
  unfold ContinuousAt metric
  exact tendsto_const_nhds.mul (tendsto_finset_prod _ fun i _ => (normSq_regular _).tendsto)

def spectator (x y : Word s) (e : StaticD01.Pair s) (i : Fin s) (t : ℝ) :=
  if i = e.val.1 ∨ i = e.val.2 then 1 else
    if x i = y i then normSq (x i) t else 0

def extract (x : Word s) (e : StaticD01.Pair s) : Pair := (x e.val.1, x e.val.2)

def labelled (p : ℕ) (x y : Word s) (t : ℝ) :=
  ∑ e : StaticD01.Pair s, contact p (extract x e) (extract y e) t *
    ∏ i, spectator x y e i t

theorem labelled_regular (p : ℕ) (x y : Word s) : ContinuousAt (labelled p x y) 0 := by
  have hs (e : StaticD01.Pair s) (i : Fin s) : ContinuousAt (spectator x y e i) 0 := by
    unfold spectator
    split_ifs <;> first | exact continuousAt_const | exact normSq_regular _
  unfold ContinuousAt labelled
  exact tendsto_finset_sum _ fun e _ => (contact_regular _ _ _).tendsto.mul
    (tendsto_finset_prod _ fun i _ => (hs e i).tendsto)

def exchange (p : ℕ) (π : Equiv.Perm (Fin s)) : ℝ :=
  ((Equiv.Perm.sign π : ℤ) : ℝ) ^ (p-1)

def entry (p : ℕ) (x y : Word s) (t : ℝ) :=
  (∑ σ : Equiv.Perm (Fin s), ∑ τ : Equiv.Perm (Fin s), exchange p σ * exchange p τ *
    labelled p (x ∘ σ) (y ∘ τ) t) / Nat.factorial s

theorem entry_regular (p : ℕ) (x y : Word s) : ContinuousAt (entry p x y) 0 := by
  unfold ContinuousAt entry
  exact (tendsto_finset_sum _ fun _ _ => tendsto_finset_sum _ fun _ _ =>
    tendsto_const_nhds.mul (labelled_regular _ _ _).tendsto).div_const _

theorem entry_limit (p : ℕ) (x y : Word s) :
    Tendsto (fun n : ℕ => entry p x y (1/n)) atTop (𝓝 (entry p x y 0)) :=
  (entry_regular _ _ _).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat

end
end FQHEResearch.StaticD03.Chart