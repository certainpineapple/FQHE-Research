import FQHEResearch.StaticD06Cells
import FQHEResearch.StaticD06CenterMass

/-! A contact row decomposes orthogonally by the internal degree of
the spectator. The first two cells can have missing spin components. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

theorem arity_bound : ∀ c, arity c ≤ 2 := by decide

theorem padded_sum {M q : ℕ} (hq : q ≤ M+2) (c : Spin) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range (outgoing M q c+1), g k) =
    ∑ r ∈ Finset.range (M+4-q+1), if 2 ≤ r + arity c then g (r + arity c - 2) else 0 := by
  rw [← Finset.sum_filter]
  have hc := arity_bound c
  unfold outgoing
  refine Finset.sum_bij (fun k _ => k+2-arity c) ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter,Finset.mem_range]
    intros
    omega
  · simp only [Finset.mem_range]
    intros
    omega
  · intro r hr
    simp only [Finset.mem_filter,Finset.mem_range] at hr
    refine ⟨r+arity c-2,Finset.mem_range.mpr (by omega),by dsimp; omega⟩
  · intro k hk
    congr 1
    dsimp
    omega

theorem row_mass {M q : ℕ} {F : Wave 4} {e : Edge} {c : Spin} {i : Channel}
    (hq : q ≤ M+2) (hf : Relative 4 (outgoing M q c) (outputRow e q c i F)) :
    fockMass (outgoing M q c) (outputRow e q c i F) =
    ∑ r ∈ Finset.range (M+4-q+1),
      (oscillatorWeight 0 (M+4-q-r) : ℝ) * spectator r c *
        ‖transform q (fun b => readCell e M q r F b c) i‖^2 := by
  rw [centered_parseval hf (output_center e q c i F),padded_sum hq c]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold spectator
  split_ifs with hc
  · rw [show outgoing M q c - (r+arity c-2) = M+4-q-r by unfold outgoing; omega,
      cell_output e M q r F c i hc,ketWeight,show oscillatorWeight 1 0 = 1 from rfl,
      mul_one,show ∀ n, oscillatorWeight 2 n = oscillatorWeight 1 n from fun _ => rfl,
      Nat.cast_mul]
  · simp

theorem sum_cellCost {M q : ℕ} {F : Wave 4} {e : Edge} (p : ℕ)
    (hq : q ≤ M+2) (hf : ∀ c i, Relative 4 (outgoing M q c) (outputRow e q c i F)) :
    (∑ c, ∑ i, scale p * jetFactor p q i *
      fockMass (outgoing M q c) (outputRow e q c i F)) =
    ∑ r ∈ Finset.range (M+4-q+1), cellCost p M q r (readCell e M q r F) := by
  simp only [cellCost,spinEnergy,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm (s := Finset.range _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row_mass hq (hf c i),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end FQHEResearch.StaticD06
