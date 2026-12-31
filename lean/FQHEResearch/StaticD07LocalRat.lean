import FQHEResearch.StaticD07TensorForm
import FQHEResearch.StaticD07OrbitalRat

/-! Rationality of planar energies and of both minimizing lifts, proved
directly from the complete Slater chart for any cutoff. -/

namespace FQHEResearch.StaticD07
open StaticD03 StaticD03.Chart
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

structure RationalBlock (A : Block ι) : Prop where
  input : ∀ i, FromQ (A.input i)
  weight : ∀ i, FromQ (A.metric 0 i)
  energy : ∃ K : ι → ι → ℝ, (∀ i j, FromQ (K i j)) ∧ A.contact 0 = fun x => bil K x x

namespace RationalBlock

theorem of_sector {n l d : ℕ} {f : Plane.P (n+1)} (A : Chart.Sector l d f ι)
    (hf : FromQ.integral f) (hi : Chart.Input l d f) : RationalBlock A.localBlock :=
  ⟨FromQ.input_rat A hf hi,fun i => FromQ.metric_rat (A.words i),
    fun i j => entry (l+1) (A.words i) (A.words j) 0,
    fun _ _ => FromQ.entry_rat _ _ _, rfl⟩

variable {A : Block ι} {B : Block κ} (hA : RationalBlock A) (hB : RationalBlock B)
    (hs : Strict (A.contact 0))

include hA

theorem mass_rat {x : ι → ℝ} (hx : ∀ i, FromQ (x i)) : FromQ (mass (A.metric 0) x) :=
  FromQ.sum fun i => (hA.weight i).mul ((hx i).pow 2)

theorem cost_rat {x : ι → ℝ} (hx : ∀ i, FromQ (x i)) : FromQ (A.contact 0 x) := by
  obtain ⟨K,hK,he⟩ := hA.energy
  rw [he]
  exact FromQ.sum fun i => FromQ.sum fun j => ((hx i).mul (hK i j)).mul (hx j)

include hs

theorem single_rat {x} (hx : x ∈ fixed A.low A.input)
    (hm : minimum (A.contact 0) (fixed A.low A.input) = A.contact 0 x) :
    ∀ i, FromQ (x i) := by
  obtain ⟨K,hK,he⟩ := hA.energy
  have hq := A.planar.nonneg
  have ht (y) (hy : y ∈ fixed A.low A.input) : A.contact 0 x ≤ A.contact 0 y :=
    hm.symm.le.trans (minimum_le (fun _ _ => hq _) hy)
  rw [he] at hq hs ht
  exact minimizer_fromQ K hK hq hs hA.input hx ht

include hB

theorem joint_rat {x} (hx : x ∈ Block.allowed A B)
    (hm : minimum (Block.internal A B 0) (Block.allowed A B) = Block.internal A B 0 x) :
    ∀ i j, FromQ (x i j) := by
  classical
  obtain ⟨K,hK,he⟩ := hA.energy
  obtain ⟨T,hT,ht⟩ := hB.energy
  have hq : ∀ z, 0 ≤ Block.internal A B 0 z :=
    (joint_form A.planar B.planar A.metric_pos B.metric_pos).nonneg
  refine product_fromQ K T _ _ hK hT hA.weight hB.weight hA.input hB.input ?_ hq
    (Block.internal_strict _ _ hs) hx ?_
  · rw [Block.internal, he, ht]
  exact fun y hy => hm.symm.le.trans (minimum_le (fun _ _ => hq _) hy)

end RationalBlock
end
end FQHEResearch.StaticD07
