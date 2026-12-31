import FQHEResearch.StaticD05PairPowerWindow
import FQHEResearch.StaticD05Pair

/-! Assemble one common admissible lift from actual relative-polynomial
pieces. Multiplying every cyclotron pattern by an extra guiding
polynomial and summing lifts preserves the exact lowest input. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

variable {n M d : ℕ} {x y f : P n} {F G : Wave n}

theorem factorWave_lifts (hf : Relative n d f) (hF : F ∈ Lifts M x) :
    factorWave f F ∈ Lifts (d+M) (f*x) := by
  refine ⟨?_,fun s => ?_⟩
  · change f * F (fun _ => false) = f*x
    rw [hF.1]
  · change Relative n ((d+M)+bars s) (f*F s)
    rw [Nat.add_assoc]
    exact hf.mul (hF.2 s)

theorem add_lifts_same_degree (hF : F ∈ Lifts M x) (hG : G ∈ Lifts M y) :
    F+G ∈ Lifts M (x+y) := by
  exact ⟨by simp only [Pi.add_apply,hF.1,hG.1],fun s => (hF.2 s).add (hG.2 s)⟩

theorem sum_lifts_same_degree {T : Type*} (S : Finset T)
    (x : T → P n) (F : T → Wave n) (h : ∀ a ∈ S, F a ∈ Lifts M (x a)) :
    (∑ a ∈ S,F a) ∈ Lifts M (∑ a ∈ S,x a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨rfl,fun s => Relative.zero (n := n) (M+bars s)⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact add_lifts_same_degree (h _ (Finset.mem_insert_self _ _))
      (ih (fun b hb => h _ (Finset.mem_insert_of_mem hb)))

theorem scalar_lifts (c : ℂ) (hF : F ∈ Lifts M x) :
    factorWave (C c) F ∈ Lifts M (C c*x) := by
  simpa only [zero_add] using factorWave_lifts (Relative.const (n := n) c) hF

theorem boost_factorWave (i j : Fin n) (l : ℕ) (f : P n) (F : Wave n) :
    boost i j l (factorWave f F) = factorWave f (boost i j l F) := by
  funext s
  simp only [boost,factorWave]
  ring

end
end FQHEResearch.StaticD05
