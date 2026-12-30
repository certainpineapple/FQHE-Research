import FQHEResearch.ChargedB03Velocity

/-! Apply the low-order calculation before any of the remaining
singletons are placed. This keeps the exterior factors independent
during the extraction of the six-body jet. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02Eq15MixedFactor

theorem line_rename {I J : Type} (f : I → J) (z u : J → ℂ) (F : MvPolynomial I ℂ) :
    line z u (rename f F) = line (z ∘ f) (u ∘ f) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [line]
  | add F G hF hG => rw [map_add,map_add,hF,hG,map_add]
  | mul_X F i hF => rw [map_mul,map_mul,hF,map_mul,rename_X]; simp [line]

variable {k s h : ℕ} {T : RPoly k s} {q : Sites k s} {z : Point k s}

theorem Sites.pinned (L : Layer h T) (hz : q.joined z) (m : ℕ) :
    Pinned (fun a b x y => (line z (q.velocity a b x y) T).coeff m) := by
  have hf (r : Fin s) (u : Point k s) (h1 : z (.inl q.i) = z (.inr r))
      (h2 : u (.inl q.i) = u (.inr r)) (h3 : u (.inl q.j) = u (.inr r)) :
      line z u T = 0 := by
    let f := collapseCenterPair q.i q.j r
    have he (v : Point k s) (hi : v (.inl q.i) = v (.inr r))
        (hj : v (.inl q.j) = v (.inr r)) : v ∘ f = v := by
      funext l
      cases l with
      | inr _ => rfl
      | inl l =>
        by_cases hl : l = q.i ∨ l = q.j
        · rcases hl with h|h <;> simp [f,collapseCenterPair,h,hi,hj]
        simp [f,collapseCenterPair,hl]
    have h0 := line_rename f z u T
    rw [he z h1 (hz.1.symm.trans h1),he u h2 h3] at h0
    unfold f at h0
    rw [L.five _ _ q.ij r,map_zero] at h0
    exact h0.symm
  constructor
  · intro a b x y
    let σ := Equiv.swap q.i q.j
    let f := Sum.map σ (id : Fin s → Fin s)
    have he : z ∘ f = z := by
      funext l
      cases l with
      | inr _ => rfl
      | inl l =>
        by_cases hi : l = q.i
        · simp [f,σ,hi,hz.1]
        by_cases hj : l = q.j
        · simp [f,σ,hj,hz.1]
        simp [f,σ,Equiv.swap_apply_of_ne_of_ne hi hj]
    have hu : q.velocity a b x y ∘ f = q.velocity b a x y := by
      funext l
      cases l with
      | inr _ => rfl
      | inl l =>
        by_cases hi : l = q.i
        · simp [f,σ,hi,velocity,q.ij.symm]
        by_cases hj : l = q.j
        · simp [f,σ,hj,velocity,q.ij.symm]
        simp [f,σ,velocity,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
    have heq := line_rename f z (q.velocity a b x y) T
    rw [he,hu] at heq
    unfold f at heq
    rw [L.sym] at heq
    rw [heq]
  · intro v y
    rw [hf q.t (q.velocity v v v y) hz.2.1 (by simp [velocity]) (by simp [velocity,q.ij.symm])]
    simp
  · intro v x
    rw [hf q.u (q.velocity v v x v) hz.2.2 (by simp [velocity,q.tu.symm]) (by simp [velocity,q.ij.symm,q.tu.symm])]
    simp

theorem Sites.jet (L : Layer h T) (hz : q.joined z) :
    ∃ A B : ℂ, ∀ v x y, let F := line z (q.velocity 0 v x y) T
      F.coeff 0 = 0 ∧ F.coeff 1 = 0 ∧ F.coeff 2 = A*v^2+B*(v*x+v*y-2*x*y) := by
  obtain ⟨h1,h2⟩ := line_jets z q.velocity q.first T
  obtain ⟨A,B,he⟩ := (Sites.pinned L hz 2).second h2
  refine ⟨A,B,fun v x y => ⟨?_,(Sites.pinned L hz 1).first h1 _ _ _,he v x y⟩⟩
  have h0 := (Sites.pinned L hz 0).left 0 0
  simpa only [line_zero] using h0

end FQHEResearch.SingleHole
