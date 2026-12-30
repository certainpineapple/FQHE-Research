import FQHEResearch.ChargedB03Jets

/-! Center symmetry and the five-body zeros pin down the quadratic
jet of T with one stationary center. -/

namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02Eq15MixedFactor

structure Pinned (f : Four) : Prop where
  swap : ∀ u v x y, f u v x y = f v u x y
  left : ∀ v y, f v v v y = 0
  right : ∀ v x, f v v x v = 0

theorem Pinned.first {f : Four} (H : Pinned f) (h : First f) :
    ∀ v x y, f 0 v x y = 0 := by
  obtain ⟨a,b,c,d,he⟩ := h
  have h1 := H.swap 1 0 0 0
  have h2 := H.left 0 1
  have h3 := H.right 0 1
  have h4 := H.left 1 0
  simp only [he,mul_zero,mul_one,zero_add,add_zero] at h1 h2 h3 h4
  have hb : b = 0 := by linear_combination (h4-h1-h3)/2
  intro v x y
  simp [he,hb,h2,h3]

theorem Pinned.second {f : Four} (H : Pinned f) (h : Second f) :
    ∃ A B : ℂ, ∀ v x y, f 0 v x y = A*v^2 + B*(v*x + v*y - 2*x*y) := by
  obtain ⟨a,b,c,d,e,l,m,n,i,j,he⟩ := h
  have h1 := H.swap 1 0 0 0
  have h2 := H.left 0 1
  have h3 := H.right 0 1
  have h4 := H.swap 1 0 1 0
  have h5 := H.swap 1 0 0 1
  have h6 := H.left 1 0
  have h7 := H.right 1 0
  have h8 := H.left 1 1
  norm_num [he] at h1 h2 h3 h4 h5 h6 h7 h8
  have hi : i = n := by linear_combination (h7-h6+h4-h5+h3-h2)/2
  have hj : j = -2*n := by linear_combination h8-h7-h4+h1-h3
  refine ⟨b,n,fun v x y => ?_⟩
  rw [he,h2,h3,hi,hj]
  ring

variable {k s : ℕ}

/-- The two marked centers and the two free singletons. -/
structure Sites (k s : ℕ) where
  i : Fin k
  j : Fin k
  t : Fin s
  u : Fin s
  ij : i ≠ j
  tu : t ≠ u

abbrev Point (k s : ℕ) := Fin k ⊕ Fin s → ℂ

def Sites.velocity (q : Sites k s) (a b x y : ℂ) : Point k s
  | .inl l => if l = q.i then a else if l = q.j then b else 0
  | .inr r => if r = q.t then x else if r = q.u then y else 0

theorem Sites.first (q : Sites k s) (r : Fin k ⊕ Fin s) :
    First (fun a b x y => q.velocity a b x y r) := by
  cases r with
  | inl l =>
    by_cases hi : l = q.i
    · exact ⟨1,0,0,0,by simp [velocity,hi]⟩
    by_cases hj : l = q.j
    · exact ⟨0,1,0,0,by simp [velocity,hj,q.ij.symm]⟩
    exact ⟨0,0,0,0,by simp [velocity,hi,hj]⟩
  | inr r =>
    by_cases ht : r = q.t
    · exact ⟨0,0,1,0,by simp [velocity,ht]⟩
    by_cases hu : r = q.u
    · exact ⟨0,0,0,1,by simp [velocity,hu,q.tu.symm]⟩
    exact ⟨0,0,0,0,by simp [velocity,ht,hu]⟩

def Sites.joined (q : Sites k s) (z : Point k s) : Prop :=
  z (.inl q.i) = z (.inl q.j) ∧ z (.inl q.i) = z (.inr q.t) ∧ z (.inl q.i) = z (.inr q.u)

end FQHEResearch.SingleHole
