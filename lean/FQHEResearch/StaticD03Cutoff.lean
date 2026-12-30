import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! Magnetic selection of the polar sector, including repeated occupations.
Use d = Q+1−m_z, so 0 ≤ d ≤ F = N+2 and F−d is the south deficit.
A and B below include the shifts +3 and +2. -/

namespace FQHEResearch.StaticD03

abbrev Occupation := Multiset ℕ

structure Channel where
  spectators : Occupation
  momentum : ℕ

def Channel.supports (c : Channel) (F : ℕ) (q : Occupation) : Prop :=
  ∃ x y : ℕ, x ≤ F ∧ y ≤ F ∧ x + y = c.momentum ∧ q = x ::ₘ y ::ₘ c.spectators

def retained (F A B : ℕ) (c : Channel) :=
  c.momentum ≤ A ∨ 2*F ≤ c.momentum + B

def core (F A B : ℕ) (q : Occupation) :=
  q.card = 5 ∧ q.sum + B = A + 2*F ∧
    (q.filter (· ≤ A)).card = 3 ∧ (q.filter (· ≤ A)).sum = A

/-- Every retained magnetic channel preserves the entire sector tag.
In particular the exterior cannot change any retained polar energy. -/
theorem same_sector {F A B : ℕ} (hf : A+B < F) {c : Channel}
    (hc : retained F A B c) {u v : Occupation}
    (hu : c.supports F u) (hv : c.supports F v) :
    core F A B u ↔ core F A B v := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := hu
  obtain ⟨z,w,hz,hw,hzw,rfl⟩ := hv
  rcases hc with h | h
  · have h₁ : x ≤ A := by omega
    have h₂ : y ≤ A := by omega
    have h₃ : z ≤ A := by omega
    have h₄ : w ≤ A := by omega
    simp [core, h₁, h₂, h₃, h₄, Multiset.filter_cons]
    omega
  · have h₁ : ¬ x ≤ A := by omega
    have h₂ : ¬ y ≤ A := by omega
    have h₃ : ¬ z ≤ A := by omega
    have h₄ : ¬ w ≤ A := by omega
    simp [core, h₁, h₂, h₃, h₄, Multiset.filter_cons]
    omega

theorem core_product {F A B : ℕ} (hf : A+B < F) (u v w x y : ℕ)
    (h₁ : u+v+w = A) (h₂ : x+y = B) :
    core F A B (u ::ₘ v ::ₘ w ::ₘ (F-x) ::ₘ (F-y) ::ₘ 0) := by
  have hu : u ≤ A := by omega
  have hv : v ≤ A := by omega
  have hw : w ≤ A := by omega
  have hx : ¬ F-x ≤ A := by omega
  have hy : ¬ F-y ≤ A := by omega
  have hsum : u + (v + (w + (F-x + (F-y)))) + B = A + 2*F := by omega
  simp only [core, Multiset.card_cons, Multiset.sum_cons, Multiset.sum_zero,
    Multiset.card_zero, Nat.add_zero, hsum, true_and, Multiset.filter_cons, if_pos hu,
    if_pos hv, if_pos hw, if_neg hx, if_neg hy, Multiset.filter_zero]
  simp [Multiset.card_add, Multiset.sum_add]
  omega

theorem cross_discarded {F A B : ℕ} (hf : A+B < F) {x y : ℕ} (hx : x ≤ A)
    (hy : y ≤ B) (s : Occupation) :
    ¬ retained F A B ⟨s, x + (F-y)⟩ := by
  simp only [retained]
  omega

end FQHEResearch.StaticD03