import FQHEResearch.ChargedB06Translation

/-! Paper II, B.20 and B.29. After division by Δ^(p−1), translation
invariance reduces the leading contact tests to the origin. The four
coefficients at the saturated cuts are restored by the two triangular
factors of B.20 before applying the functional of Paper I, Eq. (22). -/

namespace FQHEResearch.ChargedB06

def corner (s i j : ℕ) :=
  s + (orb 0 + orb 0 + orb (2+i) + orb (4-i) + orb (5+j) + orb (7-j))

noncomputable def restored (p : ℂ) (a b c d : ℂ) :=
  (3*p+1)^2 * (d - (p-1)*(b+c) + (p-1)^2*a) +
    (9*p^3+43*p^2+19*p+1) * (b-(p-1)*a) - 4*(p-1)^2*(2*p+1)*a

noncomputable def contact (p s : ℕ) : (ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun v := restored p (v (corner s 0 0)) (v (corner s 0 1))
    (v (corner s 1 0)) (v (corner s 1 1))
  map_add' v w := by simp only [Pi.add_apply, restored]; ring
  map_smul' a v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, restored]; ring

/-- B.29 with the leading six-particle condition for every spectator
monomial. Only one or two spectators occur for the sizes in B06. -/
def sector (N f D p : ℕ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {c | c ∈ highest N f D ∧ ∀ s ∈ labels (N-6) f (D-18) 0, contact p s c = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun s _ => map_zero _⟩
  add_mem' := fun h h' => ⟨Submodule.add_mem _ h.1 h'.1, fun s hs => by
    rw [map_add, h.2 _ hs, h'.2 _ hs, add_zero]⟩
  smul_mem' := fun a _ h => ⟨Submodule.smul_mem _ a h.1, fun s hs => by
    rw [map_smul, h.2 _ hs, smul_zero]⟩

def single (s : ℕ) : Table := ⟨1, fun _ => s, fun _ => 0⟩

def pair (s t : ℕ) : Table :=
  ⟨2, fun i => if i = 0 then s else t, fun k => if k = s then 0 else 1⟩

def empty : Table := ⟨0, fun _ => 0, fun _ => 0⟩

theorem no_spectators {N f D : ℕ} (p : ℕ)
    (h : empty.check (N-6) f (D-18) 0 = true) :
    sector N f D p = highest N f D := by
  refine le_antisymm (fun _ hc => hc.1) ?_
  intro c hc
  exact ⟨hc, fun s hs => ((Nat.not_lt_zero _) ((Table.exact_of_check h).right s hs).1).elim⟩

end FQHEResearch.ChargedB06
