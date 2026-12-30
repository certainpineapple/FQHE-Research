import FQHEResearch.StaticD03Sector
import FQHEResearch.StaticD03Cutoff

/-! Global orbital labels in the north convention. The second level
has two additional orbitals. Reversal interchanges the endpoint charts.
The shifted deficit d = Q+1−m_z ranges from 0 to N+2. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

def level (x : Orb) : ℕ := if x.1 then 1 else 0

def valid (N : ℕ) (x : Orb) : Prop := x.2 ≤ N + 2 * level x

instance (N : ℕ) (x : Orb) : Decidable (valid N x) := Nat.decLe _ _

def mirror (N : ℕ) (x : Orb) : Orb := (x.1, N + 2 * level x - x.2)

def deficit (x : Orb) := x.2 + 1 - level x

def left (N : ℕ) (x : Orb) : Bool := decide (2 * deficit x ≤ N+2)

def localOrb (N : ℕ) (x : Orb) := if left N x then x else mirror N x

theorem level_bound (x : Orb) : level x ≤ 1 := by unfold level; split <;> decide

theorem level_mirror (N : ℕ) (x : Orb) : level (mirror N x) = level x := rfl

theorem valid_mirror (N : ℕ) (x : Orb) : valid N (mirror N x) := Nat.sub_le _ _

theorem mirror_twice {N : ℕ} {x : Orb} (h : valid N x) : mirror N (mirror N x) = x := by
  exact Prod.ext rfl (Nat.sub_sub_self h)

theorem mirror_inj {N : ℕ} {x y : Orb} (hx : valid N x) (hy : valid N y) :
    mirror N x = mirror N y ↔ x = y :=
  ⟨fun he => by rw [← mirror_twice hx, he, mirror_twice hy], congrArg _⟩

theorem deficit_bound {N : ℕ} {x : Orb} (h : valid N x) : deficit x ≤ N+2 := by
  unfold valid at h
  have := level_bound x
  unfold deficit
  omega

theorem mirror_deficit {N : ℕ} {x : Orb} (h : valid N x) :
    deficit (mirror N x) + deficit x = N+2 := by
  have := level_bound x
  unfold valid at h
  simp only [deficit, level_mirror]
  unfold mirror
  dsimp only
  omega

theorem left_eventual (x : Orb) : ∀ᶠ N : ℕ in atTop,
    valid N x ∧ left N x = true ∧ left N (mirror N x) = false := by
  filter_upwards [eventually_ge_atTop (x.2+2*deficit x)] with N hN
  have h : valid N x := by unfold valid; omega
  have := mirror_deficit h
  simp only [left, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨h, by omega, by omega⟩

def momentum (x : Chart.Pair) := deficit x.1 + deficit x.2

theorem sum_deficit {s d : ℕ} {u : Word s} (h : Weight d u) :
    ∑ i, deficit (u i) = d + s := by
  have hi (i : Fin s) : deficit (u i) + level (u i) = (u i).2+1 := by
    have := level_bound (u i)
    unfold deficit
    omega
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin s)) = _) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h] at he
  change (∑ i, deficit (u i)) + Plane.bars (fun i => (u i).1) = _ at he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at he
  omega

abbrev Five := Fin 3 ⊕ Fin 2

def join (N : ℕ) (u : Word 3) (v : Word 2) : Five → Orb :=
  Sum.elim u (mirror N ∘ v)

end
end FQHEResearch.StaticD03.Sphere