import FQHEResearch.ChargedB09Rows
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! The actual finite exterior configuration space, with its positive
monomial (not orthonormal Fock) gauge. Adjacent moves do not reorder
other occupied rows, so the tensor norm reduces to the row factors. -/
namespace FQHEResearch.ChargedB09

abbrev ShellRow (k : ℕ) := Fin (14+2*k)

def highRows {k : ℕ} (S : Finset (ShellRow k)) := S.filter (fun i => 10 ≤ i.val)

/-- Exactly eight distinct rows and exactly h promoted rows. All
weights are kept, without artificially restricting to the peak weight. -/
abbrev ExteriorRows (k h : ℕ) :=
  {S : Finset (ShellRow k) // S.card = 8 ∧ (highRows S).card = h}

def rowGauge (k j : ℕ) : ℕ :=
  (orbit j).factorial * (3+2*level k j-orbit j).factorial

theorem rowGauge_pos (k j : ℕ) : 0 < rowGauge k j := by
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem orbit_adjacent {j : ℕ} (h3 : j ≠ 3) (h9 : j ≠ 9) :
    orbit (j+1) = orbit j+1 := by
  unfold orbit
  split_ifs <;> omega

theorem level_adjacent (k : ℕ) {j : ℕ} (h3 : j ≠ 3) (h9 : j ≠ 9) :
    level k (j+1) = level k j := by
  unfold level
  split_ifs <;> omega

theorem orbit_level_bound {k j : ℕ} (hj : j < 14+2*k) :
    orbit j ≤ 3+2*level k j := by
  unfold orbit level
  split_ifs <;> omega

theorem rowGauge_adjacent {k j : ℕ} (hj : j+1 < 14+2*k)
    (h3 : j ≠ 3) (h9 : j ≠ 9) :
    orbit (j+1)*rowGauge k j =
      (3+2*level k j-orbit j)*rowGauge k (j+1) := by
  have ho := orbit_adjacent h3 h9
  have hl := level_adjacent k h3 h9
  have hb := orbit_level_bound hj
  rw [ho,hl] at hb
  have he : 3+2*level k j-orbit j = (3+2*level k j-(orbit j+1))+1 := by omega
  unfold rowGauge
  rw [ho,hl,he,Nat.factorial_succ,Nat.factorial_succ]
  ac_rfl

def configGauge {k : ℕ} (S : Finset (ShellRow k)) : ℕ :=
  ∏ i ∈ S, rowGauge k i.val

theorem configGauge_pos {k : ℕ} (S : Finset (ShellRow k)) :
    0 < configGauge S := by
  unfold configGauge
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (rowGauge_pos k a.val) ih

def adjacentMove {k : ℕ} (S : Finset (ShellRow k)) (a b : ShellRow k) :
    Finset (ShellRow k) := insert b (S.erase a)

/-- The genuine adjacent occupation move preserves the high-row
count and the eight-row exterior sector, with no duplicates created. -/
theorem adjacentMove_valid {k h : ℕ} (S : ExteriorRows k h) (a b : ShellRow k)
    (ha : a ∈ S.val) (hb : b ∉ S.val) (hab : b.val = a.val+1)
    (h3 : a.val ≠ 3) (h9 : a.val ≠ 9) :
    (adjacentMove S.val a b).card = 8 ∧
      (highRows (adjacentMove S.val a b)).card = h := by
  have hbn : b ∉ S.val.erase a := fun h => hb (Finset.mem_erase.mp h).2
  have he : a.val ≥ 10 ↔ b.val ≥ 10 := by omega
  refine ⟨?_,?_⟩
  · rw [adjacentMove,Finset.card_insert_of_not_mem hbn,Finset.card_erase_of_mem ha,S.property.1]
  · by_cases hh : 10 ≤ a.val
    · have hh' : 10 ≤ b.val := he.mp hh
      have ha' : a ∈ highRows S.val := Finset.mem_filter.mpr ⟨ha,hh⟩
      have hb' : b ∉ (highRows S.val).erase a := fun h => hb
        (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1
      have heq : highRows (adjacentMove S.val a b) = insert b ((highRows S.val).erase a) := by
        ext i
        simp only [highRows,adjacentMove,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
        constructor
        · rintro ⟨hi,hhi⟩
          rcases hi with hi|hi
          · exact Or.inl hi
          · exact Or.inr ⟨hi.1,hi.2,hhi⟩
        · rintro (hi|⟨hne,hi,hhi⟩)
          · subst i; exact ⟨Or.inl rfl,hh'⟩
          · exact ⟨Or.inr ⟨hne,hi⟩,hhi⟩
      rw [heq,Finset.card_insert_of_not_mem hb',Finset.card_erase_of_mem ha',S.property.2]
      have hp : 0 < h := by
        rw [← S.property.2]
        exact Finset.card_pos.mpr ⟨a,ha'⟩
      omega
    · have hh' : ¬ 10 ≤ b.val := fun h => hh (he.mpr h)
      have heq : highRows (adjacentMove S.val a b) = highRows S.val := by
        ext i
        simp only [highRows,adjacentMove,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
        constructor
        · rintro ⟨hi,hhi⟩
          rcases hi with hi|hi
          · subst i; exact (hh' hhi).elim
          · exact ⟨hi.2,hhi⟩
        · rintro ⟨hi,hhi⟩
          exact ⟨Or.inr ⟨fun h => hh (h ▸ hhi),hi⟩,hhi⟩
      rw [heq,S.property.2]

/-- Exact weighted adjoint identity for an individual legal exterior
edge, i.e. the up coefficient times the old gauge equals the down
coefficient times the new gauge. -/
theorem configGauge_adjacent {k : ℕ} (S : Finset (ShellRow k)) (a b : ShellRow k)
    (ha : a ∈ S) (hb : b ∉ S) (hab : b.val = a.val+1)
    (h3 : a.val ≠ 3) (h9 : a.val ≠ 9) :
    orbit b.val * configGauge S =
      (3+2*level k a.val-orbit a.val)*configGauge (adjacentMove S a b) := by
  have hbn : b ∉ S.erase a := fun h => hb (Finset.mem_erase.mp h).2
  have he : configGauge S = rowGauge k a.val * ∏ i ∈ S.erase a,rowGauge k i.val := by
    unfold configGauge
    exact (Finset.mul_prod_erase S _ ha).symm
  have he' : configGauge (adjacentMove S a b) =
      rowGauge k b.val * ∏ i ∈ S.erase a,rowGauge k i.val := by
    unfold configGauge adjacentMove
    exact Finset.prod_insert hbn
  have hrow := rowGauge_adjacent (k:=k) (j:=a.val) (by simpa [← hab] using b.isLt) h3 h9
  rw [← hab] at hrow
  rw [he,he',← mul_assoc,← mul_assoc,hrow]

end FQHEResearch.ChargedB09
