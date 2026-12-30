import Mathlib.RingTheory.Polynomial.Basic
import FQHEResearch.LaughlinE03Euler
import FQHEResearch.LaughlinE03Shift

/-! The two inclusions used in the simultaneous induction. -/

noncomputable section
namespace FQHEResearch.LaughlinE03

def Last (s m : ℕ) : Prop := ∀ f, f * q s m ∈ I s m → f ∈ L s m
def Ann (s m : ℕ) : Prop := ∀ f, f * z s 0 ∈ I s m → f ∈ A s m

variable {s m : ℕ} {f g : P}

theorem mul_L (h : f ∈ L s m) (hm : 0 < m) : f * q s m ∈ I s m := by
  obtain ⟨p,hp⟩ := mem_extend.mp h
  have he := (I s m).add_mem (Ideal.mul_mem_right (q s m) _ hp)
    ((I s m).mul_mem_left p (first_mul s m hm))
  convert he using 1
  ring

theorem mul_L_succ (h : f ∈ L s (m+1)) (hm : 0 < m) : f * z s 0 ∈ I s m := by
  obtain ⟨p,hp⟩ := mem_extend.mp h
  rw [I] at hp
  obtain ⟨r,hr⟩ := mem_extend.mp hp
  have ht := (I s m).add_mem (Ideal.mul_mem_right (z s 0) _ hr)
    ((I s m).add_mem (Ideal.mul_mem_left _ p (q_mem s hm))
      (Ideal.mul_mem_left _ r (first_mul s m hm)))
  rw [q_zero] at ht
  convert ht using 1
  ring

theorem mul_A (h : f ∈ A s m) (hm : 2 ≤ m) : f * z s 0 ∈ I s m := by
  obtain ⟨p,hp⟩ := mem_extend.mp h
  have hu : IsUnit (2 : P) := by simpa using cast_unit (n := 2) (by omega)
  have hq := q_mem s (i := 1) (m := m) (by omega)
  rw [q_one, (I s m).unit_mul_mem_iff_mem hu] at hq
  have ht := (I s m).add_mem (mul_L_succ hp (by omega)) ((I s m).mul_mem_left p hq)
  convert ht using 1
  ring

theorem lower (h : f * q (s+1) (m+2) ∈ L (s+1) (m+2)) :
    kill s f * q s m ∈ I s m := by
  have hh := kill_mem h
  rw [map_mul, kill_q] at hh
  exact hh

theorem lower_two (h : f * q (s+1) 2 ∈ L (s+1) 2) : f ∈ L (s+1) 2 := by
  have hh := lower (m := 0) h
  rw [I, Submodule.mem_bot, q_zero] at hh
  apply lift_I (m := 0)
  rw [I, Submodule.mem_bot]
  exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero (z_ne s) (z_ne s))

theorem lower_last (hl : Last s m) (h : f * q (s+1) (m+2) ∈ L (s+1) (m+2)) :
    f ∈ A (s+1) (m+1) := lift_L (hl _ (lower h))

theorem ann_weaken (ha : Ann s m)
    (h : f * z s 0 - g * q s m ∈ I s m) (hg : g ∈ L s m) :
    f ∈ A s (m+1) := by
  obtain ⟨p,hp⟩ := mem_extend.mp hg
  have ht := (I s m).add_mem h (Ideal.mul_mem_right (q s m) _ hp)
  rw [show f * z s 0 - g * q s m + (g - p * z s 0) * q s m =
    (f - p * q s m) * z s 0 by ring] at ht
  have hw : A s m ≤ A s (m+1) :=
    sup_le_sup (sup_le_sup (I_mono s (m+1) (Nat.le_succ _)) le_rfl) le_rfl
  have hq : q s m ∈ A s (m+1) := Submodule.mem_sup_left
    (Submodule.mem_sup_left (q_mem s (by omega)))
  simpa using (A s (m+1)).add_mem (hw (ha _ ht)) (Ideal.mul_mem_left _ p hq)

theorem ann_advance (ha : Ann s m) (hm : 3 ≤ m)
    (h : f * z s 0 - g * q s m ∈ I s m) (hg : g ∈ A s (m-1)) :
    f ∈ A s (m+1) := by
  obtain ⟨r,hr⟩ := mem_extend.mp hg
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hr
  let a : P := (m : P) - 2
  let b : P := (m : P) + 1
  have hu : IsUnit a := by
    have hu := cast_unit (n := m-2) (by omega)
    rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat] at hu
    exact hu
  have ht : (a * f + r * b * q s (m+1)) * z s 0 -
      (a * (g - r * z s 1)) * q s m ∈ I s m := by
    convert (I s m).add_mem (Ideal.mul_mem_left _ a h)
      (Ideal.mul_mem_left _ r (euler s m)) using 1
    unfold a b
    ring
  have hw := ann_weaken ha ht (Ideal.mul_mem_left _ _ hr)
  have hq : q s (m+1) ∈ A s (m+1) := Submodule.mem_sup_left
    (Submodule.mem_sup_left (q_mem s (by omega)))
  exact ((A s (m+1)).unit_mul_mem_iff_mem hu).mp
    (((A s (m+1)).add_mem_iff_left (Ideal.mul_mem_left _ _ hq)).mp hw)

end FQHEResearch.LaughlinE03