import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-! Ordered chamber for W.F. Every coordinate fiber is empty or an
open interval with endpoints at a pair collision or at 0 or 1. -/

open Set Function
noncomputable section
namespace FQHEResearch.OrbitalWindow

variable {d : ℕ}

def chamber (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, x i ∈ Ioo 0 1) ∧ StrictMono x}

theorem chamber_open (d : ℕ) : IsOpen (chamber d) := by
  have he : chamber d =
      (⋂ i, {x : Fin d → ℝ | x i ∈ Ioo 0 1}) ∩
      (⋂ i, ⋂ j, ⋂ (_ : i < j), {x : Fin d → ℝ | x i < x j}) := by
    ext x
    simp only [chamber,mem_inter_iff,mem_iInter,mem_setOf_eq]
    exact and_congr Iff.rfl ⟨fun h _ _ e => h e,fun h {_ _} => h _ _⟩
  rw [he]
  exact (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j))

theorem chamber_nonempty (d : ℕ) : (chamber d).Nonempty := by
  have h : (0 : ℝ) < d+1 := by have := Nat.cast_nonneg (α:=ℝ) d; linarith
  refine ⟨fun i => ((i.val : ℝ)+1)/(d+1),fun i => ⟨div_pos ?_ h,?_⟩,?_⟩
  · have := Nat.cast_nonneg (α:=ℝ) i.val; linarith
  · rw [div_lt_one h]
    exact add_lt_add_right (by exact_mod_cast i.isLt) _
  · intro i j hij
    exact (div_lt_div_iff_of_pos_right h).mpr (add_lt_add_right
      (by exact_mod_cast (show i.val < j.val from hij)) _)

def ends (x : Fin d → ℝ) (i : Fin d) (t : ℝ) : Prop :=
  t = 0 ∨ t = 1 ∨ ∃ j, i ≠ j ∧ t = x j

theorem fiber (x : Fin d → ℝ) (i : Fin d) (hx : x ∈ chamber d) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ends x i a ∧ ends x i b ∧
      {t | update x i t ∈ chamber d} = Ioo a b := by
  let A := insert 0 ((Finset.univ.filter (· < i)).image x)
  let B := insert 1 ((Finset.univ.filter (i < ·)).image x)
  have ha : 0 ∈ A := Finset.mem_insert_self _ _
  have hb : 1 ∈ B := Finset.mem_insert_self _ _
  let a := A.max' ⟨_,ha⟩
  let b := B.min' ⟨_,hb⟩
  have ha' : 0 ≤ a := Finset.le_max' _ _ ha
  have hb' : b ≤ 1 := Finset.min'_le _ _ hb
  have hA : a = 0 ∨ ∃ j, j < i ∧ a = x j := by
    simpa [A,eq_comm] using (show a ∈ A from A.max'_mem _)
  have hB : b = 1 ∨ ∃ j, i < j ∧ b = x j := by
    simpa [B,eq_comm] using (show b ∈ B from B.min'_mem _)
  have he (t : ℝ) (ht : update x i t ∈ chamber d) : a < t ∧ t < b := by
    constructor
    · rcases hA with h|⟨j,h,h'⟩
      · simpa [h] using (ht.1 i).1
      · simpa [h',update_of_ne h.ne] using ht.2 h
    · rcases hB with h|⟨j,h,h'⟩
      · simpa [h] using (ht.1 i).2
      · simpa [h',update_of_ne h.ne'] using ht.2 h
  have hi := he (x i) (by simpa using hx)
  refine ⟨a,b,ha',hi.1.trans hi.2,hb',?_,?_,?_⟩
  · rcases hA with h|⟨j,h,h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨j,h.ne',h'⟩)
  · rcases hB with h|⟨j,h,h'⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨j,h.ne,h'⟩)
  · ext t
    refine ⟨he t,fun ht => ⟨fun j => ?_,fun {j k} hjk => ?_⟩⟩
    · by_cases h : j = i
      · subst j; rw [update_self]; exact ⟨ha'.trans_lt ht.1,ht.2.trans_le hb'⟩
      · rw [update_of_ne h]; exact hx.1 j
    · by_cases h : j = i
      · subst j
        rw [update_self,update_of_ne hjk.ne']
        exact ht.2.trans_le (Finset.min'_le _ _ (by simp [B]; exact Or.inr ⟨k,hjk,rfl⟩))
      rw [update_of_ne h]
      by_cases h' : k = i
      · subst k
        rw [update_self]
        exact lt_of_le_of_lt (Finset.le_max' _ _ (by simp [A]; exact Or.inr ⟨j,hjk,rfl⟩)) ht.1
      rw [update_of_ne h']
      exact hx.2 hjk

end FQHEResearch.OrbitalWindow
