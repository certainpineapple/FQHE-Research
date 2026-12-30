import Mathlib.Data.Fintype.Perm
import FQHEResearch.StaticD03TKOrders

/-! Tiny explicit permutation enumerations for kernel-checked arithmetic. -/

namespace FQHEResearch.StaticD03.TK

abbrev Sn (s : ℕ) := Equiv.Perm (Fin s)

def perm₂ : Fin 2 → Sn 2
  | 0 => 1
  | 1 => Equiv.swap 0 1

def perm₃ : Fin 6 → Sn 3
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 0 2
  | 3 => Equiv.swap 1 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 5 => Equiv.swap 1 2 * Equiv.swap 0 1

def sign₂ : Fin 2 → ℤ
  | 0 => 1
  | 1 => -1

def sign₃ : Fin 6 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => -1
  | _ => 1

structure Listing (s m : ℕ) (f : Fin m → Sn s) (a : Fin m → ℤ) : Prop where
  bij : Function.Bijective f
  character : ∀ i, (a i : ℝ) = Chart.exchange 2 (f i)

theorem listing₂ : Listing 2 2 perm₂ sign₂ := by
  constructor
  · apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, by simp [Sn, Fintype.card_perm, Nat.factorial]⟩
    intro i j
    exact (show ∀ i j, perm₂ i = perm₂ j → i = j by decide) i j
  · intro i
    fin_cases i <;> simp [Chart.exchange, perm₂, sign₂, Equiv.Perm.sign_swap (by decide : (0:Fin 2) ≠ 1)]

theorem listing₃ : Listing 3 6 perm₃ sign₃ := by
  constructor
  · apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, by simp [Sn, Fintype.card_perm, Nat.factorial]⟩
    intro i j
    exact (show ∀ i j, perm₃ i = perm₃ j → i = j by decide) i j
  · intro i
    fin_cases i <;> simp [Chart.exchange, perm₃, sign₃, Equiv.Perm.sign_swap']

def edge₂ (_ : Fin 1) : StaticD01.Pair 2 := ⟨(0,1),by decide⟩

def edge₃ : Fin 3 → StaticD01.Pair 3
  | 0 => ⟨(0,1),by decide⟩
  | 1 => ⟨(0,2),by decide⟩
  | 2 => ⟨(1,2),by decide⟩

theorem edge₂_bij : Function.Bijective edge₂ := by
  constructor
  · intro i j _; exact Subsingleton.elim _ _
  · exact (show ∀ e, ∃ i, edge₂ i = e by decide)

theorem edge₃_bij : Function.Bijective edge₃ := by
  constructor
  · intro i j; exact (show ∀ i j, edge₃ i = edge₃ j → i = j by decide) i j
  · exact (show ∀ e, ∃ i, edge₃ i = e by decide)

end FQHEResearch.StaticD03.TK