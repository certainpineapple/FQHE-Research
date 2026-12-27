import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedContract {I : Type*} [Fintype I] {q : ℕ}
    (f : I→ℂ) (T : (Fin (q+1)→I)→ℂ) : (Fin q→I)→ℂ :=
  fun u => ∑ i, (f i*T (Fin.cons i u))

def chargedHeadAlt {I : Type*} {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) : Prop :=
  ∀ i j u, T (Fin.cons i (Fin.cons j u)) = -T (Fin.cons j (Fin.cons i u))

theorem chargedContract_anticommute {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedHeadAlt T) (f g : I→ℂ) :
    chargedContract f (chargedContract g T) =
      fun u => -chargedContract g (chargedContract f T) u := by
  classical
  funext u
  simp only [chargedContract, Finset.mul_sum, ←Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [hAlt i j u]
  ring

theorem chargedContract_repeat_zero {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedHeadAlt T) (f : I→ℂ) :
    chargedContract f (chargedContract f T) = 0 := by
  funext u
  let x := chargedContract f (chargedContract f T) u
  have hx : x = -x := congrFun (chargedContract_anticommute T hAlt f f) u
  have hz : (2:ℂ)*x=0 := calc
    (2:ℂ)*x=x+x := two_mul _
    _=x+(-x) := congrArg (fun y : ℂ=>x+y) hx
    _=0 := add_neg_cancel _
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem chargedContract_head_alt {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+3)→I)→ℂ) (f : I→ℂ)
    (hTail : ∀ i j k u,
      T (Fin.cons i (Fin.cons j (Fin.cons k u))) =
      -T (Fin.cons i (Fin.cons k (Fin.cons j u)))) :
    chargedHeadAlt (chargedContract f T) := by
  classical
  intro i j u
  simp only [chargedContract, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hTail k i j u]
  ring

/-- One pair contraction produces a tensor annihilated in the next
remaining slot by both covectors of that pair. The exact surviving
tensor is the finite coefficient representation of inner multiplication. -/
theorem chargedPairContract_kills_both {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+3)→I)→ℂ) (f g : I→ℂ)
    (hHead : chargedHeadAlt T)
    (hTail : ∀ i j k u,
      T (Fin.cons i (Fin.cons j (Fin.cons k u))) =
      -T (Fin.cons i (Fin.cons k (Fin.cons j u)))) :
    let R := chargedContract g (chargedContract f T)
    chargedContract f R=0 ∧ chargedContract g R=0 := by
  let R := chargedContract g (chargedContract f T)
  have ha := chargedContract_head_alt T f hTail
  constructor
  · change chargedContract f (chargedContract g (chargedContract f T)) = 0
    rw [chargedContract_anticommute (chargedContract f T) ha f g,
      chargedContract_repeat_zero T hHead f]
    funext u
    simp [chargedContract]
  · exact chargedContract_repeat_zero (chargedContract f T) ha g

/-- Preservation of an already annihilating covector when another
slot is contracted. Repeated pair contraction can reuse this exact identity. -/
theorem chargedContract_preserves_kernel {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedHeadAlt T) (f g : I→ℂ)
    (hZero : chargedContract f T=0) :
    chargedContract f (chargedContract g T)=0 := by
  rw [chargedContract_anticommute T hAlt f g,hZero]
  funext u
  simp [chargedContract]

end FQHEResearch
