import FQHEResearch.JainA05DetectorChain
import FQHEResearch.JainA05DetectorAction

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior

variable {q m : ℕ}

def activeSlot (m : ℕ) (i : Fin (q+1)) : Fin (q+2*m+1) :=
  ⟨2*m+i.val,by omega⟩

def pairSlot (q : ℕ) (i : Fin m) (b : Fin 2) : Fin (q+2*m+1) :=
  ⟨2*i.val+b.val,by omega⟩

theorem pairSlot_succ (q : ℕ) (i : Fin m) (b : Fin 2) :
    pairSlot q i.succ b = (pairSlot q i b).succ.succ := by
  ext
  simp only [pairSlot,Fin.val_succ]
  omega

theorem activeSlot_step (m : ℕ) (i : Fin (q+1)) :
    activeSlot (m+1) i = (activeSlot m i).succ.succ := by
  ext
  simp only [activeSlot,Fin.val_succ]
  omega

theorem activeSlot_read (p : ℕ) (d : Exp q) (z : Fin (q+1) → ℂ)
    (σ : Fin m → Perm (Fin 3)) (w : Fin m → ℂ) (i : Fin (q+1)) :
    positions z m w (activeSlot m i) = z i ∧ powers p d m σ (activeSlot m i) = d i := by
  induction m with
  | zero =>
    have he : activeSlot 0 i = i := by ext; simp [activeSlot]
    simp [he,positions,powers]
  | succ m ih =>
    rw [activeSlot_step,positions,powers,prepend_succ]
    exact ih (σ ∘ Fin.succ) (w ∘ Fin.succ)

theorem pairSlot_read (p : ℕ) (d : Exp q) (z : Fin (q+1) → ℂ)
    (σ : Fin m → Perm (Fin 3)) (w : Fin m → ℂ) (i : Fin m) (b : Fin 2) :
    positions z m w (pairSlot q i b) = w i ∧
      powers p d m σ (pairSlot q i b) = order p (σ i b.succ) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · fin_cases b <;> constructor <;> rfl
    · rw [pairSlot_succ,positions,powers,prepend_succ]
      exact ih (σ ∘ Fin.succ) (w ∘ Fin.succ) j

theorem inside (i : Fin (q+1)) :
    inIdx (split q) i = activeSlot (q+1) i ∧ slot i 0 = activeSlot (q+1) i := by
  constructor
  · ext
    simp [inIdx,split,activeSlot,finSumFinEquiv_apply_right]
    omega
  · simp [slot,activeSlot]

theorem outside (j : Fin (2*q+1+1)) :
    ∃ i : Fin (q+1), ∃ b : Fin 2, outIdx (split q) j = pairSlot q i b ∧
      slot i b.succ = pairSlot q i b := by
  refine ⟨⟨j.val/2,by omega⟩,⟨j.val%2,by omega⟩,?_,?_⟩
  · ext
    simp [outIdx,split,pairSlot,finSumFinEquiv_apply_left]
    omega
  · ext
    simp [slot,pairSlot]

end FQHEResearch.JainA05Detector
