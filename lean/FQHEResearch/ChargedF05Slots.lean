import FQHEResearch.ChargedF05Strip
import FQHEResearch.ChargedF05JetRows

/-! A surviving pair needs an E row in its left slot. After saturating
all E rows the remaining columns are pure B. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05PairJet JainA05PairSweep JainA05PairSum
variable {n p : ℕ}

theorem one_slot (w : ℂ) (f : Uni) (g : Fin (n+2) → Uni)
    (σ : Perm (Fin (n+3))) (h : weight p w (singleRows p f g) σ ≠ 0) :
    pure p (tail (singleRows p f g ∘ σ)) := by
  have he : σ 0 = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := Fin.exists_succ_eq.mpr hn
    apply h
    simp [weight,← hi,singleRows]
  intro i
  have hn : σ i.succ.succ ≠ 0 := by rw [← he]; exact σ.injective.ne (Fin.succ_ne_zero _)
  obtain ⟨l,hl⟩ := Fin.exists_succ_eq.mpr hn
  simp only [tail,Function.comp_apply,← hl,singleRows,Fin.cons_succ]
  rfl

theorem E_index (w : ℂ) (f h : Uni) (g : Fin (n+3) → Uni)
    (i : Fin (n+5)) (hi : left p w (doubleRows p f h g i) ≠ 0) : i.val < 2 := by
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [doubleRows] at hi

def factorTwo (p : ℕ) (u v : ℂ) (r : Fin (n+5) → Row) (σ : Perm (Fin (n+5))) :=
  weight p u r σ * left p v (tail (r ∘ σ) 0) * right v (tail (r ∘ σ) 1)

theorem two_slots (u v : ℂ) (f h : Uni) (g : Fin (n+3) → Uni)
    (σ : Perm (Fin (n+5))) (hσ : factorTwo p u v (doubleRows p f h g) σ ≠ 0) :
    pure p (tail (tail (doubleRows p f h g ∘ σ))) := by
  have h₀ := E_index u f h g (σ 0) (p:=p) (fun e => hσ (by simp [factorTwo,weight,e]))
  let j := shift (n:=n) 0
  have h₂ := E_index v f h g (σ j) (p:=p) (fun e => hσ (by
    unfold j shift at e
    simp only [factorTwo,tail,Function.comp_apply,e,mul_zero,zero_mul]))
  have hd : (σ 0).val ≠ (σ j).val :=
    fun e => (Fin.succ_ne_zero _) (σ.injective (Fin.ext e)).symm
  intro i
  let z := i.succ.succ.succ.succ
  have h₁ : (σ z).val ≠ (σ 0).val :=
    fun e => (Fin.succ_ne_zero _) (σ.injective (Fin.ext e))
  have h₃ : (σ z).val ≠ (σ j).val := fun e => (Fin.succ_ne_zero _)
    (Fin.succ_inj.mp (Fin.succ_inj.mp (σ.injective (Fin.ext e))))
  have hz : 2 ≤ (σ z).val := by omega
  let l : Fin (n+3) := ⟨(σ z).val-2,by omega⟩
  have he : σ z = l.succ.succ := by
    apply Fin.ext
    simp only [Fin.val_succ,l]
    omega
  unfold z at he
  simp only [tail,Function.comp_apply,he,doubleRows,Fin.cons_succ]
  rfl

end FQHEResearch.OrbitalWindow.Mark
