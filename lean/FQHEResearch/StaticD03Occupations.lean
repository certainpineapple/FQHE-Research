import FQHEResearch.StaticD03Leading
import FQHEResearch.StaticD03WaveDegree

/-! One basis word per orbit of the prescribed angular degree. An orbit
is present precisely when its stabilizer has trivial exchange character. -/

namespace FQHEResearch.StaticD03.Chart
open Plane
noncomputable section

variable {s l d : ℕ} {ι : Type} {u : ι → Word s}

def Eligible (l d : ℕ) (w : Word s) :=
  Weight d w ∧ ∀ σ : Equiv.Perm (Fin s), w ∘ σ = w → exchange (l+1) σ = 1

structure Basis (l d : ℕ) (u : ι → Word s) : Prop where
  degree : ∀ i, Weight d (u i)
  separated : Separated l u
  complete : ∀ w : Word s, Eligible l d w → ∃ i, ∃ σ : Equiv.Perm (Fin s), u i ∘ σ = w

theorem bars_bound (b : Pattern s) : bars b ≤ s := by
  calc
    bars b ≤ ∑ _ : Fin s, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> decide
    _ = s := by simp

theorem orbital_bound {w : Word s} (h : Weight d w) (i : Fin s) : (w i).2 < d+s+1 := by
  have he : (w i).2 ≤ ∑ j, (w j).2 :=
    Finset.single_le_sum (f := fun j => (w j).2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h] at he
  exact Nat.lt_succ_of_le (le_trans he (Nat.add_le_add_left (bars_bound _) d))

abbrev Admissible (s l d : ℕ) := {w : Word s // Eligible l d w}

instance admissibleFinite : Finite (Admissible s l d) := by
  let f : Admissible s l d → Fin s → Bool × Fin (d+s+1) :=
    fun w i => ((w.val i).1, ⟨(w.val i).2, orbital_bound w.property.1 i⟩)
  apply Finite.of_injective f
  intro w v h
  apply Subtype.ext
  funext i
  exact Prod.ext (congrArg (fun z : Bool × Fin (d+s+1) => z.1) (congrFun h i)) (congrArg (fun z : Bool × Fin (d+s+1) => z.2.val) (congrFun h i))

def rel (s l d : ℕ) : Setoid (Admissible s l d) where
  r a b := ∃ σ : Equiv.Perm (Fin s), a.val ∘ σ = b.val
  iseqv := by
    constructor
    · exact fun _ => ⟨Equiv.refl _,rfl⟩
    · rintro a b ⟨σ,hσ⟩
      exact ⟨σ.symm, by rw [← hσ]; funext i; simp⟩
    · rintro a b c ⟨σ,hσ⟩ ⟨τ,hτ⟩
      exact ⟨σ * τ, by rw [← hτ, ← hσ]; rfl⟩

abbrev Occupation (s l d : ℕ) := Quotient (rel s l d)

def representatives (s l d : ℕ) (a : Occupation s l d) : Word s := a.out.val

theorem representative_basis (s l d : ℕ) : Basis l d (representatives s l d) := by
  constructor
  · exact fun i => i.out.property.1
  · intro i j σ h
    have he : i = j := by
      exact (Quotient.out_eq i).symm.trans ((Quotient.sound
        (show (rel s l d).r i.out j.out from ⟨σ,h⟩)).trans (Quotient.out_eq j))
    subst j
    exact ⟨rfl,i.out.property.2 σ h⟩
  · intro w hw
    let a : Occupation s l d := Quotient.mk _ ⟨w,hw⟩
    exact ⟨a, Quotient.exact (Quotient.out_eq a)⟩

end
end FQHEResearch.StaticD03.Chart