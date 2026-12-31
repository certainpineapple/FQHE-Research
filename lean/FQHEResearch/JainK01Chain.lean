import FQHEResearch.JainK01Saturation

/-! Appendix A2. Concatenate witnesses separated by a gap in
displacement. The two Vandermonde powers each advance by the
number of rows already used. -/

open Equiv
namespace FQHEResearch.JainK01Chain
open FQHEResearch
open JainK01Rows JainK01Expansion JainK01Edge JainK01Blocks JainK01Factor
open JainK01Saturation

def steps (u : ℕ) {t : ℕ} (i : Fin t) := u + i.val

def Piece (n M u t : ℕ) (lo hi : ℤ) : Prop :=
  ∃ (l : Fin t → Label) (x : Fin t → ℕ),
    (∀ i, (l i).1 < n) ∧ (∀ i, lo ≤ disp (l i) ∧ disp (l i) ≤ hi) ∧
    triple (proj M ∘ l) (steps u) (steps u) x ≠ 0

variable {n M u r s t : ℕ} {lo d hi : ℤ}

theorem append (h : r+s=t) (hd : lo ≤ d) (hh : d < hi)
    (P : Piece n M u r lo d) (Q : Piece n M (u+r) s (d+1) hi) :
    Piece n M u t lo hi := by
  obtain ⟨l,x,hl,gl,pl⟩ := P
  obtain ⟨k,y,hk,gk,pk⟩ := Q
  let e : Split r s t := finSumFinEquiv.trans (finCongr h)
  let L := (Sum.elim l k) ∘ e.symm
  let X := (Sum.elim x y) ∘ e.symm
  have le₁ : L ∘ left e = l := by funext i; simp [L,left]
  have le₂ : L ∘ right e = k := by funext i; simp [L,right]
  have xe₁ : X ∘ left e = x := by funext i; simp [X,left]
  have xe₂ : X ∘ right e = y := by funext i; simp [X,right]
  have se₁ : steps u ∘ left e = steps u := by
    funext i
    simp [steps,left,e,finSumFinEquiv,finCongr]
  have se₂ : steps u ∘ right e = steps (u+r) := by
    funext i
    simp [steps,right,e,finSumFinEquiv,finCongr,Fin.natAdd,add_assoc]
  refine ⟨L,X,?_,?_,?_⟩
  · intro i
    obtain ⟨j|j,rfl⟩ := e.surjective i
    · simpa [L] using hl j
    · simpa [L] using hk j
  · intro i
    obtain ⟨j|j,rfl⟩ := e.surjective i
    · simpa [L] using And.intro (gl j).1 (le_trans (gl j).2 hh.le)
    · simpa [L] using And.intro (le_trans (show lo ≤ d+1 by omega) (gk j).1) (gk j).2
  have hg : Gap e (disp ∘ L) d := by
    constructor
    · intro i
      simpa [L,left] using (gl i).2
    · intro i
      simpa [L,right] using (show d < disp (k i) by have := (gk i).1; omega)
  have ha : Gap e (fun i => (steps u i : ℤ)) ((u : ℤ)+r-1) := by
    constructor
    · intro i
      change ((steps u ∘ left e) i : ℤ) ≤ _
      rw [se₁]
      unfold steps
      omega
    · intro i
      change _ < ((steps u ∘ right e) i : ℤ)
      rw [se₂]
      unfold steps
      omega
  have hne : triple (proj M ∘ L ∘ left e) (steps u ∘ left e) (steps u ∘ left e)
      (X ∘ left e) ≠ 0 := by rw [le₁,xe₁,se₁]; exact pl
  rw [factor e _ _ _ _ (saturated e hg ha hne)]
  refine mul_ne_zero hne ?_
  rw [Function.comp_assoc,le₂,xe₂,se₂]
  exact pk

end FQHEResearch.JainK01Chain
