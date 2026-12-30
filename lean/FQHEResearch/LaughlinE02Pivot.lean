import FQHEResearch.LaughlinE02Gram
import FQHEResearch.LaughlinE02Rearrange

/-! Select one feature for each rectangle label. The south slots
occupy the last b rows and the north slots use the first a. -/

open Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b A : ℕ} {d : ℤ}

def basePerm (e : Layout N a b) : Perm (Fin N) :=
  ((e.trans (Equiv.sumCongr Fin.revPerm (Equiv.refl _))).trans finSumFinEquiv).trans
    (finCongr (layout_size e).symm)

theorem base_left (e : Layout N a b) (i : Fin a) :
    (basePerm e (left e i)).val = i.rev.val := by
  simp [basePerm, left]

theorem base_right (e : Layout N a b) (j : Fin b) :
    (basePerm e (right e j)).val = a + j.val := by
  simp [basePerm, right]

theorem perm_eq (e : Layout N a b) {σ τ : Perm (Fin N)}
    (hl : ∀ i, (σ (left e i)).val = (τ (left e i)).val)
    (hr : fixed e σ = fixed e τ) : σ = τ := by
  ext i
  obtain ⟨k,rfl⟩ := e.symm.surjective i
  cases k with
  | inl i => exact hl i
  | inr j => exact congrArg Fin.val (congrFun hr j)

theorem perm_rows (e : Layout N a b) (σ : Perm (Fin N))
    (h : fixed e σ = fixed e (basePerm e)) :
    ∃ τ : Perm (Fin a), ∀ i, (σ (left e i)).val = (τ i).rev.val := by
  have hb (i : Fin a) : (σ (left e i)).val < a := by
    by_contra hn
    have hs := layout_size e
    let j : Fin b := ⟨(σ (left e i)).val - a, by omega⟩
    have hj : σ (right e j) = σ (left e i) := by
      rw [show σ (right e j) = basePerm e (right e j) from congrFun h j]
      apply Fin.ext
      rw [base_right]
      dsimp [j]; omega
    have hh := σ.injective hj
    simp [right, left] at hh
  let f := fun i : Fin a => (⟨(σ (left e i)).val, hb i⟩ : Fin a).rev
  have hi : Function.Injective f := by
    intro i j hij
    have he := congrArg Fin.val (Fin.rev_injective hij)
    have eq := σ.injective (show σ (left e i) = σ (left e j) from Fin.ext he)
    simpa [left] using eq
  let τ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩)
  refine ⟨τ, fun i => ?_⟩
  change _ = (f i).rev.val
  simp [f]

def cols (q : Label a A d) : Exp a := fun i => q.val i + i.val

theorem cols_strict (q : Label a A d) : StrictMono (cols q) :=
  fun _ _ h => Nat.add_lt_add_of_le_of_lt (q.property.2.1 h.le) h

def pivot (hA : A ≤ N-1) (q : Label a A d) (i : Fin a) : Fin N :=
  ⟨cols q i, by have := center_lt q i; simp only [cols, center, shifted, one_mul] at *; omega⟩

theorem pivot_center (e : Layout N a b) (hA : A ≤ N-1) (q : Label a A d) :
    positions e (basePerm e) (pivot hA q) = center q := by
  funext i
  rw [positions, base_left]
  simp only [center, shifted, one_mul, pivot, cols, Fin.val_rev]
  omega

theorem pivot_min (e : Layout N a b) (hA : A ≤ N-1) (q : Label a A d) (σ : Perm (Fin N))
    (h : fixed e σ = fixed e (basePerm e))
    (hm : moment (positions e σ (pivot hA q)) ≤ moment (center q)) :
    σ = basePerm e := by
  obtain ⟨τ,ht⟩ := perm_rows e σ h
  let f : Exp a := fun i => i.rev.val
  have hf : Antitone f := by
    intro i j hij
    simp only [f, Fin.val_rev]
    omega
  have he : positions e σ (pivot hA q) = (f ∘ τ) + cols q := by
    funext i
    rw [positions, ht]; rfl
  have hb : center q = f + cols q := by
    rw [← pivot_center e hA q]
    funext i
    rw [positions, base_left]; rfl
  rw [he, hb] at hm
  have ht' := moment_min hf (cols_strict q) τ hm
  exact perm_eq e (fun i => by rw [ht, base_left]; exact congrFun ht' i) h

end FQHEResearch.Laughlin.Boson
