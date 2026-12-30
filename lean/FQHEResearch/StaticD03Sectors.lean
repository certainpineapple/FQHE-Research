import FQHEResearch.StaticD03Magnetic
import FQHEResearch.StaticD03TensorLabel

/-! Magnetic support of a five-body matrix element. The complement
contains every allowed occupation outside the prescribed polar sector. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S]

def ledger (x : S → Orb) : Multiset ℕ := Finset.univ.val.map (deficit ∘ x)

def legal (N : ℕ) (x : S → Orb) : Prop := ∀ i, valid N (x i)

omit [DecidableEq S] in
theorem ledger_perm (x : S → Orb) (σ : Equiv.Perm S) : ledger (x ∘ σ) = ledger x := by
  have he : Finset.univ.map σ.toEmbedding = Finset.univ := by ext i; simp
  conv_rhs => unfold ledger; rw [← he]
  rw [Finset.map_val, Multiset.map_map]
  rfl

omit [DecidableEq S] in
theorem ledger_card (x : S → Orb) : (ledger x).card = Fintype.card S := by
  simp [ledger]

theorem ledger_pair (x : S → Orb) {i j : S} (h : i ≠ j) :
    ledger x = deficit (x i) ::ₘ deficit (x j) ::ₘ
      ((Finset.univ.erase i).erase j).val.map (deficit ∘ x) := by
  have he : (Finset.univ : Finset S).val = i ::ₘ j ::ₘ
      ((Finset.univ.erase i).erase j).val := by
    rw [Finset.erase_val, Multiset.cons_erase
      (show j ∈ (Finset.univ.erase i).val from Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩), Finset.erase_val,
      Multiset.cons_erase (show i ∈ Finset.univ.val from Finset.mem_univ _)]
  rw [ledger, he, Multiset.map_cons, Multiset.map_cons]
  rfl

theorem piece_channel {N A B : ℕ} (g : Orb → ℝ) (K : Chart.Pair → Chart.Pair → ℝ)
    (hm : ∀ a b, K a b ≠ 0 → momentum a = momentum b ∧
      (momentum a ≤ A ∨ 2*(N+2) ≤ momentum a + B))
    (hN : A+B < N+2) {x y : S → Orb} (hx : legal N x) (hy : legal N y)
    {i j : S} (h : piece g K x y i j ≠ 0) :
    core (N+2) A B (ledger x) ↔ core (N+2) A B (ledger y) := by
  have hij : i ≠ j := by intro he; exact h (if_pos he)
  obtain ⟨h₁,h₂⟩ := active_piece g K h
  obtain ⟨hp,hr⟩ := hm _ _ h₁
  let T := (Finset.univ.erase i).erase j
  let c : Channel := ⟨T.val.map (deficit ∘ x), momentum (x i,x j)⟩
  have he : T.val.map (deficit ∘ x) = T.val.map (deficit ∘ y) := by
    apply Multiset.map_congr rfl
    intro k hk
    have ht : k ∈ T := hk
    obtain ⟨hj,hi,_⟩ := by simpa only [T, Finset.mem_erase] using ht
    exact congrArg deficit (h₂ k hi hj)
  apply same_sector hN (show retained (N+2) A B c from hr)
  · exact ⟨_,_,deficit_bound (hx i),deficit_bound (hx j),rfl,ledger_pair x hij⟩
  · refine ⟨_,_,deficit_bound (hy i),deficit_bound (hy j),hp.symm,?_⟩
    rw [ledger_pair y hij]
    change _ = _ ::ₘ _ ::ₘ T.val.map (deficit ∘ x)
    rw [he]

end
end FQHEResearch.StaticD03.Sphere