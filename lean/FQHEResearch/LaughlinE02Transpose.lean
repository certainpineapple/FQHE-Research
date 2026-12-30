import FQHEResearch.LaughlinE02Labels

/-! Transpose Ferrers diagrams, in the increasing-parts convention.
An entry in column j of the conjugate counts the rows reaching that column. -/

open Equiv
namespace FQHEResearch.Laughlin.Boson
variable {a b A B N : ℕ} {d : ℤ}

def trRows (b : ℕ) (u : Exp a) : Exp b := fun j =>
  (Finset.univ.filter (fun i => j.rev.val < u i)).card

theorem tr_le (u : Exp a) (j : Fin b) : trRows b u j ≤ a := by
  simpa using Finset.card_le_univ (Finset.univ.filter (fun i => j.rev.val < u i))

theorem tr_mono (b : ℕ) (u : Exp a) : Monotone (trRows b u) := by
  intro j k hjk
  apply Finset.card_mono
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
  omega

theorem tr_cell {u : Exp a} (hu : Monotone u) (i : Fin a) (j : Fin b) :
    i.rev.val < trRows b u j ↔ j.rev.val < u i := by
  have he : trRows b u j = a - Fintype.card {k // u k ≤ j.rev.val} := by
    have h := Fintype.card_subtype_compl (fun k => u k ≤ j.rev.val)
    simp only [not_le, Fintype.card_fin, Fintype.card_subtype] at h
    rw [Fintype.card_subtype]
    exact h
  have hk := Tuple.lt_card_le_iff_apply_le_of_monotone u j.rev.val hu i
  rw [he, Fin.val_rev]
  omega

theorem columns_card (b n : ℕ) (hn : n ≤ b) :
    (Finset.univ.filter (fun j : Fin b => j.rev.val < n)).card = n := by
  rw [Finset.card_filter]
  change ∑ j, (if (Fin.revPerm (n := b) j).val < n then 1 else 0) = n
  rw [Equiv.sum_comp Fin.revPerm (fun j : Fin b => if j.val < n then 1 else 0)]
  rw [← Finset.sum_range (fun j => if j < n then 1 else 0), ← Finset.card_filter]
  have he : (Finset.range b).filter (fun j => j < n) = Finset.range n := by
    ext j; simp; omega
  rw [he, Finset.card_range]

theorem tr_twice {u : Exp a} (hu : Monotone u) (hb : ∀ i, u i ≤ b) :
    trRows a (trRows b u) = u := by
  funext i
  change (Finset.univ.filter (fun j : Fin b => i.rev.val < trRows b u j)).card = _
  simp_rw [tr_cell hu]
  exact columns_card b _ (hb i)

theorem tr_size (u : Exp a) (hb : ∀ i, u i ≤ b) : size (trRows b u) = size u := by
  have h : ∑ j, trRows b u j = ∑ i, u i := by
    simp only [trRows, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter, columns_card _ _ (hb i)]
  unfold size
  rw [← Nat.cast_sum, ← Nat.cast_sum, h]

/-- The column label used in the transposed minor. -/
def conjugate (h : A ≤ N) (hb : N ≤ B) (hn : N = a+b) (q : Label a A d) :
    Label b B d := by
  have hu (i) : q.val i ≤ b := by
    have := (q.property.2.2.1 i).trans (width_two a A).le
    omega
  refine ⟨trRows b q.val, ?_, tr_mono _ _, ?_, (tr_size q.val hu).trans q.property.2.2.2⟩
  · rw [width_two]; omega
  · intro j
    rw [width_two b B]
    have := tr_le q.val j
    omega

theorem conjugate_injective (h : A ≤ N) (hb : N ≤ B) (hn : N = a+b) :
    Function.Injective (conjugate (d := d) h hb hn) := by
  intro p q hp
  have hu (x : Label a A d) (i) : x.val i ≤ b := by
    have := (x.property.2.2.1 i).trans (width_two a A).le
    omega
  have he : trRows b p.val = trRows b q.val := congrArg Subtype.val hp
  apply Subtype.ext
  exact (tr_twice p.property.2.1 (hu p)).symm.trans
    ((congrArg (trRows a) he).trans (tr_twice q.property.2.1 (hu q)))

end FQHEResearch.Laughlin.Boson
