import FQHEResearch.LaughlinE02Transpose
import FQHEResearch.LaughlinE02Pivot

/-! Complementary index sets for the Jacobi minor identity.
The unused exponents are the reflected exponents of the transpose. -/

open Equiv
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {N a b A : ℕ} {d : ℤ}

def first (hn : N = a+b) (i : Fin a) : Fin N := ⟨i.val, by omega⟩
def last (hn : N = a+b) (j : Fin b) : Fin N := ⟨N-1-j.val, by omega⟩

def frontIndex (q : Label a N d) (i : Fin a) : Fin N :=
  ⟨cols q i, by
    have := (q.property.2.2.1 i).trans (width_two a N).le
    unfold cols
    omega⟩

def backIndex (hn : N = a+b) (q : Label a N d) (j : Fin b) : Fin N :=
  ⟨N-1-(trRows b q.val j + j.val), by omega⟩

theorem front_strict (q : Label a N d) : StrictMono (frontIndex q) := cols_strict q

theorem back_strict (hn : N = a+b) (q : Label a N d) : StrictAnti (backIndex hn q) := by
  intro j k hjk
  have hm := tr_mono b q.val hjk.le
  have := tr_le q.val k
  change N-1-(trRows b q.val k + k.val) < N-1-(trRows b q.val j + j.val)
  omega

theorem cross_order (hn : N = a+b) (q : Label a N d) (i : Fin a) (j : Fin b) :
    if j.rev.val < q.val i then backIndex hn q j < frontIndex q i
    else frontIndex q i < backIndex hn q j := by
  have ht := tr_cell q.property.2.1 i j
  have hb := tr_le q.val j
  split <;> simp only [Fin.lt_def, backIndex, frontIndex, cols, Fin.val_rev] at * <;> omega

def pack (hn : N = a+b) (q : Label a N d) : Fin a ⊕ Fin b ≃ Fin N :=
  Equiv.ofBijective (Sum.elim (frontIndex q) (backIndex hn q)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [hn]⟩
    have he (i : Fin a) (j : Fin b) : frontIndex q i ≠ backIndex hn q j := by
      have h := cross_order hn q i j
      split at h
      · exact h.ne'
      · exact h.ne
    rintro (i|j) (k|l) h
    · exact congrArg Sum.inl ((front_strict q).injective h)
    · exact (he _ _ h).elim
    · exact (he _ _ h.symm).elim
    · exact congrArg Sum.inr ((back_strict hn q).injective h))

def standard (hn : N = a+b) : Fin a ⊕ Fin b ≃ Fin N :=
  ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv).trans
    (finCongr hn.symm)

@[simp] theorem standard_inl (hn : N = a+b) (i : Fin a) :
    standard hn (.inl i) = first hn i := by
  apply Fin.ext
  simp [standard, first]

@[simp] theorem standard_inr (hn : N = a+b) (j : Fin b) :
    standard hn (.inr j) = last hn j := by
  apply Fin.ext
  simp [standard, last]
  omega

def shuffle (hn : N = a+b) (q : Label a N d) : Perm (Fin N) :=
  (standard hn).symm.trans (pack hn q)

@[simp] theorem shuffle_first (hn : N = a+b) (q : Label a N d) (i : Fin a) :
    shuffle hn q (first hn i) = frontIndex q i := by
  rw [← standard_inl, shuffle, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

@[simp] theorem shuffle_last (hn : N = a+b) (q : Label a N d) (j : Fin b) :
    shuffle hn q (last hn j) = backIndex hn q j := by
  rw [← standard_inr, shuffle, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl

end FQHEResearch.Laughlin.Boson
