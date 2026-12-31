import FQHEResearch.PairedH03Score

/-! Relabel a marking by four consecutive sets of variables: empty,
double, single, and free. Labels not used by either map are discarded. -/
noncomputable section
namespace FQHEResearch.PairedH03
open Finset

abbrev Labels (q : Shape) := (Fin q.A ⊕ Fin q.b) ⊕ (Fin q.l ⊕ Fin q.v)

variable {k s : ℕ} {I : Type} [DecidableEq I] [Fintype I]
  {u : Fin k → I} {a : Fin s → I} {q : Shape}

def bin (u : Fin k → I) (a : Fin s → I) (x : I) :=
  (multiplicityAt u x,multiplicityAt a x)

def labelWeight : Labels q → ℕ × ℕ
  | .inl (.inl _) => (1,0)
  | .inl (.inr _) => (1,2)
  | .inr (.inl _) => (1,1)
  | .inr (.inr _) => (0,1)

def Layout (q : Shape) (u : Fin k → Labels q) (a : Fin s → Labels q) :=
  ∀ x, bin u a x = labelWeight x

abbrev points (u : Fin k → I) (a : Fin s → I) (r : ℕ × ℕ) := {x : I // bin u a x = r}

def profile (u : Fin k → I) (a : Fin s → I) : Shape :=
  ⟨Fintype.card (points u a (1,0)), Fintype.card (points u a (1,1)),
    Fintype.card (points u a (1,2)), Fintype.card (points u a (0,1))⟩

def listBin (u : Fin k → I) (a : Fin s → I) (r : ℕ × ℕ) :=
  (Fintype.equivFin (points u a r)).symm

def entry (u : Fin k → I) (a : Fin s → I) : Labels (profile u a) → I
  | .inl (.inl i) => (listBin u a (1,0) i).val
  | .inl (.inr i) => (listBin u a (1,2) i).val
  | .inr (.inl i) => (listBin u a (1,1) i).val
  | .inr (.inr i) => (listBin u a (0,1) i).val

theorem entry_bin (x : Labels (profile u a)) : bin u a (entry u a x) = labelWeight x := by
  rcases x with (i|i)|(i|i)
  · exact (listBin u a (1,0) i).prop
  · exact (listBin u a (1,2) i).prop
  · exact (listBin u a (1,1) i).prop
  · exact (listBin u a (0,1) i).prop

theorem entry_inj (u : Fin k → I) (a : Fin s → I) : Function.Injective (entry u a) := by
  intro x y h
  have he := congrArg (bin u a) h
  rw [entry_bin,entry_bin] at he
  have H (r : ℕ × ℕ) (i j : Fin (Fintype.card (points u a r)))
      (h : (listBin u a r i).val = (listBin u a r j).val) : i = j :=
    (listBin u a r).injective (Subtype.ext h)
  rcases x with (i|i)|(i|i) <;> rcases y with (j|j)|(j|j) <;> simp only [labelWeight] at he <;> try exact absurd he (by decide)
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq]
  · exact H (1,0) i j h
  · exact H (1,2) i j h
  · exact H (1,1) i j h
  · exact H (0,1) i j h

omit [Fintype I] in
theorem mult_zero_iff (u : Fin k → I) (x : I) :
    multiplicityAt u x = 0 ↔ x ∉ Set.range u := by
  simp [multiplicityAt,Finset.filter_eq_empty_iff,Set.mem_range]

end FQHEResearch.PairedH03
