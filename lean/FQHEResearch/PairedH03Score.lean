import FQHEResearch.PairedH03Swap

/-! A finite integer score orders markings, first by occupied centers
and then by double centers. Only occupied fibers are counted. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge JainA02Eq15MixedFactor JainA02CompactEq14
open JainA02Eq15Product

variable {I : Type} [DecidableEq I] [Fintype I] {k s : ℕ} {T : RPoly k s}
  {u : Fin k → I} {a : Fin s → I} {i j : Fin k}

def rate (k n : ℕ) := if n = 0 then 0 else k+n

def score (u : Fin k → I) (a : Fin s → I) :=
  ∑ i, rate k (multiplicityAt a (u i))

structure Good (u : Fin k → I) (a : Fin s → I) : Prop where
  inj : Function.Injective u
  center : ∀ i, multiplicityAt a (u i) ≤ 2
  free : ∀ x, x ∉ Set.range u → multiplicityAt a x ≤ 1

structure Best (u : Fin k → I) (a : Fin s → I) (T : RPoly k s) : Prop extends Good u a where
  active : markValue u a T ≠ 0
  maximal : ∀ {J : Type} [DecidableEq J] [Fintype J] (w : Fin k → J) (b : Fin s → J),
    Good w b → markValue w b T ≠ 0 → score w b ≤ score u a

omit [Fintype I] in
theorem Good.bound (h : Good u a) : score u a ≤ k*(k+2) := by
  have he : k*(k+2) = ∑ _ : Fin k, (k+2) := by simp
  rw [he,score]
  apply Finset.sum_le_sum
  intro i _
  have := h.center i
  unfold rate
  split <;> omega

omit [Fintype I] in
theorem Good.transfer (h : Good u a) (r : Fin s) (hj : multiplicityAt a (u j) < 2) :
    Good u (Function.update a r (u j)) := by
  refine ⟨h.inj,?_,?_⟩
  · intro l
    have g := mult_move a r (u j) (u l)
    have e := h.center l
    by_cases hl : u j = u l
    · rw [← hl] at g ⊢
      split_ifs at g <;> omega
    rw [if_neg hl] at g
    omega
  · intro x hx
    have g := mult_move a r (u j) x
    rw [if_neg (show u j ≠ x from fun he => hx ⟨j,he⟩)] at g
    have := h.free x hx
    omega

theorem best_exists (hn : T ≠ 0) : ∃ (I : Type) (_d : DecidableEq I) (_c : Fintype I)
    (u : Fin k → I) (a : Fin s → I), Best u a T := by
  classical
  let H := fun n => ∃ (J : Type) (_d : DecidableEq J) (_c : Fintype J)
    (w : Fin k → J) (b : Fin s → J), Good w b ∧ markValue w b T ≠ 0 ∧ score w b = n
  let f := Sum.inl (α:=Fin k) (β:=Fin s)
  let g := Sum.inr (α:=Fin k) (β:=Fin s)
  have h : H (score f g) := by
    refine ⟨PairVar k s,inferInstance,inferInstance,f,g,⟨Sum.inl_injective,?_,?_⟩,?_,rfl⟩
    · simp [multiplicityAt,f,g]
    · rintro (x|x) hx
      · exact False.elim (hx ⟨x,rfl⟩)
      rw [show Sum.inr x = g x from rfl,mult_inj (u:=g) Sum.inr_injective]
    · have he : Sum.elim f g = id := by funext x; cases x <;> rfl
      rw [markValue,he,rename_id]
      exact hn
  obtain ⟨J,d,c,w,b,hg,ha,he⟩ := Nat.findGreatest_spec (show score f g ≤ k*(k+2) by
    obtain ⟨_,_,_,_,_,L,_,e⟩ := h; rw [← e]; exact L.bound) h
  refine ⟨J,d,c,w,b,⟨hg,ha,?_⟩⟩
  intro I d' c' u a hu hn'
  rw [he]
  exact Nat.le_findGreatest hu.bound ⟨I,d',c',u,a,hu,hn',rfl⟩

end FQHEResearch.PairedH03
