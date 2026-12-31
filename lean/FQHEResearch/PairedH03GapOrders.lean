import FQHEResearch.PairedH03Edges
import FQHEResearch.PairedH03Layout

/-! Transfer the local difference orders to the canonical labels. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge

variable {k s : ℕ} {q : Shape} {u : Fin k → Labels q} {a : Fin s → Labels q}
  {T : RPoly k s}

variable {t : ℂ} {x y : Labels q} {r d : ℕ}

theorem Layout.center_at (L : Layout q u a) (hx : labelWeight x = (1,r)) :
    ∃ i, u i = x ∧ multiplicityAt a (u i) = r := by
  have h := (L x).trans hx
  obtain ⟨i,hi⟩ := marked (a:=u) (i:=x) (show 0 < multiplicityAt u x by
    rw [show multiplicityAt u x = 1 from congrArg Prod.fst h]; decide)
  exact ⟨i,hi,by rw [hi]; exact congrArg Prod.snd h⟩

theorem Layout.free_at (L : Layout q u a) (H : Best u a T) (hr : r < 2)
    (hx : labelWeight x = (1,r)) (hy : labelWeight y = (0,1)) :
    X y - X x ∣ markValue u a T := by
  obtain ⟨i,rfl,hi⟩ := L.center_at hx
  have h := (L y).trans hy
  have hu := (mult_zero_iff u y).mp (congrArg Prod.fst h)
  have ha : multiplicityAt a y = 1 := congrArg Prod.snd h
  obtain ⟨j,hj⟩ := marked (a:=a) (i:=y) (by omega)
  rw [← hj] at hu ⊢
  exact H.free_dvd _ hu (hi.trans_lt hr)

theorem Layout.gap_at (L : Layout q u a) {p : ℕ}
    (hx : labelWeight x = (1,r)) (hy : labelWeight y = (1,d)) (hne : x ≠ y)
    (h : ∀ i j, i ≠ j → multiplicityAt a (u i) = d → multiplicityAt a (u j) = r →
      (X (u i) - X (u j))^p ∣ markValue u a T) :
    (X y - X x)^p ∣ markValue u a T := by
  obtain ⟨j,rfl,hj⟩ := L.center_at hx
  obtain ⟨i,rfl,hi⟩ := L.center_at hy
  exact h i j (fun h => hne (congrArg u h.symm)) hi hj

theorem Best.factor (H : Best u a T) (L : Layout q u a) (M : Law t T) (ht : t ≠ 0) :
    extraFactor q (penalty t) ∣ markValue u a T := by
  apply gaps_dvd
  rintro (e|e|e|e|e|e|e)
  · apply L.gap_at (x:=doubleLabel (q:=q) e.val.1) (y:=doubleLabel (q:=q) e.val.2)
      (r:=2) (d:=2) rfl rfl (ends_ne (q:=q) (.inl e))
    exact fun _ _ h => M.full H.inj h
  · apply L.gap_at (x:=singleLabel (q:=q) e.val.1) (y:=singleLabel (q:=q) e.val.2)
      (r:=1) (d:=1) rfl rfl (ends_ne (q:=q) (.inr (.inl e)))
    exact fun _ _ h hi hj => M.toReduced.equal_square H.inj h (by omega) (by omega)
  · apply L.gap_at (x:=doubleLabel (q:=q) e.1) (y:=singleLabel (q:=q) e.2)
      (r:=2) (d:=1) rfl rfl (by simp [doubleLabel,singleLabel])
    exact fun _ _ h hi hj => reverse_power (M.partial_order H.inj h.symm hj hi)
  · apply L.gap_at (x:=emptyLabel (q:=q) e.1) (y:=doubleLabel (q:=q) e.2)
      (r:=0) (d:=2) rfl rfl (by simp [emptyLabel,doubleLabel])
    exact fun _ _ h => H.double_empty M ht h
  · apply L.gap_at (x:=emptyLabel (q:=q) e.1) (y:=singleLabel (q:=q) e.2)
      (r:=0) (d:=1) rfl rfl (by simp [emptyLabel,singleLabel])
    intro i j h hi _
    rw [show gapPower (penalty t) (q:=q) (.inr (.inr (.inr (.inr (.inl e))))) = 1 from rfl,
      pow_one]
    exact SingleHole.diagonal_dvd (M.toReduced.pin h (by omega))
  · rw [gapPower,pow_one] <;> try simp
    exact L.free_at (x:=emptyLabel (q:=q) e.1) (y:=freeLabel (q:=q) e.2) H (r:=0) (by decide) rfl rfl
  · rw [gapPower,pow_one] <;> try simp
    exact L.free_at (x:=singleLabel (q:=q) e.1) (y:=freeLabel (q:=q) e.2) H (r:=1) (by decide) rfl rfl

end FQHEResearch.PairedH03
