import FQHEResearch.PairedH03Swap

/-! Releasing one mark into an extra independent variable, then restoring
it, transports difference powers from a smaller marking. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge JainA02Eq15MixedFactor JainA02CompactEq14
open JainA02Eq15Product

variable {I : Type} [DecidableEq I] [Fintype I] {k s : ℕ} {T : RPoly k s}
  {u : Fin k → I} {a : Fin s → I} {i j : Fin k}

def release (a : Fin s → I) (r : Fin s) := Function.update (some ∘ a) r none

omit [Fintype I] in
theorem release_count (a : Fin s → I) (r : Fin s) (x : I) :
    multiplicityAt (release a r) (some x) + (if a r = x then 1 else 0) =
      multiplicityAt a x := by
  simpa [multiplicityAt,release] using mult_move (some ∘ a) r none (some x)

omit [Fintype I] [DecidableEq I] in
theorem restore {m : ℕ} {r : Fin s}
    (h : (X (some (u i))-X (some (u j)))^m ∣ markValue (some ∘ u) (release a r) T) :
    (X (u i)-X (u j))^m ∣ markValue u a T := by
  let g := fun x : Option I => x.getD (a r)
  have hu : g ∘ some ∘ u = u := rfl
  have ha : g ∘ release a r = a := by
    funext l
    by_cases h : l = r
    · simp [release,h,g]
    simp [release,h,g]
  obtain ⟨D,hD⟩ := h
  have he := congrArg (rename (R:=ℂ) g) hD
  rw [mark_map,hu,ha,map_mul,map_pow,map_sub,rename_X,rename_X] at he
  exact ⟨_,he⟩

set_option maxHeartbeats 500000 in
theorem Reduced.two_one (L : Reduced T) (hu : Function.Injective u) (hij : i ≠ j)
    (hi : multiplicityAt a (u i) = 2) (hj : multiplicityAt a (u j) = 1) :
    (X (u i)-X (u j))^2 ∣ markValue u a T := by
  obtain ⟨r,hr⟩ := marked (a:=a) (i:=u i) (by omega)
  have h := release_count a r (u i)
  have g := release_count a r (u j)
  rw [if_pos hr] at h
  rw [if_neg (by rw [hr]; exact hu.ne hij)] at g
  have hin : Function.Injective (some ∘ u) := fun _ _ h => hu (Option.some.inj h)
  have h₁ : multiplicityAt (release a r) ((some ∘ u) i) = 1 := by
    change multiplicityAt (release a r) (some (u i)) = _
    omega
  have h₂ : multiplicityAt (release a r) ((some ∘ u) j) = 1 := by
    change multiplicityAt (release a r) (some (u j)) = _
    omega
  have hd := L.equal_square (a:=release a r) (u:=some ∘ u) hin hij (h₁.symm ▸ Nat.zero_lt_one : 0 < multiplicityAt (release a r) ((some ∘ u) i)) (h₁.trans h₂.symm)
  exact restore (a:=a) (u:=u) (i:=i) (j:=j) (r:=r) (m:=2) (T:=T) hd

end FQHEResearch.PairedH03
