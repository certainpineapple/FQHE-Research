import FQHEResearch.PairedH03MarkLaw
import FQHEResearch.PairedH03Unmark

/-! On the two-plus-one stratum, the two evaluations are exchanged by
a center transposition. Their quadratic coefficients therefore agree.
This argument includes t = 2, where the two exchange rows coincide. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge JainA02Eq15MixedFactor JainA02CompactEq14
open JainA02Eq15Product

variable {I : Type} [DecidableEq I] [Fintype I] {k s : ℕ} {T : RPoly k s}
  {u : Fin k → I} {a : Fin s → I} {i j : Fin k}

variable {t : ℂ}

omit [Fintype I] in
theorem swap_cubic {x y : I} {F : MvPolynomial I ℂ} (h : (X x-X y)^2 ∣ F) :
    (X x-X y)^3 ∣ F - rename (Equiv.swap x y) F := by
  obtain ⟨Q,rfl⟩ := h
  have he : collapseAny y x ∘ Equiv.swap x y = collapseAny y x := by
    funext l
    by_cases hx : l = x
    · simp [hx,collapseAny]
    by_cases hy : l = y
    · simp [hy,collapseAny]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hx hy]
  have hd : X x-X y ∣ Q - rename (Equiv.swap x y) Q := by
    apply SingleHole.diagonal_dvd (a:=y) (b:=x)
    rw [map_sub,rename_rename,he,sub_self]
  rw [map_mul,map_pow,map_sub,rename_X,rename_X,Equiv.swap_apply_left,
    Equiv.swap_apply_right,show (X y-X x : MvPolynomial I ℂ)^2 = (X x-X y)^2 by ring,
    ← mul_sub,pow_succ]
  exact mul_dvd_mul (dvd_refl _) hd

theorem Law.cubic (H : Law t T) (ht : t ≠ critical)
    (hu : Function.Injective u) (hij : i ≠ j)
    (hi : multiplicityAt a (u i) = 2) (hj : multiplicityAt a (u j) = 1) :
    (X (u i)-X (u j))^3 ∣ markValue u a T := by
  obtain ⟨r,hr⟩ := marked (a:=a) (i:=u i) (by omega)
  have he := H.exchange_at hij hr hi.ge
  have hg := swap_cubic (H.toReduced.two_one hu hij hi hj)
  rw [H.toReduced.swap_move hu hij hr (by omega)] at hg
  apply cancel_constant (z:=t+2*(t-1)) (by
    intro h
    apply ht
    unfold critical
    linear_combination h/3)
  convert dvd_add he (dvd_mul_of_dvd_right hg (C (2*(t-1)))) using 1
  rw [map_add]
  ring

set_option maxHeartbeats 500000 in
theorem Law.double_cubic (H : Law t T) (ht : t ≠ critical)
    (hu : Function.Injective u) (hij : i ≠ j)
    (hi : multiplicityAt a (u i) = 2) (hj : multiplicityAt a (u j) = 2) :
    (X (u i)-X (u j))^3 ∣ markValue u a T := by
  obtain ⟨r,hr⟩ := marked (a:=a) (i:=u j) (by omega)
  have h := release_count a r (u i)
  have g := release_count a r (u j)
  rw [if_pos hr] at g
  rw [if_neg (by rw [hr]; exact hu.ne hij.symm)] at h
  have hin : Function.Injective (some ∘ u) := fun _ _ h => hu (Option.some.inj h)
  have h₁ : multiplicityAt (release a r) ((some ∘ u) i) = 2 := by
    change multiplicityAt (release a r) (some (u i)) = _
    omega
  have h₂ : multiplicityAt (release a r) ((some ∘ u) j) = 1 := by
    change multiplicityAt (release a r) (some (u j)) = _
    omega
  have hd := H.cubic ht (a:=release a r) (u:=some ∘ u) hin hij h₁ h₂
  exact restore (a:=a) (u:=u) (i:=i) (j:=j) (r:=r) (m:=3) (T:=T) hd

end FQHEResearch.PairedH03
