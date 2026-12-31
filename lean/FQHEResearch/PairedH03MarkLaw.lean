import FQHEResearch.PairedH03Swap

/-! Specializing the exchange polynomial preserves the cubic congruence
for arbitrary additional marks. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge JainA02Eq15MixedFactor JainA02CompactEq14
open JainA02Eq15Product

variable {I : Type} [DecidableEq I] [Fintype I] {k s : ℕ} {T : RPoly k s}
  {u : Fin k → I} {a : Fin s → I} {i j : Fin k}

open JainA02RelativeIdeal JainA05PairMap JainA02FiveShiftFactors

structure Law (t : ℂ) (T : RPoly k s) : Prop extends Reduced T where
  move : ∀ q : SingleHole.Sites k s,
    (X (.inl q.j) - X (.inl q.i))^3 ∣ C t * rename (q.mark q.i) T +
      C (2*(t-1)) * rename (q.mark q.j) T

variable {t : ℂ}

theorem disk_law {N : ℕ} {p : P N} {f : Fin (N+1) → PairVar k s}
    (hp : Contact t p) (hf : Paired f)
    (hT : rename f p = Eq14GroupedFactor k s * T) (L : Reduced T) : Law t T :=
  ⟨L,exchange hp hf hT L⟩

omit [Fintype I] [DecidableEq I] in
theorem reverse_power {x y : I} {m : ℕ} {F : MvPolynomial I ℂ}
    (h : (X x-X y)^m ∣ F) : (X y-X x)^m ∣ F := by
  have he : (X y-X x : MvPolynomial I ℂ) ∣ X x-X y := by
    rw [← neg_sub (X y) (X x)]
    exact dvd_neg.mpr (dvd_refl _)
  exact (pow_dvd_pow_of_dvd he m).trans h

omit [Fintype I] in
theorem Law.exchange_at (H : Law t T) (hij : i ≠ j)
    {r : Fin s} (hr : a r = u i) (hi : 2 ≤ multiplicityAt a (u i)) :
    (X (u i)-X (u j))^3 ∣ C t * markValue u a T +
      C (2*(t-1)) * markValue u (Function.update a r (u j)) T := by
  obtain ⟨l,hl,hlr⟩ := other_mark (t:=r) hi
  let q : SingleHole.Sites k s := ⟨i,j,l,r,hij,hlr⟩
  have he (b) : Sum.elim u a ∘ q.mark b = Sum.elim u (Function.update a r (u b)) := by
    funext x
    cases x with
    | inl _ => rfl
    | inr v =>
      by_cases h : v = l
      · simp [h,q,SingleHole.Sites.mark,hl,hlr]
      by_cases h' : v = r <;> simp [q,SingleHole.Sites.mark,h,h',hlr.symm]
  obtain ⟨D,hD⟩ := H.move q
  have h := congrArg (rename (R:=ℂ) (Sum.elim u a)) hD
  have hq : Function.update a r (u q.i) = a := by
    change Function.update a r (u i) = a
    rw [← hr,Function.update_eq_self]
  simp only [map_add,map_mul,map_pow,map_sub,rename_X,rename_C,rename_rename,he,hq] at h
  rw [map_mul (C (σ:=I)),map_sub (C (σ:=I))]
  exact reverse_power ⟨rename (Sum.elim u a) D,h⟩

omit [Fintype I] [DecidableEq I] in
theorem cancel_constant {z : ℂ} {F Q : MvPolynomial I ℂ}
    (hz : z ≠ 0) (h : F ∣ C z * Q) : F ∣ Q := by
  have he := dvd_mul_of_dvd_right h (C z⁻¹)
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul] at he

end FQHEResearch.PairedH03
