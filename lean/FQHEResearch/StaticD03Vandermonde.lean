import FQHEResearch.StaticD03Expansion

/-! Degrees, reality and exchange characters of the four inputs in (D.7). -/

namespace FQHEResearch.StaticD03.Chart
open Plane MvPolynomial JainDifferencePrime
noncomputable section

variable {n l d : ℕ}

structure Input (l d : ℕ) (f : P (n+1)) : Prop where
  nonzero : f ≠ 0
  stats : Statistics l (Plane.pure f)
  degree : Degree d (Plane.pure f)
  real : RealWave (Plane.pure f)

theorem pure_input {f : P (n+1)} (hne : f ≠ 0)
    (hc : MvPolynomial.map (starRingEnd ℂ) f = f)
    (hs : ∀ i j, i ≠ j → rename (Equiv.swap i j) f = -f)
    (hd : f.IsHomogeneous d) (l r : ℕ) (hr : r = l ∨ r = l+2) :
    Input l (d*r) (f^r) := by
  letI : NoZeroDivisors (P (n+1)) := finiteMvPolynomial_noZeroDivisors ℂ _
  refine ⟨pow_ne_zero r hne, ?_, ?_, ?_⟩
  · intro i j hij b
    have hb : b ∘ Equiv.swap i j = (fun _ => false) ↔ b = fun _ => false := by
      constructor
      · intro h
        funext a
        obtain ⟨k,rfl⟩ := (Equiv.swap i j).surjective a
        exact congrFun h k
      · intro h
        rw [h]
        rfl
    have hp : (-1 : P (n+1))^r = (-1)^l := by
      rcases hr with rfl|rfl
      · rfl
      · simp [pow_add]
    unfold Plane.pure
    rw [if_congr hb rfl rfl]
    split_ifs
    · rw [map_pow, hs i j hij, neg_pow, hp]
    · rw [map_zero, mul_zero]
  · intro b
    unfold Plane.pure
    split_ifs with he
    · rw [(bars_eq_zero b).mpr he, add_zero]
      exact hd.pow r
    · exact isHomogeneous_zero _ _ _
  · intro b
    unfold Plane.pure
    split_ifs <;> simp [hc]

theorem anti_vandermonde (i j : Fin 3) (h : i ≠ j) :
    rename (Equiv.swap i j) vandermonde = -vandermonde := by
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals
    simp [vandermonde, Fin.prod_univ_three, factor, edge, difference, Equiv.swap_apply_def]
    ring

theorem north_input (l r : ℕ) (hr : r = l ∨ r = l+2) :
    Input l (3*r) (vandermonde^r) := by
  apply pure_input _ _ anti_vandermonde _ _ _ hr
  · simpa using vandermonde_ne 1
  · simp [vandermonde, factor, difference]
  · have h₁ (i : Fin 3) : (factor i).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
    simpa using IsHomogeneous.prod Finset.univ factor (fun _ => 1) (fun i _ => h₁ i)

theorem south_input (l r : ℕ) (hr : r = l ∨ r = l+2) :
    Input l r (delta^r) := by
  have ha (i j : Fin 2) (h : i ≠ j) : rename (Equiv.swap i j) delta = -delta := by
    have he : Equiv.swap i j = Equiv.swap (0 : Fin 2) 1 := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim | exact Equiv.swap_comm _ _
    rw [he]
    exact JainDifferenceParity.difference_rename_swap _ _
  have hd : delta.IsHomogeneous 1 := (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
  simpa using pure_input delta_ne (by simp [delta, difference]) ha hd l r hr

end
end FQHEResearch.StaticD03.Chart