import FQHEResearch.StaticD05Binary

/-! Constructive proof of (D.27). Impose the other linear factors
one at a time while decreasing the required jet order in the first term. -/

namespace FQHEResearch.StaticD05
open MvPolynomial JainDifferencePrime StaticD03.Plane
noncomputable section

theorem isolate (u : Fin 3) (k : ℕ) (L : List (Fin 3)) (hne : u ∉ L)
    {d : ℕ} {f : P 3} (hf : Relative 3 d f) (hd : k + L.length ≤ d+1) :
    ∃ g, Relative 3 d g ∧ factor u ^ k ∣ f-g ∧ (L.map factor).prod ∣ g := by
  induction k generalizing d f L with
  | zero => exact ⟨0, .zero _, by simp, dvd_zero _⟩
  | succ k ih =>
    induction L generalizing d f with
    | nil => exact ⟨f, hf, by simp, by simp⟩
    | cons v L hl =>
      simp only [List.length_cons] at hd
      simp only [List.mem_cons, not_or] at hne
      obtain ⟨a,b,ha,hb,he⟩ := split_binary u v hne.1 hf (by omega)
      obtain ⟨x,hx,hu,hL⟩ := ih (v :: L) (by simp [hne.1,hne.2]) ha
        (by simp only [List.length_cons]; omega)
      obtain ⟨y,hy,hv,ht⟩ := hl hne.2 hb (by omega)
      refine ⟨factor u * x + factor v * y, ?_, ?_, ?_⟩
      · have h : d-1+1 = d := by omega
        exact h ▸ (hx.step (edge u).1 (edge u).2).add (hy.step (edge v).1 (edge v).2)
      · rw [he, show factor u*a + factor v*b - (factor u*x + factor v*y) =
          factor u*(a-x) + factor v*(b-y) by ring]
        apply dvd_add _ (dvd_mul_of_dvd_right hv _)
        rw [pow_succ']
        exact mul_dvd_mul (dvd_refl _) hu
      · apply dvd_add (dvd_mul_of_dvd_right hL _)
        simp only [List.map_cons, List.prod_cons]
        exact mul_dvd_mul (dvd_refl _) ht

theorem isolate_edge (u : Fin 3) (r : ℕ) {d : ℕ} {f : P 3}
    (hf : Relative 3 d f) (hd : 3*r ≤ d+1) :
    ∃ g, Relative 3 d g ∧ factor u ^ r ∣ f-g ∧ ∀ j, j ≠ u → factor j ^ r ∣ g := by
  obtain ⟨v,w,hv,hw,hu⟩ := (show ∀ u : Fin 3, ∃ v w, u ≠ v ∧ u ≠ w ∧
    ∀ j, j ≠ u → j = v ∨ j = w by decide) u
  obtain ⟨g,hg,he,ht⟩ := isolate u r (List.replicate r v ++ List.replicate r w)
    (by simp [List.mem_replicate,hv,hw]) hf (by simp; omega)
  simp only [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate] at ht
  refine ⟨g,hg,he,fun j hj => ?_⟩
  rcases hu j hj with h | h
  · rw [h]; exact (dvd_mul_right _ _).trans ht
  · rw [h]; exact (dvd_mul_left _ _).trans ht

/-- Simultaneous interpolation of arbitrary binary jets at the three pair lines. -/
theorem simultaneous {r d : ℕ} (hd : 3*r ≤ d+1) (f : Fin 3 → P 3)
    (hf : ∀ i, Relative 3 d (f i)) :
    ∃ g, Relative 3 d g ∧ ∀ i, factor i ^ r ∣ f i - g := by
  choose g hg he ht using fun i => isolate_edge i r (hf i) hd
  refine ⟨∑ i, g i, ?_, fun i => ?_⟩
  · rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)
  · rw [← Finset.add_sum_erase _ g (Finset.mem_univ i), ← sub_sub]
    exact dvd_sub (he i) (Finset.dvd_sum fun j hj => ht j i (Finset.mem_erase.mp hj).1.symm)

end
end FQHEResearch.StaticD05
