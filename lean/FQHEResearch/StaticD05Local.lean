import FQHEResearch.StaticD05Depth
import FQHEResearch.StaticD05Glue

/-! Only internal orders below 3r−1 enter the compatibility test.
The separation variable and all spectator coefficients are unrestricted. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane
noncomputable section

variable {t : Fin 7} {e : Fin 6} {r d : ℕ} {f : P 4}

theorem Deep.isolate (he : Inside t e) (k : ℕ) (L : List (Fin 6))
    (hne : e ∉ L) (hl : ∀ i ∈ L, Inside t i) (h : Deep t d f) (hd : k + L.length ≤ d+1) :
    ∃ g, line e^k ∣ f-g ∧ (L.map line).prod ∣ g := by
  induction k generalizing d f L with
  | zero => exact ⟨0, by simp, dvd_zero _⟩
  | succ k ih =>
    induction L generalizing d f with
    | nil => exact ⟨f, by simp, by simp⟩
    | cons v L ih' =>
      simp only [List.length_cons] at hd
      simp only [List.mem_cons, not_or] at hne
      obtain ⟨a,b,ha,hb,heq⟩ := h.split he (hl v (by simp)) hne.1 (by omega)
      obtain ⟨x,hu,hL⟩ := ih (v :: L) (by simp [hne.1,hne.2]) hl ha
        (by simp only [List.length_cons]; omega)
      obtain ⟨y,hv,ht⟩ := ih' hne.2 (fun i hi => hl i (by simp [hi])) hb (by omega)
      refine ⟨line e*x + line v*y, ?_, ?_⟩
      · rw [heq, show line e*a + line v*b - (line e*x + line v*y) =
          line e*(a-x) + line v*(b-y) by ring]
        apply dvd_add _ (dvd_mul_of_dvd_right hv _)
        rw [pow_succ']
        exact mul_dvd_mul (dvd_refl _) hu
      · apply dvd_add (dvd_mul_of_dvd_right hL _)
        simp only [List.map_cons, List.prod_cons]
        exact mul_dvd_mul (dvd_refl _) ht

theorem other_edges : ∀ t e, Inside t e →
    ∃ v w, e ≠ v ∧ e ≠ w ∧ Inside t v ∧ Inside t w ∧
      ∀ i, Inside t i → i ≠ e → i = v ∨ i = w := by decide

theorem Deep.correction (h : Deep t d f) (he : Inside t e) (hd : 3*r ≤ d+1) :
    ∃ g, line e^r ∣ f-g ∧ ∀ i, Inside t i → i ≠ e → line i^r ∣ g := by
  obtain ⟨v,w,hv,hw,hv',hw',hu⟩ := other_edges t e he
  obtain ⟨g,hg,ht⟩ := h.isolate he r (List.replicate r v ++ List.replicate r w)
    (by simp [List.mem_replicate,hv,hw]) (by
      intro i hi
      simp only [List.mem_append,List.mem_replicate] at hi
      rcases hi with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption) (by simp; omega)
  simp only [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate] at ht
  refine ⟨g,hg,fun i hi hn => ?_⟩
  rcases hu i hi hn with h' | h'
  · rw [h']; exact (dvd_mul_right _ _).trans ht
  · rw [h']; exact (dvd_mul_left _ _).trans ht

def LocalJets (r d : ℕ) (y : Fin 6 → P 4) (t : Fin 7) : Prop :=
  ∃ u, ∀ e, Inside t e → ∃ b, Deep t d b ∧ line e^r ∣ y e - u - b

theorem local_at {y : Fin 6 → P 4} (hd : 3*r ≤ d+1)
    (h : LocalJets r d y t) : ∃ g, ∀ e, Inside t e → line e^r ∣ y e - g := by
  obtain ⟨u,hu⟩ := h
  let S := Finset.univ.filter (Inside t)
  have hc (e : Fin 6) (he : e ∈ S) : ∃ g, line e^r ∣ y e-u-g ∧
      ∀ i, Inside t i → i ≠ e → line i^r ∣ g := by
    obtain ⟨b,hb,he'⟩ := hu e (Finset.mem_filter.mp he).2
    obtain ⟨g,hg,ht⟩ := hb.correction (Finset.mem_filter.mp he).2 hd
    exact ⟨g,by convert dvd_add he' hg using 1; ring,ht⟩
  choose! g hg ht using hc
  refine ⟨u + ∑ i ∈ S, g i,fun i hi => ?_⟩
  have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  rw [← sub_sub,← Finset.add_sum_erase _ g hm,← sub_sub]
  exact dvd_sub (hg i hm) (Finset.dvd_sum fun j hj =>
    ht j (Finset.mem_erase.mp hj).2 i hi (Finset.mem_erase.mp hj).1.symm)

theorem local_compatible {y : Fin 6 → P 4} (hd : 3*r ≤ d+1)
    (h : ∀ t, LocalJets r d y t) : Compatible r y := fun t => local_at hd (h t)

end
end FQHEResearch.StaticD05.Four
