import FQHEResearch.StaticD05Intersection
import FQHEResearch.StaticD05Grade

/-! Pair jets on all six edges glue precisely when they glue on each
of the seven cuts. This version allows arbitrary degrees. -/

namespace FQHEResearch.StaticD05.Four
open MvPolynomial StaticD03.Plane
noncomputable section

variable {r d : ℕ} {f : Fin 6 → P 4}

def Compatible (r : ℕ) (f : Fin 6 → P 4) :=
  ∀ t, ∃ g, ∀ e, Inside t e → line e ^ r ∣ f e - g

theorem glue_aux (h : Compatible r f) (S : Finset (Fin 6)) :
    ∃ g, ∀ e ∈ S, line e ^ r ∣ f e - g := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert e S he ih =>
    obtain ⟨g,hg⟩ := ih
    have hc (t) (ht : Inside t e) :
        ∃ y, line e ^ r ∣ f e - g - product r (S.filter (Inside t))*y := by
      obtain ⟨u,hu⟩ := h t
      have hd : product r (S.filter (Inside t)) ∣ u-g := by
        apply product_dvd
        intro i hi
        obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
        convert dvd_sub (hg i hi) (hu i hi') using 1; ring
      obtain ⟨y,hy⟩ := hd
      exact ⟨y,by rw [← hy,sub_sub_sub_cancel_right]; exact hu e ht⟩
    obtain ⟨z,hz⟩ := intersect_cuts he hc
    refine ⟨g + product r S*z, fun i hi => ?_⟩
    rw [← sub_sub]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hz
    · exact dvd_sub (hg i hi) (dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem (fun i => line i ^ r) hi) z)

theorem glue_iff (hf : ∀ e, Relative 4 d (f e)) :
    (∃ g, Relative 4 d g ∧ ∀ e, line e^r ∣ f e - g) ↔ Compatible r f := by
  constructor
  · rintro ⟨g,_,hg⟩ t
    exact ⟨g,fun i _ => hg i⟩
  · intro h
    obtain ⟨g,hg⟩ := glue_aux h Finset.univ
    exact ⟨_,center_relative 0 g d,fun e => project_congr 0 (hf e)
      (relative_difference_pow (ends e).1 (ends e).2 r) (hg e (Finset.mem_univ _))⟩

end
end FQHEResearch.StaticD05.Four
