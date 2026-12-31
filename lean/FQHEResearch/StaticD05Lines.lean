import FQHEResearch.StaticD05Cancel
import FQHEResearch.StaticD05Relative
import Mathlib.Data.Matrix.Notation

/-! Six labelled edges and the seven nontrivial four-particle cuts.
The first four cuts isolate a vertex. The last three are matchings. -/

namespace FQHEResearch.StaticD05.Four
open MvPolynomial JainDifferencePrime StaticD03.Plane
noncomputable section

def ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def side : Fin 7 → Fin 4 → Bool :=
  ![![true,false,false,false], ![false,true,false,false],
    ![false,false,true,false], ![false,false,false,true],
    ![true,true,false,false], ![true,false,true,false], ![true,false,false,true]]

def Inside (t : Fin 7) (e : Fin 6) : Prop := side t (ends e).1 = side t (ends e).2

instance (t : Fin 7) (e : Fin 6) : Decidable (Inside t e) := by unfold Inside; infer_instance

theorem cover : ∀ e a, ∃ t, Inside t e ∧ Inside t a := by decide

def line (e : Fin 6) : P 4 := difference (ends e).1 (ends e).2

theorem distinct : ∀ e, (ends e).1 ≠ (ends e).2 := by decide

theorem line_prime (e : Fin 6) : Prime (line e) := difference_prime _ _ (distinct e)

theorem line_separate {e a : Fin 6} (h : e ≠ a) : ¬line e ∣ line a := by
  have he : ∀ i j, i ≠ j → ¬((ends i).1 = (ends j).1 ∧ (ends i).2 = (ends j).2) := by decide
  have hr : ∀ i j, ¬((ends i).1 = (ends j).2 ∧ (ends i).2 = (ends j).1) := by decide
  exact distinct_difference_not_dvd _ _ _ _ (distinct e) (distinct a) (he _ _ h) (hr _ _)

def merge (e : Fin 6) := collapse (ends e).1 (ends e).2
def restrictLine (e : Fin 6) : P 4 →+* P 4 := (rename (merge e)).toRingHom

theorem restrict_twice (e : Fin 6) (x : P 4) :
    restrictLine e (restrictLine e x) = restrictLine e x := by
  change rename (merge e) (rename (merge e) x) = rename (merge e) x
  rw [rename_rename,show merge e ∘ merge e = merge e by
    funext i; simp [merge,collapse,Function.comp_apply]; split_ifs <;> simp_all]

theorem restrict_ker (e : Fin 6) (x : P 4) : restrictLine e x = 0 ↔ line e ∣ x := by
  refine ⟨JainA02Eq14Factors.collapse_zero_dvd _ _ (distinct e) _,?_⟩
  rintro ⟨g,rfl⟩
  rw [map_mul,show restrictLine e (line e) = 0 from collapse_difference _ _,zero_mul]

theorem restrict_eval (e a : Fin 6) :
    restrictLine e (line a) = difference (merge e (ends a).1) (merge e (ends a).2) := by
  change rename (merge e) (line a) = _
  simp [line,difference]

theorem merge_ne : ∀ e a, e ≠ a → merge e (ends a).1 ≠ merge e (ends a).2 := by decide

theorem restrict_prime {e a : Fin 6} (h : e ≠ a) : Prime (restrictLine e (line a)) := by
  rw [restrict_eval]
  exact difference_prime _ _ (merge_ne _ _ h)

/-- Along an internal edge the cut survives contraction. Two edges
on opposite sides of the internal/external test cannot become associates. -/
theorem transverse {e i j : Fin 6} {t : Fin 7} (he : Inside t e)
    (hi : Inside t i) (hj : ¬Inside t j) (hei : e ≠ i) (hej : e ≠ j) :
    ¬restrictLine e (line i) ∣ restrictLine e (line j) := by
  have hs (k) : side t (merge e k) = side t k := by
    unfold merge collapse
    split_ifs with h
    · rw [h]; exact he
    · rfl
  have h : side t (merge e (ends i).1) = side t (merge e (ends i).2) := by
    rw [hs,hs]; exact hi
  rw [restrict_eval,restrict_eval]
  apply distinct_difference_not_dvd _ _ _ _ (merge_ne _ _ hei) (merge_ne _ _ hej)
  · rintro ⟨a,b⟩; rw [a,b,hs,hs] at h; exact hj h
  · rintro ⟨a,b⟩; rw [a,b,hs,hs] at h; exact hj h.symm

end
end FQHEResearch.StaticD05.Four
