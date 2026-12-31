import FQHEResearch.StaticD05Local
import FQHEResearch.StaticD05Two

/-! Exact compatibility on the non-LLL patterns. Only the first
3r−1 internal orders of a cut are read. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane
noncomputable section

variable {p M r : ℕ} {x : P 4} {F : Fin 6 → Wave 4}

def TestCuts (r : ℕ) (F : Fin 6 → Wave 4) : Prop :=
  ∀ t s, s ≠ (fun _ => false) → LocalJets r (3*r-1) (fun e => F e s) t

theorem splice_iff (hF : ∀ e, F e ∈ Lifts M x) :
    (∃ G ∈ Lifts M x, ∀ e s, line e ^ r ∣ F e s - G s) ↔ TestCuts r F := by
  constructor
  · rintro ⟨G,_,hG⟩ t s _
    exact ⟨G s,fun e _ => ⟨0,.zero _,by rw [sub_zero]; exact hG e s⟩⟩
  intro h
  have hs (s : Pattern 4) : ∃ g, Relative 4 (M + bars s) g ∧
      (s = (fun _ => false) → g = x) ∧ ∀ e, line e ^ r ∣ F e s - g := by
    by_cases he : s = (fun _ => false)
    · subst s
      refine ⟨x, ?_, fun _ => rfl, fun e => by rw [(hF e).1,sub_self]; exact dvd_zero _⟩
      simpa only [(hF 0).1] using (hF 0).2 (fun _ => false)
    obtain ⟨g,hg,hg'⟩ := (glue_iff (f := fun e => F e s) (fun e => (hF e).2 s)).mpr
      (local_compatible (r := r) (d := 3*r-1) (by omega) (fun t => h t s he))
    exact ⟨g,hg,fun h' => (he h').elim,hg'⟩
  choose G hG hx he using hs
  exact ⟨G,⟨hx _ rfl,hG⟩,fun e s => he s e⟩

def pair (p : ℕ) (e : Fin 6) := contact (ends e).1 (ends e).2 p

theorem splice_contact (hF : ∀ e, F e ∈ Lifts M x) (h : TestCuts (p+3) F) :
    ∃ G ∈ Lifts M x, ∀ e, pair p e (F e) = pair p e G := by
  obtain ⟨G,hG,he⟩ := (splice_iff hF).mpr h
  exact ⟨G,hG,fun e => contact_congr (distinct e) (he e)⟩

/-- The exact static minimum over independent edge variables with the
finite order compatibility tests imposed. -/
def joined (p M : ℕ) (x : P 4) := StaticD03.minimum (fun G => ∑ e, pair p e G) (Lifts M x)

theorem joined_eq (hx : Relative 4 M x) :
    joined p M x = StaticD03.minimum (fun F => ∑ e, pair p e (F e))
      {F | (∀ e, F e ∈ Lifts M x) ∧ TestCuts (p+3) F} := by
  have h (G : Wave 4) (hG : G ∈ Lifts M x) : TestCuts (p+3) (fun _ => G) :=
    (splice_iff (F := fun _ => G) (fun _ => hG)).mp ⟨G,hG,fun _ _ => by simp⟩
  have hn (G : Wave 4) : 0 ≤ ∑ e, pair p e G :=
    Finset.sum_nonneg fun _ _ => contact_nonneg _ _ _
  apply le_antisymm
  · refine StaticD03.le_minimum ?_ ?_
    · exact ⟨fun _ => lowest x,fun _ => lowest_mem hx,h _ (lowest_mem hx)⟩
    intro F hF
    obtain ⟨G,hG,he⟩ := splice_contact hF.1 hF.2
    rw [Finset.sum_congr rfl (fun e _ => he e)]
    exact StaticD03.minimum_le (fun _ _ => hn _) hG
  · unfold joined
    refine StaticD03.le_minimum ?_ ?_
    · exact ⟨_,lowest_mem hx⟩
    intro G hG
    refine StaticD03.minimum_le (x := fun _ => G) ?_ ?_
    · exact fun _ _ => Finset.sum_nonneg fun _ _ => contact_nonneg _ _ _
    · exact ⟨fun _ => hG,h G hG⟩

end
end FQHEResearch.StaticD05.Four
