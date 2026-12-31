import FQHEResearch.StaticD05Interpolation
import FQHEResearch.StaticD05Jets

/-! The trimer in (D.25). Work before the restriction to statistics.
No attainment or estimate for the size of a joint lift is needed. -/

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane
noncomputable section

variable {p M : ℕ} {x : P 3}

def tripleEdge (p : ℕ) (e : Fin 3) := contact (edge e).1 (edge e).2 p

def trimer (p M : ℕ) (x : P 3) :=
  minimum (fun F => ∑ e, tripleEdge p e F) (Lifts M x)

/-- The diagonal form of (D.14), with scalar and one-body terms zero. -/
def connectedThree (p M : ℕ) (x : P 3) :=
  trimer p M x - ∑ e : Fin 3, onePair (edge e).1 (edge e).2 p M x

theorem splice_three (hM : 3*p+8 ≤ M) (F : Fin 3 → Wave 3)
    (hF : ∀ e, F e ∈ Lifts M x) :
    ∃ G ∈ Lifts M x, ∀ e, tripleEdge p e (F e) = tripleEdge p e G := by
  have hs (s : Pattern 3) : ∃ g, Relative 3 (M + bars s) g ∧
      (s = (fun _ => false) → g = x) ∧ ∀ e, factor e ^ (p+3) ∣ F e s - g := by
    by_cases h : s = (fun _ => false)
    · subst s
      refine ⟨x, ?_, fun _ => rfl, fun e => by rw [(hF e).1,sub_self]; exact dvd_zero _⟩
      simpa only [(hF 0).1] using (hF 0).2 (fun _ => false)
    obtain ⟨g,hg,he⟩ := simultaneous (r := p+3) (d := M + bars s) (by omega)
      (fun e => F e s) (fun e => (hF e).2 s)
    exact ⟨g,hg,fun h' => (h h').elim,he⟩
  choose G hG hx he using hs
  exact ⟨G,⟨hx _ rfl,hG⟩,fun e => contact_congr (edge_ne e) (fun s => he s e)⟩

theorem trimer_le (hM : 3*p+8 ≤ M) (F : Fin 3 → Wave 3)
    (hF : ∀ e, F e ∈ Lifts M x) : trimer p M x ≤ ∑ e, tripleEdge p e (F e) := by
  obtain ⟨G,hG,he⟩ := splice_three hM F hF
  rw [Finset.sum_congr rfl (fun e _ => he e)]
  exact minimum_le (fun _ _ => Finset.sum_nonneg fun _ _ => contact_nonneg _ _ _) hG

theorem connected_three_zero (hM : 3*p+8 ≤ M) (hx : Relative 3 M x) :
    connectedThree p M x = 0 := by
  have hn : (Lifts M x).Nonempty := ⟨_,lowest_mem hx⟩
  unfold connectedThree
  apply sub_eq_zero.mpr
  apply le_antisymm
  · change trimer p M x ≤ ∑ e, minimum (tripleEdge p e) (Lifts M x)
    rw [Fin.sum_univ_three, ← sub_le_iff_le_add']
    apply le_minimum hn
    intro c hc
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← sub_le_iff_le_add']
    apply le_minimum hn
    intro b hb
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply le_minimum hn
    intro a ha
    have h : ∀ e : Fin 3, ![a,b,c] e ∈ Lifts M x := by
      intro e
      fin_cases e
      · exact ha
      · exact hb
      · exact hc
    have ht := trimer_le hM ![a,b,c] h
    rw [Fin.sum_univ_three] at ht
    change trimer p M x ≤ tripleEdge p 0 a + tripleEdge p 1 b + tripleEdge p 2 c at ht
    linarith only [ht]
  · apply le_minimum hn
    exact fun F hF => Finset.sum_le_sum fun e _ =>
      minimum_le (fun _ _ => contact_nonneg _ _ _) hF

end
end FQHEResearch.StaticD05
