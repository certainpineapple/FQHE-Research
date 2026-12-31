import FQHEResearch.ChargedB09ChoiceGrammar

namespace FQHEResearch.ChargedB09

/-- Exact chronological pairing of input electronic entries and their
labels. The original minor visits this list in reverse. -/
def LocalInOrder (k : ℕ) : List ℕ → List TripleLabel → Prop
  | [],[] => True
  | e::es,u::us => u ∈ labelledColumn k e (decide (10 ≤ u.row)) ∧ LocalInOrder k es us
  | _,_ => False

def highCount (l : List TripleLabel) : ℕ :=
  (l.filter (fun u => decide (10 ≤ u.row))).length

theorem localInOrder_choices (k : ℕ) (es : List ℕ) (l : List TripleLabel)
    (hl : LocalInOrder k es l) :
    LocalChoices k es (highCount l) l.reverse := by
  induction es generalizing l with
  | nil =>
    cases l with
    | nil => exact LocalChoices.nil
    | cons u us => exact False.elim hl
  | cons e es ih =>
    cases l with
    | nil => exact False.elim hl
    | cons u us =>
      obtain ⟨hu,ht⟩ := hl
      have prev := ih us ht
      rw [List.reverse_cons]
      by_cases hh : 10 ≤ u.row
      · have hentry : u ∈ labelledColumn k e true := by simpa [hh] using hu
        have hcnt : highCount (u::us) = highCount us+1 := by
          simp [highCount,hh,Nat.add_comm]
        rw [hcnt]
        exact LocalChoices.high prev hentry
      · have hentry : u ∈ labelledColumn k e false := by simpa [hh] using hu
        have hcnt : highCount (u::us) = highCount us := by simp [highCount,hh]
        rw [hcnt]
        exact LocalChoices.low prev hentry

theorem localInOrder_retained (k : ℕ) (es : List ℕ) (l : List TripleLabel) (h : ℕ)
    (hl : LocalInOrder k es l) (hh : highCount l = h)
    (hc : Clean (l.reverse.map (fun u => u.encode.1))) :
    ∃ p ∈ labelledMinor k es h, p.labels = l.reverse := by
  exact localChoices_exists_path (hh ▸ localInOrder_choices k es l hl) hc

end FQHEResearch.ChargedB09
