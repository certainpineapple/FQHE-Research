import FQHEResearch.JainK01Numbers

/-! Paper II, Appendix A2. Split the nine-body computation at two
successive levels of minors. Each stored value is checked by the kernel
against the same signed recurrence; unknown minors use the recurrence. -/

namespace FQHEResearch.JainK01Nine
open FQHEResearch.JainK01Exact FQHEResearch.JainK01Numbers

def five (R A B : List ℕ) : ℤ :=
  if R = [3,4,6,7,8] ∧ A = [4,5,6,7,8] ∧ B = [4,5,6,7,8] then -1171979280
  else if R = [0,3,6,7,8] ∧ A = [4,5,6,7,8] ∧ B = [4,5,6,7,8] then 1455032160
  else if R = [0,3,4,6,7] ∧ A = [4,5,6,7,8] ∧ B = [4,5,6,7,8] then 137549664
  else contract (projectedZ 16) [8,11,14,15,16] R A B

set_option maxRecDepth 4096 in
theorem five_eq : five = contract (projectedZ 16) [8,11,14,15,16] := by
  funext R A B
  unfold five
  split_ifs with h h h
  all_goals first | rfl | (obtain ⟨rfl,rfl,rfl⟩ := h; decide +kernel)

def nextSix (R A B : List ℕ) := minor (projectedZ 16) R A B 5 five 6

def six (R A B : List ℕ) : ℤ :=
  if R = [3,4,5,6,7,8] ∧ A = [3,4,5,6,7,8] ∧ B = [3,4,5,6,7,8] then -49223129760
  else if R = [1,3,4,6,7,8] ∧ A = [3,4,5,6,7,8] ∧ B = [3,4,5,6,7,8] then -84382508160
  else if R = [0,3,5,6,7,8] ∧ A = [3,4,5,6,7,8] ∧ B = [3,4,5,6,7,8] then 61111350720
  else if R = [0,3,4,6,7,8] ∧ A = [2,4,5,6,7,8] ∧ B = [3,4,5,6,7,8] then -83843538048
  else if R = [0,3,4,5,6,7] ∧ A = [3,4,5,6,7,8] ∧ B = [3,4,5,6,7,8] then -5777085888
  else if R = [0,3,4,6,7,8] ∧ A = [3,4,5,6,7,8] ∧ B = [2,4,5,6,7,8] then -83843538048
  else if R = [0,1,3,6,7,8] ∧ A = [3,4,5,6,7,8] ∧ B = [3,4,5,6,7,8] then -104762315520
  else if R = [0,1,3,4,6,7] ∧ A = [3,4,5,6,7,8] ∧ B = [3,4,5,6,7,8] then -9903575808
  else nextSix R A B

set_option maxRecDepth 4096 in
theorem six_eq : six = contract (projectedZ 16) [5,8,11,14,15,16] := by
  have he : six = nextSix := by
    funext R A B
    unfold six
    split_ifs with h h h h h h h h
    all_goals first | rfl | (obtain ⟨rfl,rfl,rfl⟩ := h; decide +kernel)
  rw [he]
  funext R A B
  rw [nextSix,five_eq]
  rfl

def seven (R A B : List ℕ) := minor (projectedZ 16) R A B 2 six 7
def eight (R A B : List ℕ) := minor (projectedZ 16) R A B 1 seven 8
def full (R A B : List ℕ) := minor (projectedZ 16) R A B 0 eight 9

theorem full_eq : full = contract (projectedZ 16) nine := by
  unfold full eight seven
  rw [six_eq]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem nine_value :
    contract (projectedZ 16) nine (List.range 9) (List.range 9) (List.range 9) =
      -16723648428182784 := by
  rw [← full_eq]
  decide +kernel

end FQHEResearch.JainK01Nine
