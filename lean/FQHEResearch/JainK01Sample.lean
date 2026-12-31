import FQHEResearch.JainK01Skip

/-! Appendix C. The eight over-flux samples share the five smallest
exponents. Three five-body values suffice for all the samples. -/

namespace FQHEResearch.JainK01Sample
open FQHEResearch.JainK01Exact FQHEResearch.JainK01Numbers FQHEResearch.JainK01Skip

def base : Rest := fun R A B =>
  if R = [2,1,5,4,8] ∧ A = [0,1,2,3,4] ∧ B = [0,1,2,3,4] then 159552
  else if R = [2,1,5,0,8] ∧ A = [0,1,2,3,4] ∧ B = [0,1,2,3,4] then 176688
  else if R = [2,1,5,0,4] ∧ A = [0,1,2,3,4] ∧ B = [0,1,2,3,4] then 22392
  else contract ordinaryZ [8,5,2,1,0] R A B

set_option maxRecDepth 4096 in
theorem base_eq : base = contract ordinaryZ [8,5,2,1,0] := by
  funext R A B
  unfold base
  split_ifs with h h h
  all_goals first | rfl | (obtain ⟨rfl,rfl,rfl⟩ := h; decide +kernel)

def rows (j : ℕ) : List ℕ :=
  [2,1,5,0,4,8,if j/3 = 2 then 7 else 3,if j/3 = 0 then 7 else 11,6+4*(j%3)]

def a (i : ℕ) := if i < 3 then 18 else 17
def b (i : ℕ) := FQHEResearch.JainK01Exact.get [15,15,14,16,15,16,15,14] i
def c (i : ℕ) := FQHEResearch.JainK01Exact.get [13,12,13,13,14,12,13,13] i
def d (i : ℕ) := FQHEResearch.JainK01Exact.get [10,11,11,10,10,11,11,12] i

def outputs (i : ℕ) := [a i,b i,c i,d i,8,5,2,1,0]

def sample (i j : ℕ) : ℤ :=
  skip (a i) 9 (skip (b i) 8 (skip (c i) 7 (skip (d i) 6 base)))
    (rows j) (List.range 9) (List.range 9)

theorem skip_fun (x m : ℕ) (f : Rest) :
    skip x m f = fun R A B => minor ordinaryZ R A B x f m :=
  funext fun _ => funext fun _ => funext fun _ => skip_eq _ _ _ _ _ _

theorem sample_eq (i j : ℕ) :
    sample i j = contract ordinaryZ (outputs i) (rows j) (List.range 9) (List.range 9) := by
  simp only [sample,skip_fun,base_eq]
  rfl

end FQHEResearch.JainK01Sample
