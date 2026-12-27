import FQHEResearch.JainA08GraphRootMin

/-! For n = r + 3, identify the first two and the last two coordinates
and the r middle pairs at positions (4,5), (6,7), ... . Keep the other
two variables distinct. The groups are indexed in physical order. -/

namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA08Root

variable {r m : ℕ}

abbrev Site (r : ℕ) := Fin (r+4)
abbrev lo : Site r := 0
abbrev nearLo : Site r := 1
abbrev mid (j : Fin r) : Site r := ⟨2+j.val,by omega⟩
abbrev nearHi : Site r := ⟨r+2,by omega⟩
abbrev hi : Site r := ⟨r+3,by omega⟩

theorem cases_site (i : Site r) :
    i = lo ∨ i = nearLo ∨ (∃ j, i = mid j) ∨ i = nearHi ∨ i = hi := by
  by_cases h : 2 ≤ i.val ∧ i.val < r+2
  · exact .inr (.inr (.inl ⟨⟨i.val-2,by omega⟩, Fin.ext (by simp [mid]; omega)⟩))
  simp only [lo, nearLo, nearHi, hi, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  omega

def coreSite : Slot 1 r → Site r
  | .inl _ => lo
  | .inr (.inl _) => hi
  | .inr (.inr j) => mid j

def site : Vertex 1 r → Site r
  | .inl (.inl s) | .inr (.inl s) => coreSite s
  | .inl (.inr _) => nearHi
  | .inr (.inr _) => nearLo

def position (h : m = 2*(r+3)) : Vertex 1 r → Fin m
  | .inl (.inl (.inl _)) => ⟨0,by omega⟩
  | .inr (.inl (.inl _)) => ⟨1,by omega⟩
  | .inr (.inr _) => ⟨2,by omega⟩
  | .inl (.inl (.inr (.inr j))) => ⟨3+2*j.val,by omega⟩
  | .inr (.inl (.inr (.inr j))) => ⟨4+2*j.val,by omega⟩
  | .inl (.inr _) => ⟨2*r+3,by omega⟩
  | .inl (.inl (.inr (.inl _))) => ⟨2*r+4,by omega⟩
  | .inr (.inl (.inr (.inl _))) => ⟨2*r+5,by omega⟩

theorem position_inj (h : m = 2*(r+3)) : Function.Injective (position h) := by
  rintro (((u | i | j) | k) | ((u | i | j) | k)) (((v | l | a) | b) | ((v | l | a) | b))
  all_goals simp [position,Fin.ext_iff] <;> omega

noncomputable def seats (h : m = 2*(r+3)) : Vertex 1 r ≃ Fin m :=
  Equiv.ofBijective (position h) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨position_inj h,by rw [card_vertex,Fintype.card_fin]; omega⟩)

noncomputable def cluster (h : m = 2*(r+3)) (i : Fin m) := site ((seats h).symm i)

@[simp] theorem cluster_position (h : m = 2*(r+3)) (v : Vertex 1 r) :
    cluster h (position h v) = site v :=
  congrArg site ((seats h).symm_apply_apply v)

def occupation : Vertex 1 r → ℕ
  | .inl (.inl (.inl _)) | .inr (.inl (.inl _)) => 0
  | .inr (.inr _) => 2
  | .inl (.inl (.inr (.inr j))) => 4+3*j.val
  | .inr (.inl (.inr (.inr j))) => 5+3*j.val
  | .inl (.inr _) => 3*r+4
  | .inl (.inl (.inr (.inl _))) | .inr (.inl (.inr (.inl _))) => 3*r+6

theorem root_position (h : m = 2*(r+3)) (v : Vertex 1 r) :
    rootLabel h 1 (position h v) = occupation v := by
  change root (r+3) 1 (Fin.cast h (position h v)) = _
  rcases v with ((u | i | j) | k) | ((u | i | j) | k)
  all_goals simp only [root, correction, Fin.coe_cast, position, occupation]
  all_goals split_ifs <;> try omega
  all_goals simp_all

end FQHEResearch.JainA08Graph
