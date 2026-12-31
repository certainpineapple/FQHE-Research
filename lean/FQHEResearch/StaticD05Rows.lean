import FQHEResearch.StaticD05Readout

/-! D.2 in center cyclotron coordinates for p=1,2. Write D=∂ⱼ−∂ᵢ
and use ξ=(zⱼ−zᵢ)/2. The relative creation operator is
√2 ξ̄−D/√2. In the double excitation its square occurs with
coefficient −1/2. The remaining terms have center occupations one
and two, with amplitudes 1/√2 in the normalized center basis. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane
noncomputable section

variable (p : ℕ) (e : Fin 6) (s : Pattern 4)

def mix : Read := get e s false true - get e s true false

def ground : Read := get e s false false -
  (1/2 : ℂ) • (diff e ∘ₗ mix e s) -
  (1/4 : ℂ) • (diff e ∘ₗ diff e ∘ₗ get e s true true)

def hol (L : Read) : Read := if p = 1 then mid e ∘ₗ L else mid e ∘ₗ diff e ∘ₗ L

def row : Fin 4 → Read :=
  ![hol p e (ground e s),hol p e (get e s false true + get e s true false),
    hol p e (get e s true true),mid e ∘ₗ (mix e s + diff e ∘ₗ get e s true true)]

def shift (p : ℕ) := if p = 1 then 1 else 0

def index : Fin 4 → ℕ :=
  ![level e s + shift p,level e s + 1 + shift p,level e s + 2 + shift p,level e s + 2]

theorem grade_mix : Reads e (level e s + 2) (mix e s) :=
  (grade_get e s false true).sub (grade_get e s true false)

theorem grade_ground : Reads e (level e s + 1) (ground e s) :=
  ((grade_get e s false false).sub ((grade_mix e s).diff.scale _)).sub
    ((grade_get e s true true).diff.diff.scale _)

theorem grade_hol {j : ℕ} {L : Read} (h : Reads e (j+1) L) :
    Reads e (j + shift p) (hol p e L) := by
  unfold hol shift
  split_ifs
  · exact h.center
  · exact h.diff.center

theorem grade_row (i : Fin 4) : Reads e (index p e s i) (row p e s i) := by
  fin_cases i
  · exact grade_hol p e (grade_ground e s)
  · exact grade_hol p e ((grade_get e s false true).add (grade_get e s true false))
  · exact grade_hol p e (grade_get e s true true)
  · exact ((grade_mix e s).add (grade_get e s true true).diff).center

theorem level_le : level e s ≤ 2 := by
  let i := (ends e).1
  let j := (ends e).2
  have hn : i ≠ j := distinct e
  have hr : setPair i j (setPair i j s true true) false false = setPair i j s false false := by
    funext k; simp only [setPair,Function.update_apply]; split_ifs <;> rfl
  have hb := reset_bars hn (setPair i j s true true)
  rw [hr,show setPair i j s true true i = true by simp [setPair,hn],
    show setPair i j s true true j = true by simp [setPair]] at hb
  simp only [if_true] at hb
  have hu := bars_bound (setPair i j s true true)
  change bars (setPair i j s false false) ≤ 2
  omega

theorem index_le (i : Fin 4) : index p e s i ≤ 5 := by
  have hl := level_le e s
  have hs : shift p ≤ 1 := by unfold shift; split_ifs <;> omega
  fin_cases i <;> simp [index] <;> omega

end
end FQHEResearch.StaticD05.Four
