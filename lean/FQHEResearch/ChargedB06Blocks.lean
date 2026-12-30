import FQHEResearch.ChargedB06Saturated

/-! The surviving Vandermonde permutations form a product of two
binary switches and an arbitrary spectator permutation. -/

open Equiv
namespace FQHEResearch.ChargedB06

variable {n : ℕ}

def switches (x y : Bool) : Perm (Fin 6) :=
  (if x then swap 2 3 else 1) * (if y then swap 4 5 else 1)

theorem switches_injective :
    Function.Injective (fun z : Bool × Bool => switches z.1 z.2) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have ha := DFunLike.congr_fun h 2
  have hb := DFunLike.congr_fun h 4
  cases x <;> cases y <;> cases u <;> cases v <;>
    first | rfl | exfalso; revert ha hb; decide

def assemble (t : Perm (Fin n) × Bool × Bool) : Perm (Fin (n+6)) :=
  (splitSix n).symm.permCongr (Perm.sumCongr (switches t.2.1 t.2.2) t.1)

@[simp] theorem assemble_in (t : Perm (Fin n) × Bool × Bool) (i : Fin 6) :
    assemble t (inside n i) = inside n (switches t.2.1 t.2.2 i) := by
  simp [assemble, inside]

@[simp] theorem assemble_out (t : Perm (Fin n) × Bool × Bool) (i : Fin n) :
    assemble t (outside n i) = outside n (t.1 i) := by
  simp [assemble, outside]

theorem assemble_injective : Function.Injective (@assemble n) := by
  intro t u h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have he := DFunLike.congr_fun h (outside n i)
    rw [assemble_out,assemble_out] at he
    exact (outside n).injective he
  · apply switches_injective
    apply Equiv.ext
    intro i
    have he := DFunLike.congr_fun h (inside n i)
    rw [assemble_in,assemble_in] at he
    exact (inside n).injective he

theorem switches_of_blocks (σ : Perm (Fin (n+6))) (h : blocks σ) :
    ∃ x y : Bool, ∀ i, σ (inside n i) = inside n (switches x y i) := by
  unfold blocks at h
  dsimp only at h
  rcases h with ⟨h₀,h₁,⟨h₂,h₃⟩|⟨h₂,h₃⟩,⟨h₄,h₅⟩|⟨h₄,h₅⟩⟩
  · exact ⟨false,false,fun i => by apply Fin.ext; fin_cases i <;> assumption⟩
  · exact ⟨false,true,fun i => by apply Fin.ext; fin_cases i <;> assumption⟩
  · exact ⟨true,false,fun i => by apply Fin.ext; fin_cases i <;> assumption⟩
  · exact ⟨true,true,fun i => by apply Fin.ext; fin_cases i <;> assumption⟩

theorem assemble_range (σ : Perm (Fin (n+6))) (h : blocks σ) : σ ∈ Set.range assemble := by
  obtain ⟨x,y,hi⟩ := switches_of_blocks σ h
  have ho (j : Fin n) : ∃ k, σ (outside n j) = outside n k := by
    rcases cases_six (σ (outside n j)) with ⟨i,he⟩ | he
    · obtain ⟨i,rfl⟩ := (switches x y).surjective i
      rw [← hi] at he
      have hz := congrArg Fin.val (σ.injective he)
      rw [inside_val,outside_val] at hz
      omega
    · exact he
  choose τ ht using ho
  have ht' : Function.Injective τ := by
    intro i j h
    apply (outside n).injective
    apply σ.injective
    rw [ht,ht,h]
  let e := Equiv.ofBijective τ ⟨ht', Finite.surjective_of_injective ht'⟩
  refine ⟨(e,x,y),?_⟩
  apply Equiv.ext
  intro i
  rcases cases_six i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [assemble_in]; exact (hi j).symm
  · rw [assemble_out]; exact (ht j).symm

noncomputable def parity (b : Bool) : ℂ := if b then -1 else 1

theorem sign_assemble (σ : Perm (Fin n)) (x y : Bool) :
    sgn (assemble (σ,x,y)) = sgn σ * (parity x * parity y) := by
  unfold sgn assemble
  rw [Perm.sign_permCongr,Perm.sign_sumCongr]
  cases x <;> cases y <;>
    simp [switches,parity,Perm.sign_swap (show (2:Fin 6) ≠ 3 by decide),
      Perm.sign_swap (show (4:Fin 6) ≠ 5 by decide)]

end FQHEResearch.ChargedB06
