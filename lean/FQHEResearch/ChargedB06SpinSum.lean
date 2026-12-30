import FQHEResearch.ChargedB06Complement
import FQHEResearch.ChargedB03Complete

/-! Convert highest-weight counts into an orthogonal decomposition
by actual irreducible spherical multiplets. Spin labels here are l.
The B03 multiplet API uses the doubled spin 2l. -/

open Module
namespace FQHEResearch.ChargedB06
open JainA02PhysicalHilbert JainA02FluxEigen JainA09Invariant
open SingleHole (Peak branch Multiplet)

variable {n M b : ℕ} {U : Submodule ℂ (H n M)}

def SpinSum : List ℕ → Submodule ℂ (H n M) → Prop
  | [], V => V = ⊥
  | l :: ls, V => ∃ (x : H n M) (W : Submodule ℂ (H n M)),
      Multiplet (2*l) (2*l+1) x ∧ W ≤ (branch (2*l) x)ᗮ ∧ V = branch (2*l) x ⊔ W ∧
      SpinSum ls W

theorem of_peak {l : ℕ} {x : H n M} (he : (n+1)*M = 2*b) (hl : l ≤ b)
    (hx : x ∈ peaks U ((n+1)*M/2-l)) (hne : x ≠ 0) : Peak (2*l) x := by
  obtain ⟨hr,hz⟩ := (JainA01HighestProjection.peak_mem _ _ _).mp hx.2
  refine ⟨hne,hr,?_⟩
  have h : weightAt (N:=n) M Finset.univ ((n+1)*M/2-l) = ((2*l:ℕ):ℂ) := by
    rw [weightAt,Finset.card_univ,Fintype.card_fin,he,show 2*b/2 = b by omega]
    rw [Nat.cast_sub hl]
    push_cast
    ring
  rw [h] at hz
  exact hz

private theorem one_copy {l i : ℕ} {x : H n M} (he : (n+1)*M = 2*b)
    (hi : i ≤ b) (hx : Peak (2*l) x) :
    multiplicity (branch (2*l) x) i ≤ if l = i then 1 else 0 := by
  let W := peaks (branch (2*l) x) ((n+1)*M/2-i)
  have h : W ≤ Submodule.span ℂ {x} := by
    intro y hy
    have hr := ((JainA01HighestProjection.peak_mem _ _ _).mp hy.2).1
    exact Submodule.mem_span_singleton.mpr (by
      obtain ⟨a,ha⟩ := hx.highest_line hy.1 hr
      exact ⟨a,ha.symm⟩)
  change finrank ℂ W ≤ _
  split
  · exact (Submodule.finrank_mono h).trans_eq (finrank_span_singleton hx.ne)
  next hne =>
    suffices W = ⊥ by rw [this,finrank_bot]
    apply eq_bot_iff.mpr
    intro y hy
    rw [Submodule.mem_bot]
    by_contra hn
    have hY := of_peak he hi hy hn
    have hy' : y ∈ branch (2*i) y := SingleHole.level_mem y (Nat.zero_le _)
    have ho := hx.orth hY (by omega) hy'
    exact hn (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho _ hy.1))

theorem decompose_spins (he : (n+1)*M = 2*b) (ls : List ℕ)
    (hi : Invariant Finset.univ U) (hd : finrank ℂ U = (ls.map fun l => 2*l+1).sum)
    (hc : ∀ l ∈ ls, l ≤ b ∧ ls.count l ≤ multiplicity U l) :
    SpinSum ls U := by
  induction ls generalizing U with
  | nil => exact Submodule.finrank_eq_zero.mp hd
  | cons l ls ih =>
    obtain ⟨hl,hpos⟩ := hc l (by simp)
    have hne : peaks U ((n+1)*M/2-l) ≠ ⊥ := by
      intro hz
      rw [multiplicity,hz,finrank_bot] at hpos
      simp at hpos
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h := of_peak he hl hx hx'
    have hv : branch (2*l) x ≤ U := SingleHole.branch_le hi.lower hx.1
    refine ⟨x,_,h.multiplet rfl,inf_le_right,split_space hv,
      ih (hi.inf h.invariant.orth) ?_ ?_⟩
    · rw [split_dimension hv,h.dimension,List.map_cons,List.sum_cons] at hd
      exact Nat.add_left_cancel hd
    · intro i hmem
      obtain ⟨hi',hnum⟩ := hc i (List.mem_cons_of_mem _ hmem)
      refine ⟨hi',?_⟩
      have h1 := one_copy he hi' h
      rw [split_spins hv h.invariant,List.count_cons] at hnum
      by_cases heq : l = i
      · subst i
        simp at h1 hnum
        omega
      · simp [beq_iff_eq,heq,Ne.symm heq] at h1 hnum
        omega

end FQHEResearch.ChargedB06
