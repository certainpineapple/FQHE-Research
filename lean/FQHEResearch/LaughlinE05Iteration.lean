import FQHEResearch.LaughlinE05Positive

namespace FQHEResearch.LaughlinE05
open Finset
noncomputable section

variable {L a j p flux : ℕ} {h : ∀ n, Block n L}

theorem total_combine (flux p a : ℕ) (h : ∀ n, Block n L) :
    hamiltonian flux p h a =
      combine (range (p+1)) (fun j => liftTerm flux j h a) 1 := by
  funext y x
  simp [hamiltonian,combine]

theorem hamiltonian_positive (hh : ∀ j ≤ p, Penalty (h j)) (flux a : ℕ) :
    Positive (hamiltonian flux p h a) := by
  rw [total_combine]
  exact (combine_penalty zero_lt_one
    (fun j hj => lift_penalty (hh j (mem_range_succ_iff.mp hj)) _ _)).positive

theorem kernel_terms (hh : ∀ j ≤ p, Penalty (h j)) (x : Ket a L) :
    Kills (hamiltonian flux p h a) x ↔ ∀ j ≤ p, Kills (liftTerm flux j h a) x := by
  rw [total_combine,combine_kills zero_lt_one
    (fun j hj => lift_penalty (hh j (mem_range_succ_iff.mp hj)) _ _)]
  simp only [mem_range_succ_iff]

theorem kernel_vacuum (hh : ∀ j ≤ p, Penalty (h j)) (x : Ket 0 L) :
    Kills (hamiltonian flux p h 0) x ↔ Kills (h 0) x := by
  rw [kernel_terms hh]
  constructor
  · intro hz
    simpa only [lift_self] using hz 0 (Nat.zero_le _)
  · intro hz j _
    cases j with
    | zero => rwa [lift_self]
    | succ j => rw [lift_above h (Nat.zero_lt_succ j)]; exact fun _ => rfl

theorem lift_down (hh : Penalty (h j)) (hj : j < a+1) {x : Ket (a+1) L}
    (hz : Kills (liftTerm flux j h (a+1)) x) (i : Fin (L+1)) :
    Kills (liftTerm flux j h a) (remove flux i x) := by
  have hd := hz x
  rw [lift_combine hj] at hd
  have hc : 0 < ((a+1-j:ℕ):ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.sub_pos_of_lt hj)
  have hp := lift_penalty hh a flux
  have hu := combine_zero (s := univ)
    (F := fun k y z => liftTerm flux j h a (remove flux k y) (remove flux k z))
    hc (fun k _ => pull_penalty hp k) x (by rw [hd];rfl) i (mem_univ i) x
  exact (hp _).2.2 (congrArg Complex.re hu)

theorem kernel_step (hh : ∀ j ≤ p, Penalty (h j)) (x : Ket (a+1) L) :
    Kills (hamiltonian flux p h (a+1)) x ↔
      (a+1 ≤ p → Kills (h (a+1)) x) ∧
      ∀ i, Kills (hamiltonian flux p h a) (remove flux i x) := by
  rw [kernel_terms hh]
  constructor
  · intro hz
    refine ⟨fun ha => ?_,fun i => (kernel_terms hh _).mpr ?_⟩
    · simpa only [lift_self] using hz (a+1) ha
    intro j hj
    by_cases hja : j < a+1
    · exact lift_down (hh _ hj) hja (hz _ hj) i
    · rw [lift_above h (by omega : a < j)]; exact fun _ => rfl
  · rintro ⟨hz,hk⟩ j hj
    rcases lt_trichotomy j (a+1) with hl | he | hg
    · exact lift_kills x hl (fun i => (kernel_terms hh _).mp (hk i) j hj)
    · subst j; rw [lift_self]; exact hz hj
    · rw [lift_above h hg]; exact fun _ => rfl

end
end FQHEResearch.LaughlinE05
