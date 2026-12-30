import FQHEResearch.LaughlinE05Columns
import FQHEResearch.LaughlinE05Minimum

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04
open Finset
noncomputable section

variable {a b m r L M S : ℕ}

def Schmidt (a b m L M : ℕ) (x : State a L) : Prop :=
  ∀ S, amplitudes a L S (m*(a+b-1)) x ∈ orbitalSpan a b m L M S

theorem sector_bound (I : Occupation a L S) : S ≤ a*L := by
  rw [← I.property.2.2]
  simpa using sum_le_sum (s := univ) (fun i _ => I.property.2.1 i)

theorem below_span (hs : S < m*a.choose 2) : orbitalSpan a b m L M S = ⊥ := by
  rw [orbitalSpan,below_root hs]
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨J,rfl⟩
  exact Submodule.zero_mem _

theorem window_iff_schmidt (h : Polar a b m r L M) (ha : 0 < a) (x : State a L) :
    x ∈ windowSupport a m L h.odd ↔ Schmidt a b m L M x := by
  constructor
  · rintro ⟨q,rfl⟩
    exact wave_in_orbital h ha q
  intro hx
  choose q hq hq' using fun j => from_column h ha x j (hx _)
  let y := wave L h.odd (∑ j ∈ range (a*L+1), q j)
  have he : y = x := by
    apply sub_eq_zero.mp
    apply samples_zero (flux := m*(a+b-1)) (by have := h.flux; omega)
    intro S
    rw [map_sub,sub_eq_zero]
    unfold y
    rw [map_sum,map_sum]
    by_cases hs : S < m*a.choose 2
    · rw [sum_eq_zero (fun j _ => outside_degree h.odd (hq j) (by omega))]
      have hh := hx S
      rw [below_span hs,Submodule.mem_bot] at hh
      exact hh.symm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hs)
    by_cases hj : j ≤ a*L
    · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)),hq']
      intro i _ hi
      exact outside_degree h.odd (hq i) (by omega)
    · funext I
      have := sector_bound I
      omega
  exact ⟨_,he⟩

theorem vacuum_schmidt (h : Polar 0 b m r L M) (x : State 0 L) :
    Schmidt 0 b m L M x := by
  intro S
  by_cases hs : S = 0
  · subst S
    have hr := root_rank (a := 0) h.odd (L := L) (by simp) h.vacuum
      (flux := m*(0+b-1)) (by have := h.flux; omega) (by have := h.flux; omega)
    have he : orbitalSpan 0 b m L M 0 =
        Submodule.span ℝ (Set.range (spectral 0 b m L M 0 (m*(0+b-1))).col) := by
      simpa using orbitalSpan_eq_spectral 0 b m L M 0
    have ht : orbitalSpan 0 b m L M 0 = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [he,← Matrix.rank_eq_finrank_span_cols,hr,Module.finrank_pi]
      haveI : Unique (Occupation 0 L 0) :=
        ⟨⟨⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩⟩,
          fun e => Subtype.ext (by ext i;exact Fin.elim0 i)⟩
      exact (Fintype.card_unique).symm
    rw [ht]
    trivial
  have hz : amplitudes 0 L S (m*(0+b-1)) x = 0 := by
    funext I
    exact (hs (by have := sector_bound I; simp at this; omega)).elim
  rw [hz]
  exact Submodule.zero_mem _

end
end FQHEResearch.LaughlinE05
