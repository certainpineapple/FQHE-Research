import FQHEResearch.StaticD06ReadJets

/-! Five monomials survive in the sum over all jet indices. Reindex
each by the physical internal degree plus two. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

def shiftedTerm (p M : ℕ) (e : Edge) (c : Spin) (F : Wave 4) (b h q : ℕ) :=
  if 2 ≤ q+b+h then jetTerm p M e c F b h (q+b+h-2) else 0

variable (p M : ℕ) (e : Edge) (c : Spin) (F : Wave 4)

theorem term_shift (b h : ℕ) (hd : b+h ≤ 2) :
    (∑ a ∈ Finset.range p, jetTerm p M e c F b h a) =
    ∑ q ∈ Finset.range (p+2), shiftedTerm p M e c F b h q := by
  unfold shiftedTerm
  rw [← Finset.sum_filter]
  let S := (Finset.range (p+2)).filter fun q => 2 ≤ q+b+h
  have sub : S.filter (fun q => q+b+h-2 < p) ⊆ S := Finset.filter_subset _ _
  rw [← Finset.sum_subset sub (by
    intro q hq hn
    have ht : ¬ q+b+h-2 < p := fun ht => hn (Finset.mem_filter.mpr ⟨hq,ht⟩)
    rw [jetTerm,if_neg (by omega)])]
  refine Finset.sum_bij (fun a _ => a+2-(b+h)) ?_ ?_ ?_ ?_
  · simp only [S,Finset.mem_filter,Finset.mem_range]
    intros
    omega
  · simp only [Finset.mem_range]
    intros
    omega
  · intro q hq
    simp only [S,Finset.mem_filter,Finset.mem_range] at hq
    exact ⟨q+b+h-2,Finset.mem_range.mpr (by omega),by dsimp; omega⟩
  · intro a _
    dsimp
    congr 1
    omega

theorem sum_five (hp : 3 ≤ p) :
    (∑ b ∈ Finset.range p, ∑ h ∈ Finset.range 3, ∑ a ∈ Finset.range p,
      jetTerm p M e c F b h a) =
    ∑ q ∈ Finset.range (p+2),
      (shiftedTerm p M e c F 0 0 q + shiftedTerm p M e c F 1 0 q +
       (shiftedTerm p M e c F 0 2 q + shiftedTerm p M e c F 2 0 q) +
       shiftedTerm p M e c F 0 1 q) := by
  let Q := fun b h => ∑ a ∈ Finset.range p, jetTerm p M e c F b h a
  have hz (b h : ℕ) (hb : 2 < b ∨ 0 < b ∧ 0 < h) : Q b h = 0 :=
    Finset.sum_eq_zero fun a _ => term_zero e c F hb
  change (∑ b ∈ Finset.range p, ∑ h ∈ Finset.range 3, Q b h) = _
  rw [← Finset.sum_subset (Finset.range_mono hp) (by
    intro b _ h
    rw [Finset.mem_range] at h
    exact Finset.sum_eq_zero fun i _ => hz b i (by omega))]
  conv => lhs; simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add, hz 1 1 (by decide),hz 2 1 (by decide),hz 1 2 (by decide),hz 2 2 (by decide)]
  simp only [Finset.sum_add_distrib,← term_shift p M e c F 0 0 (by decide),
    ← term_shift p M e c F 1 0 (by decide),← term_shift p M e c F 0 2 (by decide),
    ← term_shift p M e c F 2 0 (by decide),← term_shift p M e c F 0 1 (by decide)]
  unfold Q
  ring

end
end FQHEResearch.StaticD06
