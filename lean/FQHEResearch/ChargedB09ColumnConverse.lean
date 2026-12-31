import FQHEResearch.ChargedB09LabelledMinor

namespace FQHEResearch.ChargedB09

theorem labelledEntries_of_spec (k e : ℕ) (u : TripleLabel)
    (hx : u.x < 8) (hy : u.y < 8)
    (hg : u.x+u.y+orbit u.row = e+level k u.row)
    (hc : u.value = coeff (level k u.row) (orbit u.row) (u.x+u.y))
    (hn : u.value ≠ 0) : u ∈ labelledEntries k e u.row := by
  rcases u with ⟨x,y,r,c⟩
  change x < 8 at hx
  change y < 8 at hy
  change x+y+orbit r = e+level k r at hg
  change c = coeff (level k r) (orbit r) (x+y) at hc
  change c ≠ 0 at hn
  have ht : e+level k r-orbit r = x+y := by omega
  have hfirst : ¬ (e+level k r < orbit r || e+level k r-orbit r > 14) := by
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or]
    omega
  have hsecond : ¬ (coeff (level k r) (orbit r) (e+level k r-orbit r) == 0) := by
    rw [ht,← hc,beq_iff_eq]
    exact hn
  unfold labelledEntries
  dsimp only
  rw [if_neg hfirst,if_neg hsecond]
  apply List.mem_filterMap.mpr
  refine ⟨x,List.mem_range.mpr hx,?_⟩
  have hxy : (x ≤ e+level k r-orbit r && e+level k r-orbit r-x < 8) = true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  rw [if_pos hxy]
  change some (⟨x,e+level k r-orbit r-x,r,
    coeff (level k r) (orbit r) (e+level k r-orbit r)⟩ : TripleLabel) =
      some ⟨x,y,r,c⟩
  rw [ht,← hc,show x+y-x=y by omega]

theorem labelledColumn_of_spec (k e : ℕ) (high : Bool) (u : TripleLabel)
    (hr : if high then 10 ≤ u.row ∧ u.row < 14+2*k else u.row < 10)
    (hx : u.x < 8) (hy : u.y < 8)
    (hg : u.x+u.y+orbit u.row = e+level k u.row)
    (hc : u.value = coeff (level k u.row) (orbit u.row) (u.x+u.y))
    (hn : u.value ≠ 0) : u ∈ labelledColumn k e high := by
  apply List.mem_flatMap.mpr
  refine ⟨u.row,?_,labelledEntries_of_spec k e u hx hy hg hc hn⟩
  cases high
  · exact List.mem_range.mpr hr
  · change u.row ∈ List.range' 10 (4+2*k)
    rw [List.mem_range'_1]
    change 10 ≤ u.row ∧ u.row < 14+2*k at hr
    omega

theorem labelledColumn_spec_iff (k e : ℕ) (high : Bool) (u : TripleLabel) :
    u ∈ labelledColumn k e high ↔
      (if high then 10 ≤ u.row ∧ u.row < 14+2*k else u.row < 10) ∧
      u.x < 8 ∧ u.y < 8 ∧ u.x+u.y+orbit u.row = e+level k u.row ∧
      u.value = coeff (level k u.row) (orbit u.row) (u.x+u.y) ∧ u.value ≠ 0 := by
  constructor
  · exact labelledColumn_spec
  · rintro ⟨hr,hx,hy,hg,hc,hn⟩
    exact labelledColumn_of_spec k e high u hr hx hy hg hc hn

end FQHEResearch.ChargedB09
