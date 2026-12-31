import FQHEResearch.StaticD04ChartSideGram

/-! Sum the orthogonal spectator LL pattern, proving exactly one
contributes for identical spectator orbits and zero otherwise. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD01
open StaticD03.Chart
noncomputable section
variable {s : ℕ}

def canonicalBackground (i j : Fin s) (w : Word s) : Pattern s :=
  fun r=>if r=i ∨ r=j then false else (w r).1

theorem background_unique {i j : Fin s} (w : Word s) (b : Pattern s) :
    b i=false ∧ b j=false ∧ outsidePattern i j w b ↔
      b=canonicalBackground i j w := by
  constructor
  · rintro ⟨hi,hj,hout⟩
    funext r
    by_cases hr : r=i ∨ r=j
    · rcases hr with rfl|rfl <;> simp [canonicalBackground,hi,hj]
    · have hn := not_or.mp hr
      exact (hout r (by simp [hn.1,hn.2])).trans (by simp [canonicalBackground,hr])
  · rintro rfl
    exact ⟨by simp [canonicalBackground],by simp [canonicalBackground],
      fun r hr=>by simp [canonicalBackground,(Finset.mem_erase.mp hr).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1]⟩

theorem background_agrees {i j : Fin s} (w v : Word s) :
    outsidePattern i j v (canonicalBackground i j w) ↔
      ∀ r∈(Finset.univ.erase i).erase j,(w r).1=(v r).1 := by
  unfold outsidePattern
  constructor <;> intro h r hr <;>
    simpa [canonicalBackground,(Finset.mem_erase.mp hr).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1] using h r hr

theorem spectator_product_eq (i j : Fin s) (w v : Word s)
    (e : StaticD01.Pair s) (hei : e.val.1=i) (hej : e.val.2=j) :
    (if (∀ r∈(Finset.univ.erase i).erase j,w r=v r)
      then StaticD04.mass (outsidePowers i j w) else 0) =
      ∏ r, spectator w v e r 0 := by
  classical
  by_cases hw : ∀ r∈(Finset.univ.erase i).erase j,w r=v r
  · rw [if_pos hw,outside_mass]
    refine Finset.prod_congr rfl fun r _=>?_
    simp only [spectator,hei,hej]
    split_ifs with he h
    · rfl
    · have hn := not_or.mp he
      rw [normSq_zero]
    · have hn := not_or.mp he
      exact (h (hw r (by simp [hn.1,hn.2]))).elim
  · rw [if_neg hw]
    push_neg at hw
    obtain ⟨r,hr,hr'⟩:=hw
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ r)
    simp [spectator,hei,hej,hr',(Finset.mem_erase.mp hr).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1]

theorem spectator_pattern_sum (i j : Fin s) (w v : Word s)
    (e : StaticD01.Pair s) (hei : e.val.1=i) (hej : e.val.2=j)
    (c : ℝ) :
    (∑ b : Pattern s, if b i=false ∧ b j=false ∧ outsidePattern i j w b ∧
      outsidePattern i j v b ∧ outsidePowers i j w=outsidePowers i j v then
      c*StaticD04.mass (outsidePowers i j w) else 0) =
      c*(∏ r,spectator w v e r 0) := by
  classical
  rw [Finset.sum_eq_single_of_mem (canonicalBackground i j w) (Finset.mem_univ _),
      ← spectator_product_eq i j w v e hei hej]
  · have hc := (background_unique w (canonicalBackground i j w)).2 rfl
    have he : (outsidePattern i j v (canonicalBackground i j w) ∧
        outsidePowers i j w=outsidePowers i j v) ↔
        ∀ r∈(Finset.univ.erase i).erase j,w r=v r := by
      rw [background_agrees,outside_match]
      constructor
      · rintro ⟨h1,h2⟩ r hr
        exact Prod.ext (h1 r hr) (h2 r hr)
      · intro h
        exact ⟨fun r hr=>congrArg Prod.fst (h r hr),
          fun r hr=>congrArg Prod.snd (h r hr)⟩
    simp only [hc.1,hc.2.1,hc.2.2,true_and,he]
    split_ifs <;> simp
  · intro b _ hb
    have hn : ¬(b i=false ∧ b j=false ∧ outsidePattern i j w b) :=
      fun h=>hb ((background_unique w b).mp h)
    split_ifs with h
    · exact (hn ⟨h.1,h.2.1,h.2.2.1⟩).elim
    · rfl

end
end FQHEResearch.StaticD05.ChartBinding
