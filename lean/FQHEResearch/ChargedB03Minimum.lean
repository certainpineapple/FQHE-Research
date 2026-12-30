import FQHEResearch.ChargedB03Tower
import FQHEResearch.ChargedB03SixRows

/-! The bosonic residual satisfies all five prefix inequalities,
including the six-particle one at arbitrary flux. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA02PhysicalRelative JainA02PhysicalH0 JainA02RelativeOrderExact
open JainA02HighestWeightDegree JainA01LocalRieszDirection JainA05LocalKernel
open JainA09Width JainA09SixLocal JainA09Internal JainA09Pole

variable {N p : ℕ} {F : P 5}

theorem residual_K {Q : P N} (h : Residual Q) : Q ∈ K N 1 := by
  refine ⟨fun σ => by simp [h.sym σ],?_⟩
  intro S hs o ho
  have hb : 2 ≤ S.card ∧ S.card ≤ 5 := (Finset.mem_filter.mp hs).2
  rcases (show S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 by omega) with e|e|e|e
  · rw [e]
    exact order_relativeIdeal _ _ _ (fun _ _ => Nat.zero_le _)
  · rw [e]; exact h.cluster3 S o e ho
  · rw [e]; exact h.cluster4 S o e ho
  · rw [e]; exact h.cluster5 S o e ho

theorem seed_of_K (hf : F ∈ K 5 1) : Seed F := by
  refine ⟨fun σ => by simpa using hf.1 σ,?_⟩
  let f : FluxSpace 5 F.totalDegree := ⟨F,degreeOf_le_totalDegree F⟩
  have hm := internal_high (by decide : 0 < 1) ((local_K f).mp hf)
  rw [← relative_equals_highest_sectors _ 0 (Finset.mem_univ _),relativeH_mem] at hm
  intro d hd
  have hb (S : Finset (Fin 6)) (hs : S ∈ activeClusters 5) (ho : 0 ∈ S) :
      cutoff 1 S.card ≤ subsetDegree S d :=
    (relative_band ho f (hf.2 S hs 0 ho) d hd).1
  have h3 := hb {0,1,2} (by decide) (by decide)
  have h4 := hb {0,1,2,3} (by decide) (by decide)
  have h5 := hb {0,1,2,3,4} (by decide) (by decide)
  have h6 := (relative_band (Finset.mem_univ 0) f hm d hd).1
  simp only [subsetDegree] at h3 h4 h5 h6
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,
    Finset.card_insert_of_not_mem,Finset.card_singleton] at h3 h4 h5
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at h6
  change 18 ≤ d 0 + (d 1 + (d 2 + (d 3 + (d 4 + d 5)))) at h6
  norm_num [cutoff] at h3 h4 h5
  unfold Bounds
  omega

theorem slice_mem {F : P 5} (hf : F ∈ K 5 p) (t : ℕ) :
    JainA09Slice.slice Finset.univ t F ∈ K 5 p := by
  let f : FluxSpace 5 F.totalDegree := ⟨F,degreeOf_le_totalDegree F⟩
  have hi := (exchange_invariant p F.totalDegree).inf (internal_invariant _ p)
  have h := stable_pole hi t _ ((local_K f).mp hf)
  rw [pole,transport_apply,← local_K] at h
  exact h

end FQHEResearch.SingleHole.Six
