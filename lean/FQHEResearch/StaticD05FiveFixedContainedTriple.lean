import FQHEResearch.StaticD05FiveLocalInputSplit
import FQHEResearch.StaticD05FiveFixedMissingTriple
import FQHEResearch.StaticD05ActualContactGram

/-! Fixed local lift for the full-triple branch of a four-particle
subset: approximate the actual trimer infimum and leave the dimer
in its normalized lowest layer. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

def actualNorthEnergy (p : ℕ) : ℝ :=
  trimer p (3*(p-1)) (normalizedTriple (p-1))

theorem actual_north_approx (p : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ F∈Lifts (3*(p-1)) (normalizedTriple (p-1)),
      (∑ k,tripleEdge p k F) ≤ actualNorthEnergy p+ε := by
  by_contra! h
  have hn : (Lifts (3*(p-1)) (normalizedTriple (p-1))).Nonempty :=
    ⟨_,lowest_mem (normalized_triple_relative (p-1))⟩
  have hle := StaticD03.le_minimum
    (q:=fun F => ∑ k,tripleEdge p k F) hn (fun F hF => (h F hF).le)
  change actualNorthEnergy p+ε ≤ actualNorthEnergy p at hle
  linarith

private theorem contained_dimer_not_both {A I : Labels 5} (hA : A.card=3)
    (hI : I.card=4) (hAI : A⊆I) :
    ¬ (fiveDimerEmb A hA 0∈I ∧ fiveDimerEmb A hA 1∈I) := by
  intro h
  have hB : Aᶜ ⊆ I := by
    intro x hx
    have hr : x∈Set.range (fiveDimerEmb A hA) := by
      rw [fiveDimerEmb,Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨k,rfl⟩ := hr
    fin_cases k
    · exact h.1
    · exact h.2
  have he : I = Finset.univ := by
    ext x
    constructor
    · intro _; exact Finset.mem_univ _
    · intro _
      by_cases hx : x∈A
      · exact hAI hx
      · exact hB (Finset.mem_compl.mpr hx)
  rw [he] at hI
  norm_num at hI

theorem contained_internal_edge_set {A I : Labels 5} (hA : A.card=3)
    (hI : I.card=4) (hAI : A⊆I) :
    (I ×ˢ I).filter (fun e => e.1<e.2 ∧ (e.1∈A ↔ e.2∈A)) =
      Finset.univ.image (tripleEdgeImage A hA) := by
  ext e
  constructor
  · intro he
    have he' := Finset.mem_filter.mp he
    have hm := Finset.mem_product.mp he'.1
    have hInt : e∈fiveInternal A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'.2⟩
    rw [five_internal_edge_split A hA,Finset.mem_union] at hInt
    rcases hInt with h|h
    · exact h
    · have heq := Finset.mem_singleton.mp h
      subst e
      exact False.elim (contained_dimer_not_both hA hI hAI hm)
  · intro he
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    have hInt := Finset.mem_filter.mp (triple_edge_image_mem A hA k)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hAI (five_triple_mem hA (edge k).1),hAI (five_triple_mem hA (edge k).2)⟩,hInt.2⟩

theorem five_contained_triple_fixed_lift {p : ℕ} (hp : p=1 ∨ p=2)
    {A I : Labels 5} (hA : A.card=3) (hI : I.card=4) (hAI : A⊆I)
    {ε : ℝ} (hε : 0<ε) :
    ∃ G∈Lifts (4*(p-1)) (fiveLocalInput A (p-1)),
      (∀ b, lower (fiveAxis A) (G b)=0) ∧
      fiveRestrictedInternal p A I G ≤ actualNorthEnergy p+ε := by
  let l := p-1
  let r := fivePartitionEquiv A hA
  obtain ⟨F,hF,hE⟩ := actual_north_approx p hε
  let c : ℂ := fiveShuffle A^l
  let F' := c • F
  have hF' : F' ∈ Lifts (3*l) (C c*normalizedTriple l) := by
    have h : F' = factorWave (C c) F := by funext b; simp [F',factorWave,C_mul']
    rw [h]
    exact scalar_lifts c hF
  let G := clusterTensorLift r F' (lowest (normalizedDimer l))
  have hD := lowest_mem (normalized_dimer_relative l)
  have hL : G∈Lifts (4*l) (fiveLocalInput A l) := by
    rw [five_local_input_split A hA,show 4*l=3*l+l by omega]
    exact cluster_tensor_lift_mem r hF' hD
  refine ⟨G,hL,?_,?_⟩
  · exact cluster_tensor_lift_vacuum r hF' hD (fiveAxis A)
      (five_partition_axis_left A hA) (five_partition_axis_right A hA)
  have hcn : ‖c‖=1 := by simp [c,norm_pow,five_shuffle_norm]
  have hcost : fiveRestrictedInternal p A I G = ∑ k,tripleEdge p k F := by
    unfold fiveRestrictedInternal
    have hprod : (∑ e ∈ I ×ˢ I,
        if e.1<e.2 ∧ (e.1∈A ↔ e.2∈A) then contact e.1 e.2 p G else 0) =
        ∑ i ∈ I,∑ j ∈ I,if i<j ∧ (i∈A ↔ j∈A) then contact i j p G else 0 := by
      rw [Finset.sum_product]
    rw [← hprod,← Finset.sum_filter,contained_internal_edge_set hA hI hAI,
      Finset.sum_image (triple_edge_image_inj A hA).injOn]
    refine Finset.sum_congr rfl fun k _ => ?_
    change contact (clusterLeft r (edge k).1) (clusterLeft r (edge k).2) p G = tripleEdge p k F
    rw [show G = clusterTensorLift r F' (lowest (normalizedDimer l)) from rfl,
      cluster_left_contact_lowest r _ _ p F' (normalized_dimer_norm l)]
    change contact (edge k).1 (edge k).2 p (c • F) = _
    rw [actual_contact_smul hp (edge_ne k),hcn,one_pow,one_mul]
    rfl
  exact hcost.le.trans hE

end
end FQHEResearch.StaticD05.Sector
