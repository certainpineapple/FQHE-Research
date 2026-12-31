import FQHEResearch.StaticD05FivePacketPhaseTransport
import FQHEResearch.StaticD05AxisOccupiedContactMass

/-! Actual partition internal contact is exactly the north plus
south contact of the sorted local labels. Summing projective
contacts over all ten physical axes uses the proved Gram bound
on each internal edge, not orthogonality of distinct packets. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04
noncomputable section

def fivePairSet : Finset (Fin 5×Fin 5) := Finset.univ.filter fun e=>e.1<e.2

def fiveAxisSet (e : Fin 5×Fin 5) : Finset (Finset (Fin 5)) :=
  fivePartitions.filter fun A=>e∈fiveInternal A

theorem five_internal_contact_split (A : Finset (Fin 5)) (hA : A.card=3)
    (p : ℕ) (F : Wave 5) :
    (∑ e ∈ fiveInternal A,contact e.1 e.2 p F)=
      jointNorthEnergy p (fivePartitionEquiv A hA) F+
      jointSouthEnergy p (fivePartitionEquiv A hA) F := by
  have hd : Disjoint (Finset.univ.image (tripleEdgeImage A hA)) {dimerEdgeImage A hA} := by
    refine Finset.disjoint_left.mpr fun e he hd=>?_
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
    have h := congrArg Prod.fst (Finset.mem_singleton.mp hd)
    change fiveTripleEmb A hA (edge k).1=fiveDimerEmb A hA 0 at h
    exact five_dimer_not_mem hA 0 (h ▸ five_triple_mem hA (edge k).1)
  rw [five_internal_edge_split A hA,Finset.sum_union hd,
    Finset.sum_image (triple_edge_image_inj A hA).injOn,Finset.sum_singleton]
  simp only [tripleEdgeImage,dimerEdgeImage,jointNorthEnergy,jointSouthEnergy,
    five_partition_left,five_partition_right]

theorem five_pair_axis_mass {p M n : ℕ} (hp : p=1 ∨ p=2)
    (hn : M+5+2≤n) (e : Fin 5×Fin 5) (he : e∈fivePairSet)
    {x : P 5} {F : Wave 5} (hF : F∈Lifts (n+M) x) :
    (∑ A ∈ fiveAxisSet e,contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F)) ≤
      (1+10*eta (2/3:ℝ) (M+5+2) n)*contact e.1 e.2 p F := by
  classical
  let S := fiveAxisSet e
  have hlt : e.1<e.2 := (Finset.mem_filter.mp he).2
  have hA (A : S) : A.val.card=3 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp A.prop).1).2
  have hi (A : S) : fiveAxis A.val e.1=fiveAxis A.val e.2 := by
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp A.prop).2).2.2
    by_cases he₁ : e.1∈A.val
    · simp [fiveAxis,rawFiveAxis,he₁,h.mp he₁]
    · have he₂ : e.2∉A.val := fun hh=>he₁ (h.mpr hh)
      simp [fiveAxis,rawFiveAxis,he₁,he₂]
  have H := occupied_internal_contact_mass (I:=S) hp hlt.ne hn
    (fun A=>fiveAxis A.val) (fun A=>five_axis_unit (hA A)) hi
    (fun A B hab=>five_axis_overlap (hA A) (hA B) (fun he=>hab (Subtype.ext he))) hF
  have hcard : Fintype.card S≤10 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq five_partition_card
  have hc : (Fintype.card S:ℝ)≤10 := by exact_mod_cast hcard
  have hnneg : 0≤eta (2/3:ℝ) (M+5+2) n := eta_nonneg (by norm_num)
  have H' : (∑ A : S,contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A.val) n F)) ≤
      (1+(Fintype.card S:ℝ)*eta (2/3:ℝ) (M+5+2) n)*contact e.1 e.2 p F := by
    have heq (A : S) := normalized_occupied_wave_contact hp hlt.ne (five_axis_unit (hA A)) (hi A) n F
    simp_rw [← heq]
    exact H
  rw [← Finset.sum_attach]
  change (∑ A ∈ S.attach,contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A.val) n F))≤_
  exact H'.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right hc hnneg) 1) (contact_nonneg _ _ _))

end
end FQHEResearch.StaticD05
