import FQHEResearch.StaticD05FiveSortedPartition

/-! The actual internal four edges are exactly three sorted edges of
the triple and the one sorted dimer edge. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

def tripleEdgeImage (A : Finset (Fin 5)) (hA : A.card=3) (k : Fin 3) :
    Fin 5 × Fin 5 :=
  (fiveTripleEmb A hA (edge k).1,fiveTripleEmb A hA (edge k).2)

def dimerEdgeImage (A : Finset (Fin 5)) (hA : A.card=3) : Fin 5 × Fin 5 :=
  (fiveDimerEmb A hA 0,fiveDimerEmb A hA 1)

private theorem triple_edge_lt (k : Fin 3) : (edge k).1 < (edge k).2 := by
  fin_cases k <;> decide

private theorem triple_edge_inj : Function.Injective edge := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [edge]

theorem triple_edge_image_inj (A : Finset (Fin 5)) (hA : A.card=3) :
    Function.Injective (tripleEdgeImage A hA) := by
  intro k l h
  apply triple_edge_inj
  apply Prod.ext
  · exact (fiveTripleEmb A hA).injective (congrArg Prod.fst h)
  · exact (fiveTripleEmb A hA).injective (congrArg Prod.snd h)

theorem triple_edge_image_mem (A : Finset (Fin 5)) (hA : A.card=3) (k : Fin 3) :
    tripleEdgeImage A hA k ∈ fiveInternal A := by
  have hlt := (fiveTripleEmb A hA).strictMono (triple_edge_lt k)
  simp [fiveInternal,tripleEdgeImage,hlt,five_triple_mem hA]

private theorem dimer_edge_image_mem (A : Finset (Fin 5)) (hA : A.card=3) :
    dimerEdgeImage A hA ∈ fiveInternal A := by
  have hlt := (fiveDimerEmb A hA).strictMono (by decide : (0:Fin 2)<1)
  simp [fiveInternal,dimerEdgeImage,hlt,five_dimer_not_mem hA]

private theorem internal_edge_image_disjoint (A : Finset (Fin 5)) (hA : A.card=3) :
    Disjoint (Finset.univ.image (tripleEdgeImage A hA)) {dimerEdgeImage A hA} := by
  refine Finset.disjoint_left.mpr fun e he hd => ?_
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
  have h := congrArg Prod.fst (Finset.mem_singleton.mp hd)
  change fiveTripleEmb A hA (edge k).1 = fiveDimerEmb A hA 0 at h
  exact five_dimer_not_mem hA 0 (h ▸ five_triple_mem hA (edge k).1)

theorem five_internal_edge_split (A : Finset (Fin 5)) (hA : A.card=3) :
    fiveInternal A = Finset.univ.image (tripleEdgeImage A hA) ∪ {dimerEdgeImage A hA} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    rcases Finset.mem_union.mp he with he|he
    · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
      exact triple_edge_image_mem A hA k
    · obtain rfl := Finset.mem_singleton.mp he
      exact dimer_edge_image_mem A hA
  · rw [Finset.card_union_of_disjoint (internal_edge_image_disjoint A hA),
      Finset.card_image_of_injective _ (triple_edge_image_inj A hA),
      Finset.card_univ,Fintype.card_fin,Finset.card_singleton,five_internal_card A hA]

theorem five_packet_base_split (A : Finset (Fin 5)) (hA : A.card=3) (l : ℕ) :
    fivePacketBase A l =
      rename (clusterLeft (fivePartitionEquiv A hA)) (vandermonde^l) *
      rename (clusterRight (fivePartitionEquiv A hA)) (delta^l) := by
  rw [fivePacketBase,five_internal_edge_split A hA,
    Finset.prod_union (internal_edge_image_disjoint A hA),
    Finset.prod_image (triple_edge_image_inj A hA).injOn,Finset.prod_singleton]
  rw [five_partition_left,five_partition_right,vandermonde,delta,map_pow,map_pow,map_prod,
    ← Finset.prod_pow]
  simp only [tripleEdgeImage,dimerEdgeImage,factor,JainDifferencePrime.difference,
    map_pow,map_sub,rename_X]

end
end FQHEResearch.StaticD05
