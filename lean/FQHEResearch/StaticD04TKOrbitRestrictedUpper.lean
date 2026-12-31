import FQHEResearch.StaticD04TKRestrictedRows
import FQHEResearch.StaticD04TKFiveSharpGram
import FQHEResearch.StaticD04TKContainedTripleLift

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD03 StaticD04 StaticD07 StaticD01 MvPolynomial
open scoped StaticD04
noncomputable section

theorem tk_restricted_mass_orbit (I : Labels 5) (n : ℕ) (G : Labels 5→Wave 5) :
    restricted 2 I (fiveLiftOrbit 1 n G)=Four.mass
      (fun z=> (∑ A : TKPartition,tkInternalRows I n G A z)+
        (∑ A : TKPartition,tkCrossRows I n G A z)) := by
  rw [← show Four.mass (tkRestrictedRows I (fun _ _=>True) (fiveLiftOrbit 1 n G))=
    restricted 2 I (fiveLiftOrbit 1 n G) by
      rw [tk_restricted_rows_mass]
      simp [restricted]]
  congr 1
  funext z
  rcases z with ⟨i,j,u⟩
  unfold tkRestrictedRows tkInternalRows tkCrossRows
  by_cases h : i∈I ∧ j∈I ∧ i<j
  · rw [if_pos (by exact ⟨h.1,h.2.1,h.2.2,trivial⟩)]
    unfold fiveLiftOrbit
    rw [map_sum,← Finset.sum_add_distrib]
    change (∑ A∈fivePartitions,allWeightedRow 2 i j u
      (factorWave (normalizedAxisPower (fiveAxis A) n) (G A)))=_
    have hS : (∑ A∈fivePartitions,allWeightedRow 2 i j u
      (factorWave (normalizedAxisPower (fiveAxis A) n) (G A)))=
      ∑ A : TKPartition,allWeightedRow 2 i j u
        (factorWave (normalizedAxisPower (fiveAxis A.val) n) (G A.val)) :=
      Finset.sum_subtype fivePartitions (by simp) _
    rw [hS]
    refine Finset.sum_congr rfl fun A _=>?_
    by_cases hA : i∈A.val ↔ j∈A.val
    · simp [tkRestrictedRows,h.1,h.2.1,h.2.2,hA]
    · simp [tkRestrictedRows,h.1,h.2.1,h.2.2,hA]
  · have H (A : TKPartition) : tkRestrictedRows I (fun i j=>i∈A.val ↔ j∈A.val)
        (factorWave (normalizedAxisPower (fiveAxis A.val) n) (G A.val)) (i,j,u)=0 := by
      unfold tkRestrictedRows
      exact if_neg (fun hh=>h ⟨hh.1,hh.2.1,hh.2.2.1⟩)
    have J (A : TKPartition) : tkRestrictedRows I (fun i j=>¬(i∈A.val ↔ j∈A.val))
        (factorWave (normalizedAxisPower (fiveAxis A.val) n) (G A.val)) (i,j,u)=0 := by
      unfold tkRestrictedRows
      exact if_neg (fun hh=>h ⟨hh.1,hh.2.1,hh.2.2.1⟩)
    rw [if_neg (fun hh=>h ⟨hh.1,hh.2.1,hh.2.2.1⟩)]
    simp [H,J]

theorem tk_orbit_restricted_upper {I : Labels 5} (hI : I.card=4)
    {n : ℕ} (hn : 9≤n) (G : Labels 5→Wave 5)
    (hG : ∀ A∈fivePartitions,G A∈Lifts 4 (fiveLocalInput A 1))
    (hV : ∀ A∈fivePartitions,∀ b,lower (fiveAxis A) (G A b)=0)
    (hR : ∀ A∈fivePartitions,waveFischerMass (G A)≤4)
    (hE : ∀ A∈fivePartitions,fiveRestrictedInternal 2 A I (G A)≤
      if A⊆I then actualNorthEnergy 2 else 0) :
    restricted 2 I (fiveLiftOrbit 1 n G)≤
      10*(Real.sqrt ((1+a (2/3:ℝ) 9 10 n)*((2/5:ℝ)*actualNorthEnergy 2))+
        Real.sqrt (45*y (7/12:ℝ) 9 4 10 n)*2)^2 := by
  let A := a (2/3:ℝ) 9 10 n
  let Y := y (7/12:ℝ) 9 4 10 n
  let e := (2/5:ℝ)*actualNorthEnergy 2
  let U : TKRestrictedIndex→P 5 := fun z=>∑ B : TKPartition,tkInternalRows I n G B z
  let V : TKRestrictedIndex→P 5 := fun z=>∑ B : TKPartition,tkCrossRows I n G B z
  have hcard : Fintype.card TKPartition=10 := (Fintype.card_coe fivePartitions).trans five_partition_card
  have ha : 0≤A := a_nonneg (by norm_num)
  have hy : 0≤Y := y_nonneg (by norm_num)
  have he : 0≤e := by
    unfold e
    have H : 0≤actualNorthEnergy 2 := by
      unfold actualNorthEnergy trimer
      exact le_minimum ⟨_,lowest_mem (normalized_triple_relative 1)⟩
        (fun F _=>Finset.sum_nonneg fun k _=>contact_nonneg _ _ _)
    positivity
  have H := Four.row_family_gram_upper (eta (2/3:ℝ) 9 n) (eta_nonneg (by norm_num))
    (tkInternalRows I n G) (tk_internal_family_separated I hn G hG hV)
  rw [hcard] at H
  have hsum : (∑ B : TKPartition,Four.mass (tkInternalRows I n G B))≤10*e := by
    simp_rw [tk_internal_mass I n G hV]
    rw [← Finset.sum_subtype fivePartitions (by simp)
      (fun B=>fiveRestrictedInternal 2 B I (G B))]
    refine (Finset.sum_le_sum hE).trans_eq ?_
    rw [← Finset.sum_filter,Finset.sum_const,five_contained_triples_card hI,nsmul_eq_mul]
    unfold e
    push_cast
    ring
  have hU : Four.mass U≤10*((1+A)*e) := by
    change Four.mass U≤_ at H
    have hη := eta_nonneg (by norm_num : (0:ℝ)≤2/3) (D:=9) (n:=n)
    have H' := H.trans (mul_le_mul_of_nonneg_left hsum (by norm_num; linarith))
    unfold A a
    norm_num at H' ⊢
    nlinarith
  have J := Four.row_family_sum_upper (tkCrossRows I n G)
  rw [hcard] at J
  have hsumV : (∑ B : TKPartition,Four.mass (tkCrossRows I n G B))≤
      10*(45*tau (7/12:ℝ) 9 4 n*4) := by
    refine (Finset.sum_le_sum fun B _=>tk_cross_mass I hn G hG hV hR B).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul] <;> norm_num
  have hV' : Four.mass V≤10*(45*Y*4) := by
    change Four.mass V≤_ at J
    have HH:=J.trans (mul_le_mul_of_nonneg_left hsumV (by norm_num))
    unfold Y y
    norm_num at HH ⊢
    nlinarith
  rw [tk_restricted_mass_orbit I n G]
  change Four.mass (fun z=>U z+V z)≤_
  refine (Four.row_mass_triangle U V).trans ?_
  have hterm := add_le_add (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hV')
  refine (pow_le_pow_left₀ (by positivity) hterm 2).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤10),
    Real.sqrt_mul (by norm_num : (0:ℝ)≤10),
    show 45*Y*4=(45*Y)*4 by ring,
    Real.sqrt_mul (by positivity : 0≤45*Y),show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  rw [← mul_add,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤10)] <;> rfl

end
end FQHEResearch.StaticD05.Sector
