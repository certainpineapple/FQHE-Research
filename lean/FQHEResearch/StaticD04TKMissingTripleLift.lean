import FQHEResearch.StaticD04TKBoostMass
import FQHEResearch.StaticD05ActualJointFeasibleTensor
import FQHEResearch.StaticD05FiveFixedContainedTriple

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

private theorem triple_pair_dvd (i j : Fin 3) (hne : i≠j) (c : ℂ) :
    X j-X i ∣ C c*normalizedTriple 1 := by
  let u : P 3 := C c*C ((‖vandermonde‖⁻¹:ℝ):ℂ)
  have he : C c*normalizedTriple 1 =
      u*((X 1-X 0)*(X 2-X 0)*(X 2-X 1)) := by
    unfold normalizedTriple u
    simp only [pow_one]
    rw [show StaticD03.Plane.vandermonde = (X 1-X 0)*(X 2-X 0)*(X 2-X 1) by
      norm_num [StaticD03.Plane.vandermonde,Fin.prod_univ_three,factor,StaticD03.Plane.edge,JainDifferencePrime.difference]]
    ring
  rw [he]
  fin_cases i <;> fin_cases j <;> try contradiction
  · refine ⟨u*(X 2-X 0)*(X 2-X 1),?_⟩
    change _=(X (1:Fin 3)-X 0)*(u*(X 2-X 0)*(X 2-X 1))
    ring
  · refine ⟨u*(X 1-X 0)*(X 2-X 1),?_⟩
    change _=(X (2:Fin 3)-X 0)*(u*(X 1-X 0)*(X 2-X 1))
    ring
  · refine ⟨-(u*(X 2-X 0)*(X 2-X 1)),?_⟩
    change _=(X (0:Fin 3)-X 1)*(-(u*(X 2-X 0)*(X 2-X 1)))
    ring
  · refine ⟨u*(X 1-X 0)*(X 2-X 0),?_⟩
    change _=(X (2:Fin 3)-X 1)*(u*(X 1-X 0)*(X 2-X 0))
    ring
  · refine ⟨-(u*(X 1-X 0)*(X 2-X 1)),?_⟩
    change _=(X (0:Fin 3)-X 2)*(-(u*(X 1-X 0)*(X 2-X 1)))
    ring
  · refine ⟨-(u*(X 1-X 0)*(X 2-X 0)),?_⟩
    change _=(X (1:Fin 3)-X 2)*(-(u*(X 1-X 0)*(X 2-X 0)))
    ring

private theorem dimer_pair_dvd : (X (1:Fin 2)-X 0) ∣ normalizedDimer 1 := by
  unfold normalizedDimer delta
  simp only [pow_one,JainDifferencePrime.difference]
  exact dvd_mul_left _ _

private theorem tk_ordered_card_two (S : Labels 5) (hS : S.card=2) :
    ∃ i j, i<j ∧ S={i,j} := by
  obtain ⟨i,j,hne,h⟩ := Finset.card_eq_two.mp hS
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨i,j,hlt,h⟩
  · exact ⟨j,i,hlt,h.trans (by ext k; simp [or_comm])⟩

private theorem tk_unique_ordered_pair {a b i j : Fin 5} (hab : a<b) (hij : i<j)
    (ha : a∈({i,j}:Finset (Fin 5))) (hb : b∈({i,j}:Finset (Fin 5))) : a=i ∧ b=j := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | exact ⟨rfl,rfl⟩ | omega

theorem tk_missing_triple_fixed_lift {A I : Labels 5}
    (hA : A.card=3) (hI : I.card=4) (hmiss : ¬ A⊆I) :
    ∃ G∈Lifts 4 (fiveLocalInput A 1), (∀ b,lower (fiveAxis A) (G b)=0) ∧
      fiveRestrictedInternal 2 A I G=0 ∧ waveFischerMass G≤4 := by
  let r := fivePartitionEquiv A hA
  obtain ⟨hc,hBsub,hB⟩ := five_four_missing_cards hA hI hmiss
  obtain ⟨i,j,hij,heA⟩ := tk_ordered_card_two (A∩I) hc
  have hi : i∈A := (Finset.mem_inter.mp (heA.symm ▸ Finset.mem_insert_self _ _)).1
  have hj : j∈A := (Finset.mem_inter.mp (heA.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  have hpre (k : Fin 5) (hk : k∈A) : ∃ u : Fin 3, clusterLeft r u=k := by
    have hr : k∈Set.range (fiveTripleEmb A hA) := by
      rw [fiveTripleEmb,Finset.range_orderEmbOfFin]
      exact hk
    obtain ⟨u,hu⟩:=hr
    exact ⟨u,hu⟩
  obtain ⟨u,hu⟩:=hpre i hi
  obtain ⟨v,hv⟩:=hpre j hj
  have huv : u≠v := fun h=>hij.ne (hu.symm.trans ((congrArg (clusterLeft r) h).trans hv))
  let c := fiveShuffle A^1
  let x := C c*normalizedTriple 1
  let y := normalizedDimer 1
  let F := boost u v 1 (lowest x)
  let H := boost (0:Fin 2) 1 1 (lowest y)
  let G := clusterTensorLift r F H
  have hx : Relative 3 3 x := by exact (normalized_triple_relative 1).scale c
  have hy : Relative 2 1 y := normalized_dimer_relative 1
  have hF : F∈Lifts 3 x := boost_lifts huv 1 (lowest_mem hx)
  have hH : H∈Lifts 1 y := boost_lifts (by decide) 1 (lowest_mem hy)
  have hG : G∈Lifts 4 (fiveLocalInput A 1) := by
    rw [five_local_input_split A hA]
    exact cluster_tensor_lift_mem r hF hH
  have hzeroL : contact u v 2 F=0 :=
    boost_zero huv (lowest_dvd (by simpa [pow_one,x] using triple_pair_dvd u v huv c))
  have hzeroR : contact (0:Fin 2) 1 2 H=0 :=
    boost_zero (by decide) (lowest_dvd (by simpa [pow_one,y] using dimer_pair_dvd))
  have hleft : contact i j 2 G=0 := by
    rw [← hu,← hv,show G=clusterTensorLift r F H from rfl,cluster_left_contact,hzeroL,zero_mul]
  have hright : contact (clusterRight r 0) (clusterRight r 1) 2 G=0 := by
    rw [show G=clusterTensorLift r F H from rfl,← cluster_tensor_flip,
      ← flip_cluster_left,cluster_left_contact,hzeroR,zero_mul]
  have horder : clusterRight r 0<clusterRight r 1 := (fiveDimerEmb A hA).strictMono (by decide)
  have hcomp : Aᶜ={clusterRight r 0,clusterRight r 1} := by
    ext k
    constructor
    · intro hk
      have hr : k∈Set.range (fiveDimerEmb A hA) := by
        rw [fiveDimerEmb,Finset.range_orderEmbOfFin]
        exact hk
      obtain ⟨t,rfl⟩:=hr
      fin_cases t <;> simp [r,five_partition_right]
    · intro hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl <;> exact Finset.mem_compl.mpr (five_dimer_not_mem hA _)
  refine ⟨G,hG,cluster_tensor_lift_vacuum r hF hH _ (five_partition_axis_left A hA)
    (five_partition_axis_right A hA),?_,?_⟩
  · unfold fiveRestrictedInternal
    refine Finset.sum_eq_zero fun a haI=>Finset.sum_eq_zero fun b hbI=>?_
    split_ifs with h
    · by_cases haA : a∈A
      · have hbA := h.2.mp haA
        obtain ⟨rfl,rfl⟩ := tk_unique_ordered_pair h.1 hij
          (heA ▸ Finset.mem_inter.mpr ⟨haA,haI⟩) (heA ▸ Finset.mem_inter.mpr ⟨hbA,hbI⟩)
        exact hleft
      · have hbA : b∉A := fun hb=>haA (h.2.mpr hb)
        obtain ⟨rfl,rfl⟩ := tk_unique_ordered_pair h.1 horder
          (hcomp ▸ Finset.mem_compl.mpr haA) (hcomp ▸ Finset.mem_compl.mpr hbA)
        exact hright
    · rfl
  · have hxn : ‖x‖=1 := by
      rw [show x=C c*normalizedTriple 1 from rfl,C_mul',norm_smul,normalized_triple_norm,
        show ‖c‖=1 by simp [c,five_shuffle_norm],one_mul]
    have hFmass:=tk_boost_lowest_mass huv x hx.grade
    have hHmass:=tk_boost_lowest_mass (by decide : (0:Fin 2)≠1) y hy.grade
    rw [hxn,one_pow] at hFmass
    rw [show ‖y‖=1 from normalized_dimer_norm 1,one_pow] at hHmass
    change waveFischerMass (clusterTensorLift r F H)≤4
    rw [cluster_tensor_wave_mass]
    have hFn : 0≤waveFischerMass F := Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hHn : 0≤waveFischerMass H := Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hF' : waveFischerMass F≤2 := by norm_num at hFmass; exact hFmass
    have hH' : waveFischerMass H≤3/2 := by norm_num at hHmass; exact hHmass
    exact (mul_le_mul hF' hH' hHn (by norm_num)).trans (by norm_num)

end
end FQHEResearch.StaticD05.Sector
