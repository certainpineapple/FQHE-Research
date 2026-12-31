import FQHEResearch.JainJK02Original
import FQHEResearch.JainA02RelativeOrderExact
import FQHEResearch.JainJK02AngularChannels

open scoped BigOperators
namespace FQHEResearch.JainJK01PairWeight
open MvPolynomial JainA02RelativeIdeal JainA02RelativeOrderExact JainA02HighestWeightDegree
open JainJK02Original JainJK02Curve JainA02OriginalEq13 JainA02ActualCurve
open JainA01CommonZeroLine JainActualPartial JainOrderedParticle JainA01OriginalLocalBinding
open JainAnyTargetActual JainElectronicRequestedWord JainTargetTransportActual JainProjectedCoefficient
open JainA02PhysicalH0 JainJK02AngularChannels JainA02PhysicalHilbert JainA02FluxBasis
open JainJK02WeightedLower

/-- The uncentered total degree in the actual cluster is at least
its coincidence order: each generator contains only linear
differences of two variables from this same cluster. -/
theorem relativeIdeal_raw_order {N c : ℕ} (S : Finset (Fin (N+1)))
    (o : Fin (N+1)) (ho : o∈S) (f : P N) (hf : f∈relativeIdeal o S c) :
    orderAtLeast S c f := by
  classical
  have hg (i : Fin (N+1)) (hi : i∈S) : orderAtLeast S 1 (diff o i) := by
    unfold diff
    have hneg : orderAtLeast S 1 (-(X o : P N)) := by
      intro d hd
      apply order_X S o ho d
      intro hz
      exact hd (by rw [coeff_neg,hz,neg_zero])
    rw [sub_eq_add_neg]
    exact order_add S 1 _ _ (order_X S i hi) hneg
  have hprod (m : ℕ) (w : Fin m→{i // i∈S}) :
      orderAtLeast S m (relativeGenerator o S w) := by
    induction m with
    | zero => simpa [relativeGenerator] using order_any S (1 : P N)
    | succ m ih =>
      unfold relativeGenerator
      rw [Fin.prod_univ_succ]
      simpa only [Nat.add_comm] using order_mul S 1 m _ _ (hg (w 0).val (w 0).prop)
        (ih (fun j=>w j.succ))
  unfold relativeIdeal at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w,rfl⟩ := hf
    exact hprod c w
  | zero => exact order_zero _ _
  | add f g hf hg hF hG => exact order_add _ _ _ _ hF hG
  | smul r f hf hF =>
    change orderAtLeast S c (r*f)
    simpa using order_mul S 0 c _ _ (order_any _ _) hF

def firstPair (k : ℕ) : Finset (Fin (N k+1)) :=
  {particleEquiv (k+3) (0,false),particleEquiv (k+3) (0,true)}

theorem first_pair_card (k : ℕ) : (firstPair k).card=2 := by
  have hn : particleEquiv (k+3) (0,false)≠particleEquiv (k+3) (0,true) :=
    fun h=>Bool.noConfusion (congrArg Prod.snd ((particleEquiv (k+3)).injective h))
  simp [firstPair,hn]

theorem root_read_first_pair_degree (k p : ℕ) (hp : 0<p)
    (s : Fin (k+3)→Bool) :
    subsetDegree (firstPair k)
      (Finsupp.mapDomain (particleEquiv (k+3)) (exponentVector (physicalExponentP p s)))=p-1 := by
  let e:=particleEquiv (k+3)
  have hn : e (0,false)≠e (0,true) :=
    fun h=>Bool.noConfusion (congrArg Prod.snd (e.injective h))
  unfold subsetDegree firstPair
  change (∑ i∈({e (0,false),e (0,true)} : Finset (Fin (N k+1))),
    Finsupp.mapDomain e (exponentVector (physicalExponentP p s)) i)=p-1
  have hmem : e (0,false)∉({e (0,true)} : Finset (Fin (N k+1))) :=
    fun h=>hn (Finset.mem_singleton.mp h)
  let f : Fin (N k+1) → ℕ := fun i =>
    Finsupp.mapDomain e (exponentVector (physicalExponentP p s)) i
  change (∑ i∈insert (e (0,false)) ({e (0,true)} : Finset (Fin (N k+1))), f i)=p-1
  calc
    _ = f (e (0,false)) + ∑ i∈({e (0,true)} : Finset (Fin (N k+1))), f i :=
      Finset.sum_insert hmem
    _ = p-1 := by
      rw [Finset.sum_singleton]
      dsimp [f]
      rw [Finsupp.mapDomain_apply e.injective,Finsupp.mapDomain_apply e.injective]
      simp only [exponentVector,Finsupp.equivFunOnFinite_symm_apply_toFun]
      change physicalExponentP p s (0,false)+physicalExponentP p s (0,true)=p-1
      simp [physicalExponentP,requestedExponent,physicalWord,active,hp]

theorem curve_not_raw_order_p (k p : ℕ) (hp : 0<p) {t : ℂ} (ht : t≠0) :
    ¬ orderAtLeast (firstPair k) p (physicalCurve k p hp t).val := by
  intro h
  have hz (s : Fin (k+3)→Bool) :
      MvPolynomial.coeff (exponentVector (physicalExponentP p s)) (curveState k p hp t).val=0 := by
    by_contra hn
    have hc := coeff_rename_exact (particleEquiv (k+3)) (curveState k p hp t).val
      (exponentVector (physicalExponentP p s))
    have he : (physicalCurve k p hp t).val=
        MvPolynomial.rename (particleEquiv (k+3)) (curveState k p hp t).val := rfl
    have hd : MvPolynomial.coeff
        (Finsupp.mapDomain (particleEquiv (k+3)) (exponentVector (physicalExponentP p s)))
        (physicalCurve k p hp t).val≠0 := by rwa [he,hc]
    have H:=h _ hd
    rw [root_read_first_pair_degree k p hp s] at H
    omega
  have H := curveState_root k p hp t
  have h0 : rootProbe k p (curveState k p hp t)=0 := by
    unfold rootProbe rdLinear
    simp only [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.coe_mk,AddHom.coe_mk,hz,mul_zero,Finset.sum_const_zero]
  rw [h0] at H
  exact pow_ne_zero 2 ht H.symm

/-- Every nonzero-t curve point, in particular HC t=4, has nonzero
weight in the actual physical pair channel p−1. No approximation
or assertion about just an algebraic proxy for the projector. -/
theorem curve_pair_channel_nonzero (k p : ℕ) (hp : 0<p) {t : ℂ} (ht : t≠0) :
    angularChannelProj (firstPair k) (p-1) (physicalEquiv _ _ (physicalCurve k p hp t))≠0 := by
  let S:=firstPair k
  let f:=physicalCurve k p hp t
  let o:=particleEquiv (k+3) (0,false)
  have ho : o∈S:=by simp [S,firstPair,o]
  have hmem : f∈lowerKernel k p := by
    unfold f physicalCurve lowerKernel
    exact LinearMap.mem_range.mpr ⟨_,rfl⟩
  have hv : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<(fun _ _ : ℕ=> (1:ℝ)) j a := by intros; norm_num
  have h0 := (weightedLower_zero_iff p _ hv _).mp ((lowerKernel_iff k p _ hv f).mp hmem).2
  have hpos : ∀ j,2≤j→j≤5→0<(fun _ : ℕ=>(1:ℝ)) j := by intros; norm_num
  have hactive : S∈activeClusters (N k) := by simp [S,activeClusters,first_pair_card]
  have hlow := (H0_zero_iff p _ hpos _).mp h0 S hactive
  have hcut : cutoff p S.card=p-1 := by simp [S,first_pair_card,cutoff]
  rw [hcut] at hlow
  have hall := (lowProjector_channel_iff S (p-1) _).mp hlow
  intro hz
  have hpzero : lowProjector S p (physicalEquiv _ _ f)=0 := by
    apply (lowProjector_channel_iff S p _).mpr
    intro a ha
    by_cases h : a=p-1
    · simpa [h] using hz
    · exact hall a (by omega)
  have hideal := (lowProjector_zero_iff S o ho p f).mp hpzero
  exact curve_not_raw_order_p k p hp ht (relativeIdeal_raw_order S o ho f.val hideal)

end FQHEResearch.JainJK01PairWeight
