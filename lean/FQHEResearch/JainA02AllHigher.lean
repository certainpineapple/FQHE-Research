import FQHEResearch.JainA02OriginalSixEmpty

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02AllHigher
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainActualPartial
open FQHEResearch.JainActualSubsetDegree
open FQHEResearch.JainRowSaturation
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainA02PhysicalDelta

theorem range_sum_choose (k : ℕ) : (∑ i∈Finset.range k,i)=k.choose 2 := by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ,Nat.choose_one_right]
    change k.choose 2+k=k+k.choose 2
    omega

theorem minimum_base (k : ℕ) (hk:2≤k) :
    k≤k.choose 2+∑ i∈Finset.range k,shiftedRow i := by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hk
  induction m with
  | zero=>norm_num [Finset.sum_range_succ,shiftedRow,Nat.choose]
  | succ m ih=>
    rw [show 2+(m+1)=2+m+1 by omega,Finset.sum_range_succ,Nat.choose_succ_succ,Nat.choose_one_right]
    change 2+m+1≤((2+m)+(2+m).choose 2)+((∑ i∈Finset.range (2+m),shiftedRow i)+shiftedRow (2+m))
    omega

theorem all_cut_remultiply (q p k : ℕ) (hq:0<q) (hp:0<p) (hk:2≤k) :
    (p-1)*k.choose 2+(subsetMinimum q k-k-(q-1)*k.choose 2)=subsetMinimum p k-k := by
  have hbase:=minimum_base k hk
  have heq : q*k.choose 2=(q-1)*k.choose 2+k.choose 2 := by
    calc
      q*k.choose 2=((q-1)+1)*k.choose 2:=congrArg (fun a : ℕ=>a*k.choose 2) (Nat.sub_add_cancel (by omega : 1≤q)).symm
      _=_:=by rw [Nat.add_mul,one_mul]
  have hep : p*k.choose 2=(p-1)*k.choose 2+k.choose 2 := by
    calc
      p*k.choose 2=((p-1)+1)*k.choose 2:=congrArg (fun a : ℕ=>a*k.choose 2) (Nat.sub_add_cancel (by omega : 1≤p)).symm
      _=_:=by rw [Nat.add_mul,one_mul]
  unfold subsetMinimum
  rw [range_sum_choose,heq,hep]
  omega

/-- Full arbitrary-size original Eq11 clustering bound after
actual target common-factor removal/remultiplication. -/
theorem actual_target_all_cluster (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (S : Finset (Fin (N k+1))) (o : Fin (N k+1))
    (ho : o∈S) (hk : 2≤S.card) :
    particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom
      ((orderedVandermonde (k+3))^(p-1)*nativeResidual k q))∈
        relativeIdeal o S (subsetMinimum p S.card-S.card) := by
  let F : P (N k):=particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom
      (unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)))
  let Q : P (N k):=particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k q))
  have hF : F=Delta (N k)^(q-1)*Q:=native_residual_transport k q
  have hO : F∈relativeIdeal o S (subsetMinimum q S.card-S.card):=
    actual_native_relative (physicalM (k+3) q) S o ho
  have hQ:=quotient_relative_order S o ho F Q hF hO
  have hD:=Delta_pow_relative_order S o ho (p-1)
  have h:=relative_mul S o _ _ _ _ hD hQ
  rw [all_cut_remultiply q p S.card hq hp hk] at h
  rw [map_mul,map_pow,map_mul,map_pow,actual_Delta_transport]
  exact h

theorem hatState_all_cluster (k p q : ℕ) (hp : 0<p)
    (S : Finset (Fin (N k+1))) (o : Fin (N k+1)) (ho:o∈S) (hk:2≤S.card) :
    particleComplexEquiv (k+2) (hatState k p q)∈relativeIdeal o S (subsetMinimum p S.card-S.card) := by
  unfold hatState
  rw [map_smul,Algebra.smul_def]
  change C _ * particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom
    ((orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)))∈relativeIdeal o S _
  exact Ideal.mul_mem_left _ _ (actual_target_all_cluster k p (q+1) hp (by omega) S o ho hk)

theorem W_all_relative (k p : ℕ) (hp:0<p) (F : JainActualPartial.CPoly (k+3)) (hF:F∈W k p)
    (S : Finset (Fin (N k+1))) (o : Fin (N k+1)) (ho:o∈S) (hk:2≤S.card) :
    particleComplexEquiv (k+2) F∈relativeIdeal o S (subsetMinimum p S.card-S.card) := by
  induction hF using Submodule.span_induction with
  | mem f hf=>
    obtain ⟨q,rfl⟩:=hf
    exact hatState_all_cluster k p q hp S o ho hk
  | zero=>rw [map_zero]; exact Ideal.zero_mem _
  | add f g hf hg hF hG=>rw [map_add]; exact Ideal.add_mem _ hF hG
  | smul r f hf hF=>
    rw [map_smul,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hF

/-- Every original H0 zero mode obeys all higher clustering lower
bounds, hence adding any of the corresponding positive low-channel
projectors cannot reduce the kernel. -/
theorem original_all_higher_channels_empty (k p : ℕ) (hp:0<p) (g:ℕ→ℝ)
    (hg:∀ j,2≤j→j≤5→0<g j) (f:FluxSpace (N k) (flux k p))
    (hpar:∀ σ:Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val)
    (hzero:H0 p g (physicalEquiv _ _ f)=0)
    (S:Finset (Fin (N k+1))) (hS:2≤S.card) :
    lowProjector S (subsetMinimum p S.card-S.card) (physicalEquiv _ _ f)=0 := by
  have hf:=((original_Eq13 k p hp g hg).2 f).mpr ⟨hpar,hzero⟩
  obtain ⟨o,ho⟩:=Finset.card_pos.mp (by omega : 0<S.card)
  have h:=W_all_relative k p hp ((particleComplexEquiv (k+2)).symm f.val) hf S o ho hS
  rw [AlgEquiv.apply_symm_apply] at h
  exact (lowProjector_zero_iff S o ho _ f).mpr h

end FQHEResearch.JainA02AllHigher
