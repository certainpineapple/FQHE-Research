import FQHEResearch.JainJK04SignedInduction
import FQHEResearch.JainA06Necessity
import FQHEResearch.JainJK02Original

namespace FQHEResearch.JainJK04SignedWitness
open MvPolynomial
open JainA06 JainA08Occupation JainA02PhysicalHilbert JainA02FluxBasis
open JainA02PhysicalRelative JainA02PhysicalH0 JainA02RelativeIdeal
open JainA02PhysicalDelta JainA02GlobalRaise JainA02FluxEigen
open JainA01HighestProjection
open JainJK04SignedTotal JainJK04SignedInduction JainJK04Reduced
open JainJK02Original JainJK02LiteralHamiltonian JainJK02Curve JainJK02Distinct JainJK02WeightedLower
open JainA02OriginalEq13 JainActualPartial JainA01LocalRieszDirection

variable {M p : ℕ} {t : ℂ} {A : LocalFamily M}

private theorem before_of_weighted_one {n M p : ℕ} (f : FluxSpace n M)
    (hs : Statistics p f.val)
    (hz : weightedLower p (fun _ _=>1) (physicalEquiv n M f)=0) : Before p f.val := by
  have hn : ∀ j:ℕ,2≤j→j≤5→0<(fun _ : ℕ=>(1:ℝ)) j := by intros; exact one_pos
  have hV : ∀ j:ℕ,2≤j→j≤5→∀ a<cutoff p j,0<(fun (_ _ : ℕ)=>(1:ℝ)) j a := by
    intros; exact one_pos
  have h0 := (weightedLower_zero_iff p (fun _ _=>1) hV (physicalEquiv n M f)).mp hz
  have hpre := (levels_H0 p (fun _=>1) hn f).mp h0
  refine ⟨hs,?_⟩
  intro S hl hu h5 o ho
  have he : S.card=S.card-1+1:=by omega
  have hh:=hpre (S.card-1) (by omega) (by omega) (by omega) S he
  rw [high_relative_iff S _ f o ho,← he] at hh
  exact hh

private theorem targetAt_literal_one {n M p : ℕ} (x : ℂ) (f : FluxSpace n M) :
    TargetAt p x (physicalEquiv n M f) ↔ literalH p x (fun _ _=>1) 1 (physicalEquiv n M f)=0 := by
  have hV : ∀ j:ℕ,2≤j→j≤5→∀ a<cutoff p j,0<(fun (_ _ : ℕ)=>(1:ℝ)) j a := by
    intros; exact one_pos
  exact (literalAt_levels p x (fun _ _=>1) 1 hV one_pos f).symm

/-- An actually nonzero restriction of the net local map to a
highest-weight multiplicity block, not a claim about its sign. -/
def ActivePeak (p : ℕ) (A : LocalFamily M) (n d : ℕ) : Prop :=
  ∃ f : FluxSpace n M,Statistics p f.val ∧ physicalEquiv n M f∈peakSpace Finset.univ d ∧
    A n (physicalEquiv n M f)≠0

theorem net_peak_forced (h : SignedMatches p t A) {n d : ℕ} (hn : 1≤n) (hu : n≤4)
    {f : FluxSpace n M} (hb : Before p f.val) (hne : f.val≠0)
    (hr : globalRaise f.val=0) (hd : IsHomogeneous f.val d)
    (hc : d<cutoff p (n+1)) : ActivePeak p A n d := by
  have ht : ¬TargetAt p t (physicalEquiv n M f) := by
    intro ht
    exact peak_rejected hn hu hne hr hd hc
      ⟨ht.1,satisfies_absent _ _ (by omega)⟩
  refine ⟨f,hb.stats,?_,net_forced h hn (by omega) hb ht⟩
  rw [peak_flux_iff]
  exact ⟨Subtype.ext hr,(weight_grade f).mpr hd⟩

theorem signed_pair_forced (h : SignedMatches p t A) (hm : 5*p+1≤M) (i : PairIndex p) :
    ActivePeak p A 1 (pairDeficit p i) := by
  have hlt : pairDeficit p i<p-1 := pair_lt i
  let f : FluxSpace 1 M:=⟨Delta 1^pairDeficit p i,pair_flux (by omega)⟩
  have hb : Before p f.val := by
    refine ⟨Delta_stats ?_,?_⟩
    · unfold pairDeficit; omega
    · intro S hl hu; omega
  exact net_peak_forced h (by decide) (by decide) (f:=f) hb
    (pow_ne_zero _ (Delta_ne _)) (Delta_raising _ _) (pair_power_grade _) (pair_lt i)

theorem signed_column_forced (h : SignedMatches p t A) (hp : 1≤p) (hm : 5*p+1≤M)
    {n : ℕ} (hl : 2≤n) (hu : n≤4) : ActivePeak p A n (deficit p n) := by
  have hf : bottomFlux p n≤M:=by unfold bottomFlux; split_ifs <;> omega
  let f : FluxSpace n M:=⟨column p n,column_bound hp hl hu hf⟩
  obtain ⟨hn,hb,hr,hd,hc⟩:=column_spec hp hl hu
  exact net_peak_forced h (by omega) hu (f:=f) hb hn hr hd hc

/-- At the actual six-particle target flux, another parameter
in the physical interval is a rejected singlet with all proper
clusters allowed. Thus the M=15p+3 multiplicity block must
have positive rank in the signed net operator. -/
theorem signed_six_forced (hp : 0<p) (t : ℝ) (ht : 3≤t) (hu : t≤4)
    (A : LocalFamily (flux 0 p)) (h : SignedMatches p (t:ℂ) A) :
    ActivePeak p A 5 (sixCut p) := by
  change ActivePeak p A (N 0) (sixCut p)
  let u : ℝ:=if t=3 then 4 else 3
  have hu3 : 3≤u:=by dsimp [u]; split <;> norm_num
  have hu4 : u≤4:=by dsimp [u]; split <;> norm_num
  have hne : u≠t := by
    dsimp [u]
    split
    · rename_i he
      rw [he]
      norm_num
    · rename_i he
      exact Ne.symm he
  let f : FluxSpace (N 0) (flux 0 p):=physicalCurve 0 p hp (u:ℂ)
  have hm : f∈lowerKernel 0 p := by
    unfold f physicalCurve lowerKernel
    exact LinearMap.mem_range.mpr ⟨_,rfl⟩
  have hV : ∀ j:ℕ,2≤j→j≤5→∀ a<cutoff p j,0<(fun (_ _ : ℕ)=>(1:ℝ)) j a := by
    intros; norm_num
  obtain ⟨hpar,hzero⟩:=(lowerKernel_iff 0 p (fun _ _=>1) hV f).mp hm
  have hb:=before_of_weighted_one (n:=N 0) (M:=flux 0 p) (p:=p) f hpar hzero
  have hreject : ¬TargetAt p (t:ℂ) (physicalEquiv (N 0) (flux 0 p) f) := by
    intro htar
    have hL := (targetAt_literal_one (n:=N 0) (M:=flux 0 p) (p:=p) (t:ℂ) f).mp htar
    obtain ⟨c,hc⟩:=(literalH_curve_line 0 p hp t ht hu (fun _ _=>1) 1 hV (by norm_num) f hpar).mp hL
    change (physicalCurve 0 p hp (u:ℂ)).val=_ at hc
    rw [physicalCurve_val,← map_smul] at hc
    have he : curveState 0 p hp (u:ℂ)=c•curveState 0 p hp (t:ℂ) := by
      apply Subtype.ext
      exact (particleComplexEquiv 2).injective hc
    exact hne (curve_ray_injective 0 p hp u t hu3 ht c he)
  refine ⟨f,hpar,?_,net_forced h (by decide) (by decide) hb hreject⟩
  have hs:=lowerKernel_singlet 0 p hp (fun _ _=>1) hV f hm
  rw [peak_flux_iff]
  refine ⟨hs.1,?_⟩
  have hw : weightAt (N:=N 0) (flux 0 p) Finset.univ (sixCut p)=0 := by
    unfold weightAt flux sixCut N
    simp <;> push_cast <;> ring
  rw [hw,zero_smul]
  exact hs.2.1

end FQHEResearch.JainJK04SignedWitness
