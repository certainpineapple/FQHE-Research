import FQHEResearch.StaticD04D06PairJetEnergy

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04
noncomputable section

theorem d06_pair_contact_eq {p d : ℕ} (hp : d<p) (hpar : d%2=(p-1)%2)
    (z : StaticD06.C3) :
    contact 0 1 p (d06PairBasisWave d z) =
      (StaticD06.oscillatorWeight 1 d:ℝ)*StaticD06.jetComplex p d z := by
  have hpos : 1≤p := by omega
  let b : Pattern 2 := fun _=>false
  unfold contact
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  swap
  · intro v _ hv
    have he : ¬(v 0=false ∧ v 1=false) := by
      intro h
      apply hv
      funext k
      fin_cases k <;> simp [b,h.1,h.2]
    exact Finset.sum_eq_zero fun o _=>if_neg (fun h=>he ⟨h.1,h.2.1⟩)
  simp only [b,true_and,if_true]
  change (planeWeight p/2)*(∑ o : Order p,if (o.val.1.val+o.val.2.val+1)%2=p%2 then
    actualJetEnergy 0 1 (d06PairBasisWave d z) b o.val.1.val o.val.2.val else 0)=_
  simp_rw [d06_pair_jet_energy]
  let A : ℝ := (4:ℝ)^d*‖d06GroundCoeff d z‖^2
  let B : ℝ := (4:ℝ)^(d+1)*‖d06AntiCoeff d z‖^2
  let C : ℝ := (1/2:ℝ)*4^(d+2)*‖z 2‖^2
  let D : ℝ := (4:ℝ)^(d+2)*‖z 2‖^2
  have H : (∑ o : Order p,if (o.val.1.val+o.val.2.val+1)%2=p%2 then
      (if o.val.1.val=d ∧ o.val.2.val=0 then A else 0)+
      (if o.val.1.val=d+1 ∧ o.val.2.val=1 then B else 0)+
      (if o.val.1.val=d+2 ∧ o.val.2.val=0 then C else 0)+
      (if o.val.1.val=d+2 ∧ o.val.2.val=2 then D else 0) else 0) =
      A+(if d+2<p then B else 0)+(if d+2<p then C else 0)+(if d+4<p then D else 0) := by
    let he (o : Order p) (a c : ℕ) (v : ℝ) : ℝ :=
      if (o.val.1.val+o.val.2.val+1)%2=p%2 then
        (if o.val.1.val=a ∧ o.val.2.val=c then v else 0) else 0
    calc
      _ = ∑ o : Order p,(he o d 0 A+he o (d+1) 1 B+he o (d+2) 0 C+he o (d+2) 2 D) := by
        refine Finset.sum_congr rfl fun o _=>?_
        by_cases h : (o.val.1.val+o.val.2.val+1)%2=p%2 <;> simp [he,h]
      _ = _ := by
        simp only [Finset.sum_add_distrib,he,order_select_sum]
        have h0 : (d+0+1)%2=p%2 := by omega
        have h1 : (d+1+1+1)%2=p%2 := by omega
        have h2 : (d+2+0+1)%2=p%2 := by omega
        have h3 : (d+2+2+1)%2=p%2 := by omega
        simp [h0,h1,h2,h3,hp,show d+1+1=d+2 by omega,show d+2+2=d+4 by omega]
  change planeWeight p/2 * (∑ o : Order p,if (o.val.1.val+o.val.2.val+1)%2=p%2 then
      (if o.val.1.val=d ∧ o.val.2.val=0 then A else 0)+
      (if o.val.1.val=d+1 ∧ o.val.2.val=1 then B else 0)+
      (if o.val.1.val=d+2 ∧ o.val.2.val=0 then C else 0)+
      (if o.val.1.val=d+2 ∧ o.val.2.val=2 then D else 0) else 0)=_
  rw [H,StaticD06.jetComplex_formula hp]
  have hs : planeWeight p/2=StaticD06.scale p := by unfold planeWeight StaticD06.scale; ring
  rw [hs]
  unfold A B C D StaticD06.complexCost d06GroundCoeff d06AntiCoeff
  simp only [pow_succ]
  split_ifs <;> ring

end
end FQHEResearch.StaticD05.ChartBinding
