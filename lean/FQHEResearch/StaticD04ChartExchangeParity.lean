import FQHEResearch.StaticD04ChartWordJetLiteral
import FQHEResearch.StaticD03Swap
import FQHEResearch.StaticD03Alternant

/-! The original chart sums all jet orders. On the signed occupation
sum, forbidden exchange parity jets vanish identically, so D05's
parity filter removes exactly zero and changes no energy. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart
noncomputable section
variable {s : ℕ}

theorem local_side_swap (u : StaticD03.Chart.Pair) (q : Side)
    (k h : ℕ) (z : ℂ) :
    localSideAmplitude u.swap q.swap k h z =
      (-1:ℂ)^(k+h)*localSideAmplitude u q k h z := by
  have hm : StaticD03.Chart.monomial u.swap q.swap =
      reverse (StaticD03.Chart.monomial u q) := rfl
  have hs : scale u.swap q.swap 0=scale u q 0 := mul_comm _ _
  simp only [localSideAmplitude,hm,hs,exponent_flip]
  have hp : planeJet (reverse (StaticD03.Chart.monomial u q)) k h =
      (-1:ℝ)^(k+h)*planeJet (StaticD03.Chart.monomial u q) k h := by
    unfold planeJet reverse
    rw [signs_flip (StaticD03.Chart.monomial u q).left.z
      (StaticD03.Chart.monomial u q).right.z k,
      signs_flip (StaticD03.Chart.monomial u q).left.bar
      (StaticD03.Chart.monomial u q).right.bar h,pow_add]
    ring
  rw [hp]
  push_cast
  ring

theorem spectator_swap (i j : Fin s) (w : Word s) (b : Pattern s)
    (z : Fin s → ℂ) :
    spectatorValue i j (w ∘ Equiv.swap i j) b z=spectatorValue i j w b z := by
  unfold spectatorValue
  refine Finset.prod_congr rfl fun r hr=>?_
  have h1 := (Finset.mem_erase.mp hr).1
  have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h2 h1]

theorem chart_word_jet_swap (i j : Fin s) (w : Word s) (b : Pattern s)
    (z : Fin s → ℂ) (k h : ℕ) :
    chartWordJet i j (w ∘ Equiv.swap i j) b z k h =
      (-1:ℂ)^(k+h)*chartWordJet i j w b z k h := by
  unfold chartWordJet
  rw [spectator_swap]
  simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [← mul_assoc,Finset.mul_sum]
  congr 1
  symm
  exact Fintype.sum_equiv (Equiv.prodComm Bool Bool) _ _ fun q=>by
    simpa using (local_side_swap (w i,w j) q k h (z i)).symm

variable {ι : Type} [Fintype ι]

def signedChartJet (p : ℕ) (u : ι → Word s) (x : ι → ℝ)
    (i j : Fin s) (b : Pattern s) (z : Fin s → ℂ) (k h : ℕ) : ℂ :=
  ∑ a,∑ σ : Equiv.Perm (Fin s),
    (x a*exchange p σ:ℝ)*chartWordJet i j (u a ∘ σ) b z k h

theorem signed_chart_jet_parity {i j : Fin s} (hne : i≠j) (l : ℕ)
    (u : ι → Word s) (x : ι → ℝ) (b : Pattern s)
    (z : Fin s → ℂ) (k h : ℕ) :
    signedChartJet (l+1) u x i j b z k h =
      (-1:ℂ)^(l+k+h)*signedChartJet (l+1) u x i j b z k h := by
  unfold signedChartJet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j : Equiv.Perm (Fin s))) _ _ fun σ=>?_
  change _ = (-1:ℂ)^(l+k+h) * ((x a*exchange (l+1) (σ*Equiv.swap i j):ℝ) *
      chartWordJet i j ((u a ∘ σ) ∘ Equiv.swap i j) b z k h)
  rw [exchange_swap hne,chart_word_jet_swap]
  push_cast
  have he : (-1:ℂ)^(l+k+h)*(-1)^l*(-1)^(k+h)=1 := by
    rw [show l+k+h=l+(k+h) by omega,pow_add]
    have hpow (m : ℕ) : (-1:ℂ)^m*(-1)^m=1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = ((-1:ℂ)^l*(-1)^l)*((-1)^(k+h)*(-1)^(k+h)) := by ac_rfl
      _ = _ := by rw [hpow,hpow,one_mul]
  calc
    _ = 1 * ((x a:ℂ)*(exchange (l+1) σ:ℂ)*
        chartWordJet i j (u a ∘ σ) b z k h) := by rw [one_mul]
    _ = ((-1:ℂ)^(l+k+h)*(-1)^l*(-1)^(k+h))*
          ((x a:ℂ)*(exchange (l+1) σ:ℂ)*chartWordJet i j (u a ∘ σ) b z k h) :=
        congrArg (fun c : ℂ=>c*((x a:ℂ)*(exchange (l+1) σ:ℂ)*
          chartWordJet i j (u a ∘ σ) b z k h)) he.symm
    _ = _ := by ac_rfl

theorem signed_chart_jet_forbidden {i j : Fin s} (hne : i≠j) (l : ℕ)
    (u : ι → Word s) (x : ι → ℝ) (b : Pattern s)
    (z : Fin s → ℂ) (k h : ℕ) (hp : (k+h+1)%2 ≠ (l+1)%2) :
    signedChartJet (l+1) u x i j b z k h=0 := by
  have he : (l+k+h)%2=1 := by omega
  have hd : l+k+h=2*((l+k+h)/2)+1 := by omega
  have hs : (-1:ℂ)^(l+k+h)=-1 := by
    rw [hd,pow_succ,pow_mul]
    norm_num
  have H := signed_chart_jet_parity hne l u x b z k h
  rw [hs,neg_one_mul] at H
  linear_combination H/2

end
end FQHEResearch.StaticD05.ChartBinding
