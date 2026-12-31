import FQHEResearch.StaticD04D06PairBasisSpan

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem pair_center_hasse_delta (a d : ℕ) (c : ℂ) :
    pairCenterRead 0 1 (pairHasseJet 0 1 a (C c*delta^d)) =
      if a=d then C (c*(2:ℂ)^d) else 0 := by
  let H := centerHom (0:Fin 2) 1
  have hn : (0:Fin 2)≠1 := by decide
  have h : (pairHasse (0:Fin 2) 1 delta).map H=Polynomial.C (2:P 2)*Polynomial.X := by
    unfold delta JainDifferencePrime.difference
    simp only [map_sub,pairHasse,eval₂Hom_X',pairHassePoint,if_pos rfl,if_neg hn.symm,if_true,
      Polynomial.map_sub,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,H,
      centerHom_Xi hn,centerHom_Xj hn,map_ofNat]
    ring
  change H (pairHasseJet 0 1 a (C c*delta^d))=_
  rw [pairHasseJet,← Polynomial.coeff_map,map_mul,map_pow,Polynomial.map_mul,Polynomial.map_pow,h]
  have hc : (pairHasse (0:Fin 2) 1 (C c)).map H=Polynomial.C (C c) := by
    simp [pairHasse,H]
  rw [hc,mul_pow,← Polynomial.C_pow,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  by_cases he : a=d
  · rw [if_pos he,if_pos he]
    simp only [mul_one,map_mul,map_pow,map_ofNat]
  · simp [he,Ne.symm he]

theorem pair_diff_delta_power (d : ℕ) (c : ℂ) :
    pairDiff 0 1 (C c*delta^(d+1))=C ((2:ℂ)*(d+1:ℂ)*c)*delta^d := by
  have h0 : pderiv (0:Fin 2) delta = -1 := by simp [delta,JainDifferencePrime.difference]
  have h1 : pderiv (1:Fin 2) delta = 1 := by simp [delta,JainDifferencePrime.difference]
  simp only [pair_diff_apply,pderiv_C_mul,pderiv_pow,h0,h1,Nat.add_sub_cancel]
  push_cast
  simp only [map_mul,map_add,map_natCast,map_one,map_ofNat]
  ring

def d06GroundCoeff (d : ℕ) (z : StaticD06.C3) : ℂ :=
  z 0-(d+1:ℂ)*z 1+(d+1:ℂ)*(d+2:ℂ)*z 2

def d06AntiCoeff (d : ℕ) (z : StaticD06.C3) : ℂ := z 1-2*(d+2:ℂ)*z 2

theorem d06_pair_sources (d : ℕ) (z : StaticD06.C3) (b : Pattern 2) :
    pairGround 0 1 (d06PairBasisWave d z) b = C (d06GroundCoeff d z)*delta^d ∧
    pairPlus 0 1 (d06PairBasisWave d z) b = 0 ∧
    pairDouble 0 1 (d06PairBasisWave d z) b = C (-z 2)*delta^(d+2) ∧
    pairAnti 0 1 (d06PairBasisWave d z) b = C (d06AntiCoeff d z)*delta^(d+1) := by
  have H (a c : Bool) : d06PairBasisWave d z (setPair 0 1 b a c) =
      C (StaticD06.insertSpin z (a,c))*delta^(d+ (if a then 1 else 0)+(if c then 1 else 0)) := by
    have hb : bars (setPair (0:Fin 2) 1 b a c)=(if a then 1 else 0)+(if c then 1 else 0) := by
      unfold bars
      rw [Fin.sum_univ_two]
      simp [setPair]
    unfold d06PairBasisWave
    rw [hb,← Nat.add_assoc]
    simp [setPair]
  have h00 := H false false
  have h01 := H false true
  have h10 := H true false
  have h11 := H true true
  norm_num [StaticD06.insertSpin,smul_eq_mul] at h00 h01 h10 h11
  have hm : pairMix 0 1 (d06PairBasisWave d z) b=C (z 1)*delta^(d+1) := by
    rw [pairMix,h01,h10]
    have hh : (C (1/2:ℂ):P 2)+C (1/2:ℂ)=1 := by rw [← map_add]; norm_num
    calc
      _=(C (1/2:ℂ)+C (1/2:ℂ))*C (z 1)*delta^(d+1) := by ring
      _=_ := by rw [hh,one_mul]
  have hp : pairPlus 0 1 (d06PairBasisWave d z) b=0 := by
    rw [pairPlus,h01,h10,add_neg_cancel]
  have hd : pairDouble 0 1 (d06PairBasisWave d z) b=C (-z 2)*delta^(d+2) := by
    simpa [pairDouble,map_neg,neg_mul,Nat.add_assoc] using h11
  refine ⟨?_,hp,hd,?_⟩
  · rw [pairGround,h00,hm,hd,show d+2=d+1+1 by omega,
      pair_diff_delta_power,pair_diff_delta_power,pair_diff_delta_power]
    simp only [← mul_assoc,← map_mul,← sub_mul,← map_sub]
    congr 1
    unfold d06GroundCoeff
    push_cast
    ring
  · rw [pairAnti,hm,hd,show d+2=d+1+1 by omega,pair_diff_delta_power]
    simp only [← add_mul,← map_add]
    congr 1
    unfold d06AntiCoeff
    push_cast
    ring

end
end FQHEResearch.StaticD05.ChartBinding
