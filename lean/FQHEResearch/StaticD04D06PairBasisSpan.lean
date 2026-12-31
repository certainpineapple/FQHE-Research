import FQHEResearch.StaticD04D06PairRelativeBasis

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem d06_pair_basis_span {p d : ℕ} (h : d%2=(p-1)%2) {F : Wave 2}
    (hF : F∈actualLocalSpace 1 p d) :
    ∃ z : StaticD06.C3,F=d06PairBasisWave d z := by
  choose c hc using fun b=>relative_two_span (hF.2 b)
  let b00 : Pattern 2 := ![false,false]
  let b01 : Pattern 2 := ![false,true]
  let b10 : Pattern 2 := ![true,false]
  let b11 : Pattern 2 := ![true,true]
  have hs := hF.1 0 1 (by decide) b01
  have he : b01∘Equiv.swap 0 1=b10 := by
    funext i
    fin_cases i <;> rfl
  have hb01 : bars b01=1 := by decide
  have hb10 : bars b10=1 := by decide
  have hδ : rename (Equiv.swap (0:Fin 2) 1) delta=-delta := by
    simp [delta,JainDifferencePrime.difference,rename_X]
  have hsign : (-1:P 2)^d=(-1:P 2)^(p-1) := by
    rw [← Nat.mod_add_div d 2,← Nat.mod_add_div (p-1) 2,pow_add,pow_add,h]
    simp [pow_mul]
  rw [he,hc b01,hc b10,hb01,hb10,map_mul,map_pow,rename_C,hδ,neg_pow,pow_succ,hsign] at hs
  letI : NoZeroDivisors (P 2) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ 2
  have hS : (-1:P 2)^(p-1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hD : delta^(d+1)≠0 := pow_ne_zero _ delta_ne
  have hC : C (-c b01) = (C (c b10):P 2) := by
    apply mul_right_cancel₀ hD
    apply mul_left_cancel₀ hS
    rw [← hs]
    simp [map_neg]
    ring
  have hmix : c b10= -c b01 := by
    have H := congrArg (coeff (0 : Fin 2 →₀ ℕ)) hC
    simpa [coeff_C] using H.symm
  let z : StaticD06.C3 := ![c b00,2*c b01,-c b11]
  refine ⟨z,?_⟩
  funext b
  rw [hc b]
  cases h0 : b 0 <;> cases h1 : b 1
  · have hb : b=b00 := by funext i; fin_cases i <;> simp [b00,h0,h1]
    subst b
    simp [d06PairBasisWave,z,b00,StaticD06.insertSpin]
  · have hb : b=b01 := by funext i; fin_cases i <;> simp [b01,h0,h1]
    subst b
    simp [d06PairBasisWave,z,b01,StaticD06.insertSpin,C_mul',smul_eq_mul]
  · have hb : b=b10 := by funext i; fin_cases i <;> simp [b10,h0,h1]
    subst b
    simp [d06PairBasisWave,z,b10,StaticD06.insertSpin,hmix,smul_eq_mul]
  · have hb : b=b11 := by funext i; fin_cases i <;> simp [b11,h0,h1]
    subst b
    simp [d06PairBasisWave,z,b11,StaticD06.insertSpin]

end
end FQHEResearch.StaticD05.ChartBinding
