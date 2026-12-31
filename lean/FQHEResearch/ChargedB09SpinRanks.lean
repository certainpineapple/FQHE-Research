import FQHEResearch.ChargedB09Quadrupole
import FQHEResearch.ChargedB09Mixed
import FQHEResearch.ChargedB09Pivots1

/-! Exact ranks of the projected highest-weight contact kernels in the
retained spin-one and spin-two coordinates. -/

namespace FQHEResearch.ChargedB09
open Module Quadrupole

noncomputable section

def detector : spinTwo.Target →ₗ[ℂ] ℂ where
  toFun v := equation v.1 v.2
  map_add' _ _ := by
    simp only [equation, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add]
    abel
  map_smul' _ _ := by
    simp only [equation, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_add]
    ring

private theorem killed {k : ℕ} {x : ℕ → ℂ} (hx : Highest k x)
    {f : Probe → Row} {t p : MatrixRows} {u : Row} (hf : shell k = f)
    (ht : matrix f L2.T = t) (hp : L2.P.map f = p)
    (h : combine (strip (combination t p) ++ correction k u) = []) :
    spinTwo.readings k x ∈ LinearMap.ker detector := by
  change equation (evaluate 27 (matrix (shell k) L2.T) x)
    (evaluate 5 (L2.P.map (shell k)) x) = 0
  rw [hf,ht,hp]
  exact of_certificate hx h

private theorem ordinary_shell : shell 0 = ordinary := by
  unfold shell
  exact if_pos (by decide)

private theorem single_shell : shell 2 = single 2 := by
  unfold shell
  exact if_neg (by decide)

theorem detector_kills : spinTwo.pool 2 ≤ LinearMap.ker detector := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,x,hk,hx,_,rfl⟩
  have h : k = 0 ∨ k = 2 := by omega
  rcases h with rfl|rfl
  · exact killed hx ordinary_shell L2K0.contacts_eq L2K0.probes_eq certificate0
  · exact killed hx single_shell L2K2.contacts_eq L2K2.probes_eq certificate2

theorem fifth_separates : spinTwo.survivors 2 < spinTwo.survivors 3 := by
  refine lt_of_le_of_ne (spinTwo.mono (by decide)) ?_
  intro he
  have hm := Mixed.fifth
  rw [← he] at hm
  have hz : detector (0,pivot 4 155880684081862740000000) = 0 := detector_kills hm
  change equation 0 (pivot 4 155880684081862740000000) = 0 at hz
  norm_num [equation,pivot, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl] at hz

theorem spin_one_rank : finrank ℂ (spinOne.survivors 2) = 2 := by
  refine le_antisymm ((spinOne.survivors 2).finrank_le.trans ?_) Pivots1.lower_bound
  simp [spinOne, finrank_pi_fintype]

theorem spin_two_ranks :
    finrank ℂ (spinTwo.survivors 2) = 4 ∧ finrank ℂ (spinTwo.survivors 3) = 5 := by
  have hl := Pivots2.lower_bound
  have hm := Submodule.finrank_lt_finrank_of_lt fifth_separates
  have hu := (spinTwo.survivors 3).finrank_le
  have hd : finrank ℂ (Fin spinTwo.d → ℂ) = 5 := by simp [spinTwo, finrank_pi_fintype]
  rw [hd] at hu
  omega

end

end FQHEResearch.ChargedB09
