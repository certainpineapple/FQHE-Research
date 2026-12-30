import FQHEResearch.StaticD02Kernel

/-! Recover the two physical one-particle levels at the effective flux. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

abbrev OneBody (m : ℕ) := States 0 1 m

def singletonTable (m : ℕ) : (Label m → ℂ) →ₗ[ℂ] sector 0 1 m where
  toFun x := ⟨fun r => x (r 0), by
    intro r i j hij
    exact False.elim (hij (Subsingleton.elim _ _))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def oneBody (m : ℕ) : (Label m → ℂ) ≃ₗ[ℂ] OneBody m :=
  (LinearEquiv.ofBijective (singletonTable m) (by
    constructor
    · intro x y h
      funext a
      exact congrFun (congrArg Subtype.val h) (fun _ => a)
    · intro x
      refine ⟨fun a => x.val (fun _ => a), Subtype.ext ?_⟩
      funext r
      exact congrArg x.val (show (fun _ => r 0) = r from
        funext fun i => congrArg r (Subsingleton.elim 0 i)))).trans (coordinates 0 1 m)

def lowerColumn (k : Fin (m+1)) : Label m → ℂ :=
  Pi.single (0,k.castSucc) 1 + Pi.single (1,k.succ) 1

theorem wave_single (a : Label m) :
    wave 1 m (singletonTable m (Pi.single a 1)).val =
      orbital (u 0) (v 0) (star (u 0)) (star (v 0)) a := by
  ext z
  rw [wave_apply]
  rw [← (Equiv.funUnique (Fin 1) (Label m)).symm.sum_comp]
  change (∑ b : Label m, ((Pi.single a 1 : Label m → ℂ) b) *
    ∏ i, mode (z i) b) = _
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same, one_mul, Fintype.prod_unique]
    unfold mode orbital
    split_ifs <;> simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      ContinuousMap.star_apply] <;> rfl
  · intro b _ h
    rw [Pi.single_eq_of_ne h]
    exact zero_mul _
  · simp

theorem lower_wave (k : Fin (m+1)) :
    (oneBody m (lowerColumn k)).val =
      realization 1 (lowMode m (fun _ : Fin 1 => k)) := by
  change realization 1 (wave 1 m (singletonTable m (lowerColumn k)).val) = _
  apply congrArg (realization 1)
  rw [lowerColumn, map_add, Submodule.coe_add, map_add, wave_single, wave_single]
  simp only [lowMode, Fintype.prod_unique, orbital, show k.castSucc.val = k.val from rfl,
    Fin.val_succ, if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide),
    show m+1-k.val = m-k.val+1 by omega, Nat.add_sub_add_right, pow_succ]
  change _ = (u (0 : Fin 1)) ^ (m-k.val) * v 0 ^ k.val
  calc
    _ = u (0 : Fin 1) ^ (m-k.val) * v 0 ^ k.val *
        (u 0 * star (u 0) + v 0 * star (v 0)) := by ring
    _ = _ := by rw [spinor_unit, mul_one]

theorem lower_independent (m : ℕ) :
    LinearIndependent ℂ (fun k : Fin (m+1) => oneBody m (lowerColumn k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h k
  have ht : ∑ i, c i • lowerColumn i = 0 := by
    apply (oneBody m).injective
    rw [map_sum, map_zero]
    simp_rw [map_smul]
    exact h
  have he := congrFun ht (0,k.castSucc)
  simpa [lowerColumn, Finset.sum_apply, Pi.single_apply] using he

end
end FQHEResearch.StaticD02
