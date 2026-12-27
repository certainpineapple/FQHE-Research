import FQHEResearch.StaticD01PlaneBlock

/-! D.2 in the pair center and an orthonormal spectator basis. -/

namespace FQHEResearch.StaticD01.Plane
open MeasureTheory LinearMap Polynomial
noncomputable section

variable {p n : ℕ} {d : ℤ}

theorem coeffAt_scale (o : Order p) (k : ℂ) (P : Series ℂ) :
    coeffAt o (c k * P) = k * coeffAt o P := by
  simp only [coeffAt, c, coeff_C_mul]

theorem product_eval {R : ℕ} (o : Order p) (a b : Orb R) (s : Disk) :
    coeffAt o (weightedOrb a (-1) * weightedOrb b 1) s =
      (t s) ^ (2 * (R+1)) * coeffAt o
        (physicalOrb a (-1) (center (R+1) s) * physicalOrb b 1 (center (R+1) s)) := by
  unfold coeffAt
  rw [← coeff_atPoint, map_mul, weightedOrb_eval, weightedOrb_eval, mul_mul_mul_comm,
    ← pow_add, ← two_mul]
  simp only [c, ← map_pow, coeff_C_mul]

theorem weightedPair_eval (l : Test p n d) (x : block p n d) (s : Disk) :
    weightedPair l x s =
      (t s) ^ (2 * (bound n d + 1)) * pairJet l x (center (bound n d + 1) s) := by
  simp only [weightedPair, coe_mk, AddHom.coe_mk, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, product_eval, pairJet, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

def density (L : ℕ) (s : Disk) : ℝ :=
  Real.exp (-2 * (-scale L * Real.log s.1.val)) * (scale L / s.1.val)

theorem weightedPair_sq (l : Test p n d) (x : block p n d) (s : Disk) :
    scale (bound n d + 1) * ‖weightedPair l x s‖ ^ 2 =
    density (bound n d + 1) s * ‖pairJet l x (center (bound n d + 1) s)‖ ^ 2 := by
  have ht : ‖t s‖ = s.1.val := by
    change ‖(s.1.val : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.1.prop.1]
  rw [weightedPair_eval, norm_mul, norm_pow, ht, mul_pow, ← pow_mul,
    show 2 * (bound n d + 1) * 2 = 4 * (bound n d + 1) by omega, ← mul_assoc]
  rcases s.1.prop.1.eq_or_lt with hs | hs
  · simp [density, ← hs]
  · rw [density, gaussian_density _ hs]

/-- No orbital is lost by the finite cutoff in the fixed-degree block. -/
theorem guiding_bound (r : Fin n → ℕ) (ℓ : Fin n → Fin 2)
    (hd : (∑ i, (r i : ℤ)) - (∑ i, ((ℓ i).val : ℤ)) = d) (i : Fin n) :
    r i ≤ bound n d := by
  have hr : (r i : ℤ) ≤ ∑ j, (r j : ℤ) :=
    Finset.single_le_sum (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
  have hℓ : (∑ j, ((ℓ j).val : ℤ)) ≤ n := by
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℤ) := Finset.sum_le_sum (fun j _ => by omega)
      _ = _ := by simp
  unfold bound
  omega

/-- t and the azimuth divided by 2π have unit Lebesgue measure. -/
def planeEnergy (x : block p n d) : ℝ :=
  planeWeight p * ∑ l : Test p n d, ∫ s,
    density (bound n d + 1) s * ‖pairJet l x (center (bound n d + 1) s)‖ ^ 2 ∂μ


theorem plane_energy (x : block p n d) :
    (planeWeight p * scale (bound n d + 1)) *
      ∑ l : Test p n d, ‖radial (weightedPair l x)‖ ^ 2 = planeEnergy x := by
  rw [mul_assoc, Finset.mul_sum, planeEnergy]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [radial_norm, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (weightedPair_sq l x))

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (B : Submodule ℂ E) (K : Submodule ℂ B)
    {ι : Type*} [Fintype ι] (U : ι → B →ₗ[ℂ] Lp ℂ 2 μ)

def projected := K.orthogonalProjection.toLinearMap

def minimumValue (g : ℝ) (x : K) := energy (schur K (penalty g U)) x

theorem value_minimum (g : ℝ) (hg : 0 ≤ g) (x : K) :
    IsLeast {r : ℝ | ∃ y : B, projected B K y = x ∧ g * ∑ i, ‖U i y‖ ^ 2 = r}
      (minimumValue B K U g x) :=
  penalty_minimum g U K hg x

end

def channels (p n : ℕ) (d : ℤ) (l : Test p n d) :=
  radial ∘ₗ weightedPair l

theorem plane_minimum (x : low p n d) :
    IsLeast {r : ℝ | ∃ y : block p n d, projected (block p n d) (low p n d) y = x ∧
      planeEnergy y = r} (minimumValue (block p n d) (low p n d) (channels p n d)
        (planeWeight p * scale (bound n d + 1)) x) := by
  simp only [← plane_energy]
  exact value_minimum _ _ (channels p n d) _
    (mul_pos (planeWeight_pos p) (scale_pos _)).le x

end
end FQHEResearch.StaticD01.Plane
