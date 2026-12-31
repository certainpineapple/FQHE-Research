import FQHEResearch.StaticD04CoordinateCreation
import FQHEResearch.StaticD04SlotWindow

/-! A fixed polynomial multiplier costs only a polynomial in the
incoming homogeneous degree. The constants may depend on this
polynomial, so this is NOT a bound on arbitrary optimizing lifts. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

theorem fixed_polynomial_mul_bound (f : P s) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ K : ℕ,
      ∀ (d : ℕ) (g : P s), g.IsHomogeneous d →
        ‖f*g‖ ≤ C₀*((d:ℝ)+1)^K*‖g‖ := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨‖c‖,norm_nonneg _,0,?_⟩
    intro d g hg
    rw [C_mul',norm_smul,pow_zero,mul_one]
  | add f h ihf ihh =>
    obtain ⟨a,ha,k,hf⟩ := ihf
    obtain ⟨b,hb,l,hh⟩ := ihh
    refine ⟨a+b,add_nonneg ha hb,max k l,?_⟩
    intro d g hg
    have hd : 1 ≤ (d:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have ha' : ((d:ℝ)+1)^k ≤ ((d:ℝ)+1)^max k l :=
      pow_le_pow_right₀ hd (le_max_left _ _)
    have hb' : ((d:ℝ)+1)^l ≤ ((d:ℝ)+1)^max k l :=
      pow_le_pow_right₀ hd (le_max_right _ _)
    rw [add_mul]
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ a*((d:ℝ)+1)^k*‖g‖ + b*((d:ℝ)+1)^l*‖g‖ :=
        add_le_add (hf d g hg) (hh d g hg)
      _ ≤ a*((d:ℝ)+1)^max k l*‖g‖ + b*((d:ℝ)+1)^max k l*‖g‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' ha) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hb) (norm_nonneg _))
      _ = _ := by ring
  | mul_X f i ih =>
    obtain ⟨a,ha,k,hf⟩ := ih
    refine ⟨a*2^k,by positivity,k+1,?_⟩
    intro d g hg
    have hg' : (X i*g).IsHomogeneous (d+1) := by
      simpa only [Nat.add_comm] using (isHomogeneous_X ℂ i).mul hg
    have hbase : ((d+1:ℕ):ℝ)+1 ≤ 2*((d:ℝ)+1) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have hp : (((d+1:ℕ):ℝ)+1)^k ≤ (2*((d:ℝ)+1))^k :=
      pow_le_pow_left₀ (by positivity) hbase _
    rw [mul_assoc]
    refine (hf (d+1) _ hg').trans ?_
    calc
      _ ≤ a*(2*((d:ℝ)+1))^k*‖X i*g‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp ha) (norm_nonneg _)
      _ ≤ a*(2*((d:ℝ)+1))^k*(((d:ℝ)+1)*‖g‖) :=
        mul_le_mul_of_nonneg_left (coordinate_mul_norm_poly i hg) (by positivity)
      _ = _ := by rw [mul_pow,pow_succ]; ring

theorem fixed_polynomial_window_bound (f : P s) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ K : ℕ,
      ∀ (j : Fin s) (L d : ℕ) (g : P s), g.IsHomogeneous d →
        ‖slotWindow j L (f*g)‖ ≤ C₀*((d:ℝ)+1)^K*‖slotWindow j L g‖ := by
  obtain ⟨C₀,hC,K,h⟩ := fixed_polynomial_mul_bound f
  refine ⟨C₀,hC,K,?_⟩
  intro j L d g hg
  rw [slot_window_mul]
  exact (slot_window_norm _ _ _).trans
    (h d _ (slot_window_homogeneous hg))

end
end FQHEResearch.StaticD04
