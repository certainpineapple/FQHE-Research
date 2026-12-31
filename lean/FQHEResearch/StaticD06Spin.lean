import FQHEResearch.StaticD06Channels

/-! Relative cyclotron coordinates in a pair with the allowed parity.
The fourth coordinate is the center excitation. -/

namespace FQHEResearch.StaticD06
noncomputable section

abbrev C3 := I → ℂ

def compress {V : Type*} [AddCommGroup V] (x : Spin → V) : I → V :=
  ![x (false,false),x (false,true) - x (true,false),-x (true,true)]

def insertSpin {V : Type*} [AddCommGroup V] [Module ℂ V] (x : I → V) (b : Spin) : V :=
  if b.1 then (if b.2 then -x 2 else -((1/2:ℂ) • x 1))
  else (if b.2 then (1/2:ℂ) • x 1 else x 0)

theorem compress_insert {V : Type*} [AddCommGroup V] [Module ℂ V] (x : I → V) :
    compress (insertSpin x) = x := by
  have h : (2:ℂ)⁻¹ + (2:ℂ)⁻¹ = 1 := by norm_num
  funext i
  fin_cases i <;> simp [compress,insertSpin,← add_smul,h]

def reVec (v : C3) : Amplitude := fun i => (v i).re
def imVec (v : C3) : Amplitude := fun i => (v i).im

def jetComplex (p j : ℕ) (v : C3) :=
  jetEnergy p j (reVec v) + jetEnergy p j (imVec v)

def complexCost (p j : ℕ) (v : C3) :=
  ‖v 0 - (j+1:ℂ)*v 1 + (j+1:ℂ)*(j+2)*v 2‖^2 +
  (if j+2 < p then 4*‖v 1 - 2*(j+2:ℂ)*v 2‖^2 + 8*‖v 2‖^2 else 0) +
  (if j+4 < p then 16*‖v 2‖^2 else 0)

theorem complex_cost (p j : ℕ) (v : C3) :
    single p j (reVec v) + single p j (imVec v) = (2:ℝ)^j * complexCost p j v := by
  rw [single_eq,single_eq,← mul_add,complexCost]
  congr 1
  rw [add_add_add_comm]
  conv => lhs; arg 1; rw [add_add_add_comm]
  congr 1
  focus congr 1
  all_goals simp only [reVec,imVec,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,Complex.one_re,Complex.one_im,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,mul_zero,zero_add,add_zero,sub_zero]
  all_goals first | ring1 | (split_ifs <;> first | omega | ring)

theorem jetComplex_formula {p j : ℕ} (hj : j < p) (v : C3) :
    (oscillatorWeight 1 j : ℝ) * jetComplex p j v = scale p * 4^j * complexCost p j v := by
  rw [jetComplex,pair_contact hj,pair_contact hj,← add_div,← mul_add,complex_cost]
  have h : (oscillatorWeight 1 j : ℝ) = (j.factorial:ℝ) * 2^j := by
    simp [oscillatorWeight,lengthSq]
  have hd := fact_pos j
  rw [h,show (4:ℝ)^j = 2^j*2^j by rw [← mul_pow]; norm_num]
  field_simp
  <;> ring

end
end FQHEResearch.StaticD06
