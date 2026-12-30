import FQHEResearch.LaughlinE05Series

/-! Coefficientwise implementation of left shifts on the classes of g. -/

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
noncomputable section

variable {R : Type} [CommRing R] {v : ℕ → R}
variable {f g F G : PowerSeries R}

def shifted (f : PowerSeries R) (v : ℕ → R) (i : ℕ) : PowerSeries R :=
  mk fun j => coeff R j f * v (i+j)

@[simp] theorem shifted_one (v : ℕ → R) (i : ℕ) : shifted 1 v i = C R (v i) := by
  ext n
  cases n <;> simp [shifted]

def Acts (f g : PowerSeries R) (v : ℕ → R) : Prop :=
  ∀ i, f * C R (v i) = shifted g v i

theorem Acts.coeff_eq (h : Acts f g v) (i j : ℕ) :
    coeff R j f * v i = coeff R j g * v (i+j) := by
  rw [← coeff_mul_C, h, shifted, coeff_mk]

theorem Acts.mul_shifted (h : Acts f g v) (s : PowerSeries R) (i : ℕ) :
    f * shifted s v i = shifted (g*s) v i := by
  ext n
  simp only [shifted, coeff_mul, coeff_mk, sum_mul]
  apply sum_congr rfl
  rintro ⟨j,k⟩ hj
  have e : j+k=n := mem_antidiagonal.mp hj
  dsimp only
  rw [mul_left_comm, h.coeff_eq, mul_left_comm, ← mul_assoc,
    show i+k+j = i+n by omega]

theorem Acts.mul (h : Acts f g v) (h' : Acts F G v) : Acts (f*F) (g*G) v := by
  intro i
  rw [mul_assoc,h',h.mul_shifted]

theorem Acts.pow (h : Acts f g v) (n : ℕ) : Acts (f^n) (g^n) v := by
  induction n with
  | zero => intro i; simp
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Acts.inv (h : Acts f g v) (hf : F*f=1) (hg : g*G=1) : Acts F G v := by
  intro i
  have he := h.mul_shifted G i
  rw [hg, shifted_one] at he
  rw [← he, ← mul_assoc, hf, one_mul]

theorem acts_inverse {r : ℕ} (hF : F*f = 1)
    (he : ∀ i, f * shifted ((1-X)^r) v i = C R (v i)) :
    Acts f ((mk 1)^r) v := by
  have h : Acts F ((1-X)^r) v := by
    intro i
    rw [← he, ← mul_assoc, hF, one_mul]
  apply h.inv (by rw [mul_comm, hF])
  rw [← mul_pow,mul_comm,mk_one_mul_one_sub_eq_one,one_pow]

theorem acts_coeff {r : ℕ} (h : Acts f ((mk 1)^(r+1)) v) (i j : ℕ) :
    coeff R j f * v i = ((r+j).choose r : R) * v (i+j) := by
  rw [h.coeff_eq,mk_one_pow_eq_mk_choose_add, coeff_mk]

end
end FQHEResearch.LaughlinE05
