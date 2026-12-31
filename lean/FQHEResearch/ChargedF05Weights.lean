import FQHEResearch.ChargedF05Lagrange
import FQHEResearch.ChargedF05Program

/-! W.B and W.H. Explicit regular lifts of the constant one-center
table and of the double-center table with the required gap power. -/

open Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n j p : ℕ}

def rising (p r : ℕ) := ∏ l ∈ range r, rate p l

theorem rising_ne (hp : 1 ≤ p) (r : ℕ) : rising p r ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => rate_ne hp _

theorem rising_succ (p r : ℕ) : rising p (r+1) = rising p r * rate p r :=
  prod_range_succ _ _

def oneWeight (p : ℕ) (_ : Chart 1 j) := (rising p j)⁻¹

theorem one_step (hp : 1 ≤ p) (q : Chart 1 j) (i : Fin 1) :
    oneWeight p q = marker p q i * oneWeight p (push q i) := by
  have h : q.seen 0 = j := by simpa using q.count
  fin_cases i
  simp [oneWeight,marker,slope,h,rising_succ]
  field_simp [rate_ne hp,rising_ne hp]

def signRate (p a b : ℕ) := (-1:ℂ)^b / (rising p a * rising p b)

def doubleWeight (p n : ℕ) (q : Chart 2 j) :=
  gap q^(2*n+j) * signRate p (q.seen 0) (q.seen 1)

theorem double_mem (p n : ℕ) : (doubleWeight p n : Chart 2 j → ℂ) ∈ coeffs 2 j := by
  have h : (doubleWeight p n : Chart 2 j → ℂ) =
      gap^(2*n) * (fun q : Chart 2 j => gap q^j * signRate p (q.seen 0) (j-q.seen 0)) := by
    funext q
    have he := q.count
    rw [Fin.sum_univ_two] at he
    rw [doubleWeight,Pi.mul_apply,Pi.pow_apply,pow_add,mul_assoc,show j-q.seen 0 = q.seen 1 by omega]
  rw [h]
  exact (coeffs _ _).mul_mem ((coeffs _ _).pow_mem gap_mem _) (count_weight (j:=j)
    (fun a => signRate p a (j-a)))

theorem double_step (hp : 1 ≤ p) (n : ℕ) (q : Chart 2 j) (i : Fin 2) :
    doubleWeight p (n+1) q = marker p q i * doubleWeight p n (push q i) := by
  have h₀ : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have he : 2*(n+1)+j = (2*n+(j+1))+1 := by omega
  have hg : gap (push q i) = gap q := rfl
  rw [doubleWeight,doubleWeight,hg,he,pow_succ]
  fin_cases i <;>
    simp [marker,push,slope,h₀,h₁,signRate,rising_succ,pow_succ,gap] <;>
    field_simp [rate_ne hp,rising_ne hp] <;> ring

end FQHEResearch.OrbitalWindow.Mark
