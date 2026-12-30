import FQHEResearch.LaughlinE02Dual

/-! Exactly the transposed rectangle survives the changed tests. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {a b A B N : ℕ} {d : ℤ}

def response (N : ℕ) (p : Label a A d) (z : Label b B d) :=
  coeff (tag p) (minor (dual N A) z)

theorem top_minor (p : Label a A d) (q : Label a N d) :
    coeff (tag p) (minor (testSeq N A) q) = coeff (tag p) (minor (probe ℂ A) q) := by
  rw [minor_coeff, minor_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  rw [probe_select]
  exact congrArg (parity σ * ·) (top_test p (powers q σ 1) (N-1))

theorem response_full (hn : N = a+b) (hA : A ≤ N-1) (p : Label a A d)
    (q : Label a N d) (z : Label b B d) (he : z.val = trRows b q.val) :
    response N p z = twist N d * coeff (tag p) (minor (probe ℂ A) q) := by
  rw [response, transpose_minor hn hA q z he, coeff_C_mul, top_minor]

def enlarge (h : A ≤ N) (q : Label a A d) : Label a N d :=
  ⟨q.val, q.property.1.trans (by rw [width_two, width_two]; omega), q.property.2.1,
    fun i => (q.property.2.2.1 i).trans (by rw [width_two, width_two]; omega),
    q.property.2.2.2⟩

theorem response_conjugate (hn : N = a+b) (hA : A ≤ N-1) (hB : N ≤ B)
    (p q : Label a A d) :
    response N p (conjugate (show A ≤ N by omega) hB hn q) =
      twist N d * transition a A d p q := by
  rw [response_full hn hA p (enlarge (show A ≤ N by omega) q) _ rfl]
  rfl

theorem minor_fits {s L t : ℕ} (q : Label s L d) (w : ℕ → Y)
    (hw : ∀ j, t ≤ j → w j = 0) (hm : minor w q ≠ 0) (i : Fin s) :
    (q.val i : ℤ) ≤ width 2 s t := by
  let l : Fin s := ⟨s-1, by have := i.isLt; omega⟩
  have hl : cols q l < t := by
    by_contra hn
    apply hm
    rw [minor, det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    exact hw _ (show t ≤ (σ l).val + cols q l by omega)
  have he := q.property.2.1 (show i ≤ l by simp [l, Fin.le_def]; omega)
  have hval : l.val = s-1 := rfl
  rw [cols, hval] at hl
  rw [width_two s t]
  omega

theorem response_support (hn : N = a+b) (hA : A ≤ N-1) (hB : N ≤ B)
    (p : Label a A d) (z : Label b B d) (h : response N p z ≠ 0) :
    ∃ q : Label a A d, conjugate (show A ≤ N by omega) hB hn q = z := by
  have hfit : ∀ j, z.val j ≤ a := by
    intro j
    have hN := j.isLt
    have he := minor_fits (t := N) z (dual N A) (fun k hk => if_neg (by omega))
      (fun hm => h (by rw [response, hm, coeff_zero])) j
    rw [width_two b N] at he
    omega
  let q : Label a N d := ⟨trRows a z.val, by rw [width_two]; omega, tr_mono _ _,
    fun i => by rw [width_two a N]; have := tr_le z.val i; omega,
    (tr_size z.val hfit).trans z.property.2.2.2⟩
  have he : z.val = trRows b q.val := (tr_twice z.property.2.1 hfit).symm
  rw [response_full hn hA p q z he] at h
  have hq : minor (probe ℂ A) q ≠ 0 := fun hz => h (by rw [hz, coeff_zero, mul_zero])
  let t : Label a A d := ⟨q.val, p.property.1, q.property.2.1,
    minor_fits q _ (fun _ j => if_neg (not_lt.mpr j)) hq, q.property.2.2.2⟩
  exact ⟨t, Subtype.ext he.symm⟩

end FQHEResearch.Laughlin.Boson
