import FQHEResearch.LaughlinE01Block

/-! Ordered occupation coordinates. An odd power excludes repetitions. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin

variable {m s ℓ : ℕ} {d : ℤ} {J : Type}

def Occupation (m s ℓ : ℕ) (d : ℤ) :=
  {q : Orb m s ℓ d // Monotone q.val ∧ (Odd m → Function.Injective q.val)}

instance (m s ℓ : ℕ) (d : ℤ) : Fintype (Occupation m s ℓ d) := by
  classical
  exact Fintype.ofInjective (fun x => (x : Occupation m s ℓ d).val) Subtype.val_injective

def permute (q : Orb m s ℓ d) (σ : Perm (Fin s)) : Orb m s ℓ d :=
  ⟨q.val ∘ σ, fun i => q.property.1 (σ i), (Equiv.sum_comp σ
    (fun i => (q.val i : ℤ))).trans q.property.2⟩

def Rows (M : Matrix (Orb m s ℓ d) J ℂ) :=
  ∀ (q : Orb m s ℓ d) (i j : Fin s), i ≠ j → ∀ c,
    M (permute q (swap i j)) c = (-1)^m * M q c

def pick (M : Matrix (Orb m s ℓ d) J ℂ) : Matrix (Occupation m s ℓ d) J ℂ :=
  M.submatrix Subtype.val id

theorem Rows.permute_apply {M : Matrix (Orb m s ℓ d) J ℂ} (h : Rows M)
    (q : Orb m s ℓ d) (σ : Perm (Fin s)) (c : J) :
    M (permute q σ) c = parity σ ^ m * M q c := by
  induction σ using Perm.swap_induction_on' with
  | one => simp [parity]; rfl
  | mul_swap σ i j hij ih =>
    change M (permute (permute q σ) (swap i j)) c = _
    rw [h _ _ _ hij, ih, parity_mul, mul_pow, show parity (swap i j) = -1 by
      simp [parity, Perm.sign_swap hij]]
    ring

theorem Rows.pick_rank [Fintype J] {M : Matrix (Orb m s ℓ d) J ℂ} (h : Rows M) :
    (pick M).rank = M.rank := by
  apply le_antisymm
  · apply rank_ker_le
    intro x hx
    funext q
    exact congrFun hx q.val
  apply rank_ker_le
  intro x hx
  funext q
  by_cases hu : Odd m → Function.Injective q.val
  · let σ := Tuple.sort q.val
    let u : Occupation m s ℓ d := ⟨permute q σ, Tuple.monotone_sort q.val,
      fun ho => (hu ho).comp σ.injective⟩
    have he : ∑ c, M (permute q σ) c * x c = 0 := congrFun hx u
    simp only [h.permute_apply, mul_assoc, ← Finset.mul_sum] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (parity_ne _))
  · have ho : Odd m := by by_contra hn; exact hu (fun h' => (hn h').elim)
    have he : ¬Function.Injective q.val := fun e => hu (fun _ => e)
    unfold Function.Injective at he
    push_neg at he
    obtain ⟨i,j,heq,hij⟩ := he
    have hq : permute q (swap i j) = q := by
      apply Subtype.ext
      change q.val ∘ swap i j = q.val
      funext k
      by_cases hi : k = i
      · subst k; simp [heq]
      by_cases hj : k = j
      · subst k; simp [heq]
      simp [swap_apply_of_ne_of_ne hi hj]
    apply Finset.sum_eq_zero
    intro c _
    have hc := h q i j hij c
    rw [hq, ho.neg_one_pow, neg_one_mul] at hc
    have hz : M q c = 0 := (mul_eq_zero.mp (by
      rw [two_mul, ← sub_neg_eq_add, ← hc, sub_self] : (2 : ℂ) * M q c = 0)).resolve_left
        two_ne_zero
    simp only [hz, zero_mul]

end FQHEResearch.Laughlin
