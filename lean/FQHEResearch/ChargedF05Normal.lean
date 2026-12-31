import FQHEResearch.ChargedF05Program

/-! Vandermonde divisibility is inherited by marked charts, so it
suffices to prove it in the original physical row image. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
variable {k j n p : ℕ}

theorem predecessor (q : Chart k (j+1)) : ∃ r : Chart k j, ∃ i, push r i = q := by
  obtain ⟨i,hi⟩ : ∃ i, q.seen i ≠ 0 := by
    by_contra! h
    have := q.count
    simp [h] at this
  let f (l : Fin k) := q.seen l - if i = l then 1 else 0
  have h (l : Fin k) : f l + (if i = l then 1 else 0) = q.seen l := by
    by_cases e : i = l
    · subst l; simp [f,Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    · simp [f,e]
  have hs : ∑ l, f l = j := by
    have e := q.count
    rw [← show (fun l => f l + (if i = l then 1 else 0)) = q.seen from funext h] at e
    simpa [sum_add_distrib] using e
  refine ⟨⟨q.w,q.distinct,f,hs⟩,i,?_⟩
  cases q
  unfold push
  congr 1
  exact funext h

theorem Normal.next (hp : 1 ≤ p) (hn : ∀ q : Chart k j, Normal p (n+1) q)
    (r : Chart k (j+1)) : Normal p n r := by
  obtain ⟨q,i,rfl⟩ := predecessor r
  intro t
  obtain ⟨f,hf,he⟩ := hn q t
  let z := (marker p q i)⁻¹
  refine ⟨C z * pin n (q.w i) f,fun σ => by rw [map_mul,rename_C,pin_sym hf _ σ],?_⟩
  have e := congrArg (pin n (q.w i)) he
  rw [pin_run hp,map_mul,pin_base,mul_right_comm] at e
  have he' : C (marker p q i) * run p n t (push q i) = base p n * pin n (q.w i) f := by
    apply mul_right_cancel₀ (pow_ne_zero (p+1) (pinned_ne n (q.w i)))
    rw [e]
    ring
  unfold z
  rw [mul_left_comm,← he',← mul_assoc,← map_mul,inv_mul_cancel₀ (marker_ne hp q i),
    map_one,one_mul]

theorem correction (hp : 1 ≤ p) (hk : 1 ≤ k) (hu : k ≤ 2)
    (hn : ∀ q : Chart k j, Normal p (n+1) q) (t : Program k)
    {T : Chart k j → V (n+1)}
    (hr : Family (coeffs k j) T) (hs : ∀ q, Sym (T q))
    (he : ∀ q i, C (marker p q i) * run p n t (push q i) =
      base p n * pin n (q.w i) (T q)) :
    ∃ G : Chart k j → V (n+1), Family (coeffs k j) G ∧ (∀ q, Sym (G q)) ∧
      (∀ q i, pin n (q.w i) (G q) = 0) ∧
      ∀ q, base p (n+1) * T q = run p (n+1) t q + base p (n+1) * G q := by
  choose f hf ef using fun q => hn q t
  have hF : Family (coeffs k j) f := Family.clear (p:=p) (by
    simp only [← ef]
    exact reg_run p hk hu t)
  refine ⟨fun q => T q - f q,hr.sub hF,
    fun q σ => by rw [map_sub,hs q σ,hf q σ],?_,?_⟩
  · intro q i
    have e := congrArg (pin n (q.w i)) (ef q)
    rw [pin_run hp,map_mul,pin_base,mul_right_comm,he] at e
    rw [map_sub,sub_eq_zero]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (p+1) (pinned_ne n (q.w i))) (base_ne p n))
    rw [← e]
    ring
  · intro q
    rw [ef q,mul_sub,add_sub_cancel]

end FQHEResearch.OrbitalWindow.Mark
