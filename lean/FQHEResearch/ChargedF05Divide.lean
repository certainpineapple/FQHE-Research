import FQHEResearch.ChargedF05Plug

/-! Remove all free-point factors when the next marker table vanishes. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {k j n : ℕ}

def factor (q : Chart k j) (e : Fin n × Fin k) : V n := X e.1 - C (q.w e.2)

def wall (n : ℕ) (q : Chart k j) : V n := ∏ e, factor q e

theorem lin_ne (i : Fin n) (z : ℂ) : (X i - C z : V n) ≠ 0 := by
  intro h
  have := congrArg (eval (fun _ => z+1)) h
  simp at this

theorem wall_ne (n : ℕ) (q : Chart k j) : wall n q ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => lin_ne _ _

theorem wall_sym (n : ℕ) (q : Chart k j) : Sym (wall n q) := by
  intro σ
  unfold wall factor
  simp only [map_prod,map_sub,rename_X,rename_C]
  exact Equiv.prod_comp (Equiv.prodCongr σ (Equiv.refl _)) (factor q)

def zeros (s : Finset (Fin n × Fin k)) (T : Chart k j → V n) :=
  ∀ q, ∀ e ∈ s, plug e.1 (q.w e.2) (T q) = 0

theorem divide (s : Finset (Fin n × Fin k)) (T : Chart k j → V n)
    (hr : Family (coeffs k j) T) (hz : zeros s T) :
    ∃ G : Chart k j → V n, Family (coeffs k j) G ∧
      ∀ q, T q = (∏ e ∈ s, factor q e) * G q := by
  induction s using Finset.induction_on generalizing T with
  | empty => exact ⟨T,hr,by simp⟩
  | @insert e s he ih =>
    obtain ⟨F,hF,ef⟩ := Family.remainder e.1 (center_mem e.2) hr
    have hf (q) : T q = factor q e * F q := by
      simpa only [hz q e (mem_insert_self ..),sub_zero] using ef q
    have h : zeros s F := by
      intro q l hl
      have hne : l ≠ e := fun h => he (h ▸ hl)
      have eq := hz q l (mem_insert_of_mem hl)
      rw [hf,map_mul] at eq
      apply (mul_eq_zero.mp eq).resolve_left
      rw [factor,map_sub,plug_X,show plug l.1 (q.w l.2) (C (q.w e.2)) = C (q.w e.2) by simp [plug]]
      split
      · next h =>
        have h' : l.2 ≠ e.2 := fun he => hne (Prod.ext h.symm he)
        intro h
        have hh := congrArg (eval (fun _ => 0)) h
        exact (sub_ne_zero.mpr (q.distinct.ne h')) (by simpa using hh)
      · exact lin_ne _ _
    obtain ⟨G,hG,eg⟩ := ih F hF h
    exact ⟨G,hG,fun q => by rw [hf,eg,prod_insert he,mul_assoc]⟩

theorem free_factor (T : Chart k j → V (n+1)) (hr : Family (coeffs k j) T)
    (hs : ∀ q, Sym (T q)) (hz : ∀ q i, pin n (q.w i) (T q) = 0) :
    ∃ G : Chart k j → V (n+1), Family (coeffs k j) G ∧ (∀ q, Sym (G q)) ∧
      ∀ q, T q = wall (n+1) q * G q := by
  obtain ⟨G,hG,h⟩ := divide univ T hr
    (fun q e _ => plug_sym (hs q) _ (hz q e.2) e.1)
  change ∀ q, T q = wall (n+1) q * G q at h
  refine ⟨G,hG,?_,h⟩
  intro q σ
  apply mul_left_cancel₀ (wall_ne (n+1) q)
  have e := hs q σ
  rwa [h,map_mul,wall_sym _ _ σ] at e

end FQHEResearch.OrbitalWindow.Mark
