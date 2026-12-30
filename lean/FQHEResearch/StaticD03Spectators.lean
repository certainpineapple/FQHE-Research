import FQHEResearch.StaticD03PairGram

/-! Splitting a labelled s-particle quadratic form into pair forms.
Only spectator orbitals that actually occur are used. -/

namespace FQHEResearch.StaticD03.Chart
open StaticD01
noncomputable section

variable {ι : Type} [Fintype ι] {s : ℕ}

def others (e : StaticD01.Pair s) (u : Word s) : Word s :=
  fun i => if i = e.val.1 ∨ i = e.val.2 then (false,0) else u i

def density (v : Word s) := ∏ i, normSq (v i) 0

theorem density_pos (v : Word s) : 0 < density v := by
  unfold density
  apply Finset.prod_pos
  intro i _
  rw [normSq_zero]
  exact Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem spectator_prod (e : StaticD01.Pair s) (u v : Word s) :
    ∏ i, spectator u v e i 0 =
      if others e u = others e v then density (others e u) else 0 := by
  split_ifs with h
  · unfold density
    apply Finset.prod_congr rfl
    intro i _
    have hi := congrFun h i
    by_cases he : i = e.val.1 ∨ i = e.val.2
    · simp [spectator, others, he, normSq_zero]
    · simp [others, he] at hi
      simp [spectator, others, he, hi]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases he : i = e.val.1 ∨ i = e.val.2
    · simp [others, he] at hi
    · simp [others, he] at hi
      simp [spectator, he, hi]

def row (p : ℕ) (u : ι → Word s) (x : ι → ℝ) (e : StaticD01.Pair s) (v : Word s) :=
  quad (fun a b => contact p a b 0) (fun i => extract (u i) e)
    (restrict (others e ∘ u) x v)

theorem labelled_sum (p : ℕ) (u : ι → Word s) (x : ι → ℝ) :
    quad (fun a b => labelled p a b 0) u x =
      ∑ e : StaticD01.Pair s, ∑ v ∈ Finset.univ.image (others e ∘ u),
        density v * row p u x e v := by
  simp only [labelled, spectator_prod]
  rw [quad_sum (fun e : StaticD01.Pair s => fun a b =>
    contact p (extract a e) (extract b e) 0 *
      if others e a = others e b then density (others e a) else 0)]
  exact Finset.sum_congr rfl fun e _ => quad_gate
    (fun a b => contact p (extract a e) (extract b e) 0) u x (others e) density

theorem labelled_kernel (p : ℕ) (u : ι → Word s) (x : ι → ℝ) :
    quad (fun a b => labelled p a b 0) u x = 0 ↔ ∀ e v, row p u x e v = 0 := by
  have hp (e : StaticD01.Pair s) (v : Word s) : 0 ≤ density v * row p u x e v :=
    mul_nonneg (density_pos v).le (contact_nonneg _ _ _)
  rw [labelled_sum, Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ => Finset.sum_nonneg fun v _ => hp e v)]
  constructor
  · intro h e v
    by_cases hv : v ∈ Finset.univ.image (others e ∘ u)
    · exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun v _ => hp e v)).mp (h e (Finset.mem_univ _)) v hv)).resolve_left (density_pos v).ne'
    · have he (i : ι) : (others e ∘ u) i ≠ v :=
        fun hi => hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      simp only [row, quad, restrict, if_neg (he _), zero_mul, Finset.sum_const_zero]
  · exact fun h e _ => Finset.sum_eq_zero fun v _ => by rw [h, mul_zero]

end
end FQHEResearch.StaticD03.Chart