import FQHEResearch.StaticD07Frame

/-! A relabeling rescales each one-factor coefficient by the exchange
character, preserving the physical wave, norm and energy. -/

namespace FQHEResearch.StaticD07.Frame
open StaticD03 StaticD03.Chart
noncomputable section

variable {s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {u : ι → Word s} {v : κ → Word s}
    (e : Frame u v) (p : ℕ)

theorem wave_eq (x : κ → ℝ) : wave p u (e.pull p x) = wave p v x := by
  funext b
  simp only [wave, superpose, assign, signed, Fintype.sum_prod_type, pull]
  refine Fintype.sum_equiv e.index _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft (e.perm i)) _ _ fun σ => ?_
  rw [← e.aligned i, mul_assoc, ← sign_mul]
  rfl

theorem input_eq {n l d : ℕ} {f : Plane.P (n+1)}
    (A : Chart.Sector l d f ι) (B : Chart.Sector l d f κ)
    (h : Frame A.words B.words) : A.input = h.pull (l+1) B.input := by
  apply independent A.basis.separated
  rw [h.wave_eq, A.polynomial, B.polynomial]

theorem mass_eq (t : ℝ) (x : κ → ℝ) :
    mass (fun i => metric (u i) t) (e.pull p x) =
      mass (fun j => metric (v j) t) x := by
  refine Fintype.sum_equiv e.index _ _ fun i => ?_
  simp only [pull, mul_pow, sign_sq, mul_one, e.metric_eq]

omit [Fintype ι] [Fintype κ] in
theorem entry_eq (t : ℝ) (i j : ι) :
    exchange p (e.perm i) * exchange p (e.perm j) * entry p (u i) (u j) t =
      entry p (v (e.index i)) (v (e.index j)) t := by
  rw [entry, entry, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (e.perm i)) _ _ fun σ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (e.perm j)) _ _ fun τ => ?_
  rw [← e.aligned i, ← e.aligned j]
  simp only [Equiv.coe_mulLeft, sign_mul, Equiv.Perm.coe_mul, Function.comp_assoc]
  ring

theorem energy_eq (t : ℝ) (x : κ → ℝ) :
    energy p u t (e.pull p x) = energy p v t x := by
  unfold energy
  refine Fintype.sum_equiv e.index _ _ fun i => Fintype.sum_equiv e.index _ _ fun j => ?_
  rw [← e.entry_eq p t i j, pull, pull]
  ring

end
end FQHEResearch.StaticD07.Frame
