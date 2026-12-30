import FQHEResearch.StaticD03Trial

/-! Flux limits of the actual normalized five-particle Schur values.
Treat positive and singular limiting internal blocks separately. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Block Filter Topology
noncomputable section

variable {d e l : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ)

theorem cross_decay (x : ι → κ → ℝ) :
    Tendsto (fun N => residual A B N x (vacuum A B N)) atTop (𝓝 0) := by
  have ht (a b : ι × κ) := ((trial_entry (l+1) (A.basis.degree a.1) (B.basis.degree a.2)
    (A.basis.degree b.1) (B.basis.degree b.2)).const_mul (x a.1 a.2)).mul_const (x b.1 b.2)
  have h := tendsto_finset_sum Finset.univ fun a _ =>
    tendsto_finset_sum Finset.univ fun b _ => ht a b
  simpa only [trial,quad,inside,Function.uncurry,Finset.sum_const_zero,mul_zero,zero_mul] using h

theorem strict_limit (ha : Strict (A.localBlock.contact 0)) :
    Tendsto (sphereEnergy A B) atTop (𝓝 (plane A.localBlock B.localBlock)) := by
  let U := A.localBlock
  let V := B.localBlock
  have h := full_strict_limit (internal_regular U V) (internal_scale U V)
    (internal_form U V) (internal_strict U V ha) tendsto_one_div_atTop_nhds_zero_nat
    (both_closed U.low V.low U.input V.input) (both_nonempty _ _ _ _)
    (residual_nonneg A B) (vacuum A B) (fun x _ => cross_decay A B x)
  have hd := h.div (U.norm_limit.mul V.norm_limit) (mul_pos U.norm_pos V.norm_pos).ne'
  exact hd.congr' ((full_fiber A B).mono fun _ he => he.symm)

theorem zero_limit (ha : A.localBlock.HasZeroLift) (hb : B.localBlock.HasZeroLift) :
    Tendsto (sphereEnergy A B) atTop (𝓝 0) := by
  let U := A.localBlock
  let V := B.localBlock
  obtain ⟨x,hx,h₁⟩ := ha
  obtain ⟨y,hy,h₂⟩ := hb
  have ht : Tendsto (fun N : ℕ => internal U V (1/N) (tensor x y)) atTop (𝓝 0) := by
    have he : internal U V 0 (tensor x y) = 0 := by
      have ha' : U.contact 0 x = 0 := h₁
      have hb' : V.contact 0 y = 0 := h₂
      rw [internal,joint_tensor U.planar V.planar,ha',hb',mul_zero,mul_zero,zero_add]
    have hu : Tendsto (fun N : ℕ => ((1:ℝ)/N, tensor x y)) atTop (𝓝 (0, tensor x y)) :=
      tendsto_one_div_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    have ht' := (internal_regular U V (tensor x y)).tendsto.comp hu
    change Tendsto _ _ (𝓝 (internal U V 0 (tensor x y))) at ht'
    rw [he] at ht'
    exact ht'
  have h := full_zero_limit (q := fun N => internal U V (1/N)) (tensor_mem hx hy)
    (vacuum A B) ((internal_nonneg U V).mono fun _ hn t _ => hn t)
    (residual_nonneg A B) ht (cross_decay A B (tensor x y))
  have hd := h.div (U.norm_limit.mul V.norm_limit) (mul_pos U.norm_pos V.norm_pos).ne'
  rw [zero_div] at hd
  exact hd.congr' ((full_fiber A B).mono fun _ he => he.symm)

end
end FQHEResearch.StaticD03.Sphere