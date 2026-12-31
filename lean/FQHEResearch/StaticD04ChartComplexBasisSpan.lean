import FQHEResearch.StaticD04ChartComplexBasisRead

/-! Exact complex coordinate surjectivity of the complete original
occupation basis. Forbidden orbit coefficients vanish; permitted
ones are transported with precisely the exchange character. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart MvPolynomial
noncomputable section
variable {n l d : ℕ} {ι : Type} [Fintype ι]

theorem complex_read_transport (p : ℕ) (u : ι → Word (n+1))
    (x : ι → ℂ) (w : Word (n+1)) (τ : Equiv.Perm (Fin (n+1))) :
    read (complexSignedGuiding p u x) (w ∘ τ) =
      (exchange p τ:ℂ)*read (complexSignedGuiding p u x) w := by
  classical
  rw [complex_signed_read,complex_signed_read,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ=>?_
  change _ = if (u a ∘ σ) ∘ τ=w ∘ τ then
      x a*(exchange p (σ*τ):ℂ) else 0
  have he : (u a ∘ σ) ∘ τ=w ∘ τ ↔ u a ∘ σ=w := by
    constructor
    · intro h
      funext i
      simpa using congrFun h (τ.symm i)
    · intro h; rw [h]
  have hc : exchange p (σ*τ)=exchange p σ*exchange p τ :=
    StaticD03.Sphere.character_mul p σ τ
  by_cases h : u a∘σ=w
  · rw [if_pos h,if_pos (he.mpr h),hc]
    push_cast
    ring
  · rw [if_neg h,if_neg (fun H=>h (he.mp H))]
    simp

theorem complex_guiding_spans {u : ι → Word (n+1)} (hu : Basis l d u)
    {F : Wave (n+1)} (hF : Statistics l F) (hd : Degree d F) :
    ∃ x : ι → ℂ,complexSignedGuiding (l+1) u x=F := by
  classical
  let x : ι → ℂ := fun a=>read F (u a)/(repetitions (u a):ℂ)
  refine ⟨x,guiding_read_ext fun w=>?_⟩
  by_cases hw : Eligible l d w
  · obtain ⟨a,σ,rfl⟩:=hu.complete w hw
    rw [complex_read_transport,complex_signed_rep_read hu.separated]
    have hn : (repetitions (u a):ℂ)≠0 :=
      Nat.cast_ne_zero.mpr (repetitions_pos _).ne'
    rw [show (repetitions (u a):ℂ)*x a=read F (u a) by
      unfold x; field_simp]
    rw [read_perm hF (u a) σ]
    have hc : (exchange (l+1) σ:ℂ)*(exchange (l+1) σ:ℂ)=1 := by
      rw [← Complex.ofReal_mul]
      exact_mod_cast StaticD03.Sphere.character_sq (l+1) σ
    rw [← mul_assoc,hc,one_mul]
  · have hzero : read F w=0 := by
      by_contra h
      exact hw (read_eligible hF hd w h)
    rw [hzero,complex_signed_read]
    refine Finset.sum_eq_zero fun a _=>Finset.sum_eq_zero fun σ _=>?_
    apply if_neg
    intro he
    apply hw
    rw [← he]
    constructor
    · exact weight_perm (hu.degree a) σ
    · intro τ hτ
      have hh : u a ∘ (σ*τ*σ⁻¹) = u a := by
        funext i
        have H := congrFun hτ (σ.symm i)
        simpa using H
      have hc := (hu.separated a a _ hh).2
      have hm (α β : Equiv.Perm (Fin (n+1))) :
          exchange (l+1) (α*β)=exchange (l+1) α*exchange (l+1) β :=
        StaticD03.Sphere.character_mul _ _ _
      rw [hm,hm,mul_comm (exchange (l+1) σ),mul_assoc,← hm] at hc
      simpa [exchange] using hc

end
end FQHEResearch.StaticD05.ChartBinding
