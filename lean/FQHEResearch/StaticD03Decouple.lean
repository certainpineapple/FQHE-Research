import FQHEResearch.StaticD03FullLift

/-! Exact decomposition of the five-particle energy by deleting the
middle magnetic channels. No positivity of the exterior inverse is
required, and no bound on the exterior amplitudes is imposed. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Block Filter Set
noncomputable section

theorem restrict_quad {ι κ U : Type} [Fintype ι] [Fintype κ] (K : U → U → ℝ)
    (u : ι → U) (v : κ → U) (x : ι → ℝ) (y : κ → ℝ)
    (hh : ∀ i j, K (u i) (v j) = 0 ∧ K (v j) (u i) = 0) :
    quad K (Sum.elim u v) (Sum.elim x y) = quad K u x + quad K v y := by
  simp only [quad, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    (hh _ _).1, (hh _ _).2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

theorem parts {ι : Type} [Fintype ι] (p N A B : ℕ) (u : ι → Five → Orb) (x : ι → ℝ) :
    quad (fullEntry p N) u x =
      quad (contribution p N A B true) u x + quad (contribution p N A B false) u x := by
  simp only [quad, full_split p N A B, mul_add, add_mul, Finset.sum_add_distrib]

variable {l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ)

theorem exclusion :
    ∀ᶠ N : ℕ in atTop, ∀ (a : ι × κ) (b : Outer N (d+3) (e+2)),
    contribution (l+1) N (d+3) (e+2) true (inside A B N a) b.val = 0 ∧
    contribution (l+1) N (d+3) (e+2) true b.val (inside A B N a) = 0 := by
  filter_upwards [eventually_all.mpr fun a : ι × κ =>
    join_legal (A.words a.1) (B.words a.2), eventually_all.mpr fun a : ι × κ =>
    join_core (A.basis.degree a.1) (B.basis.degree a.2), eventually_gt_atTop (d+e+5)]
    with N hx hc hn a b
  have hb := b.property.2.1
  exact ⟨isolated (hx a) b.property.1 (by omega) (fun h => hb (h.mp (hc a))),
    isolated b.property.1 (hx a) (by omega) (fun h => hb (h.mpr (hc a)))⟩

theorem decouple :
    ∀ᶠ N : ℕ in atTop, ∀ x z,
      complexEnergy A B N (decode A B N x z) =
      internal A.localBlock B.localBlock (1/N) x + residual A B N x z := by
  filter_upwards [exclusion A B, retained_quad A B] with N hh he x z
  change realEnergy A B N (realPart A B N x z) + realEnergy A B N z.2.val = _
  rw [realEnergy, parts (l+1) N (d+3) (e+2)]
  have hs := restrict_quad _ (inside A B N) Subtype.val (Function.uncurry x) z.1 hh
  rw [he] at hs
  change quad _ (globalWord A B N) (realPart A B N x z) = _ at hs
  rw [hs, residual]
  simp only [add_assoc, realEnergy]

theorem full_fiber :
    ∀ᶠ N : ℕ in atTop, sphereEnergy A B N =
    full (fun k => internal A.localBlock B.localBlock (1/k)) (residual A B)
      (allowed A.localBlock B.localBlock) N /
    (A.localBlock.normSq (1/N) * B.localBlock.normSq (1/N)) := by
  filter_upwards [decouple A B] with N h
  unfold sphereEnergy full minimum
  congr 2
  ext r
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,z,rfl⟩ := complete A B N y hy
    exact ⟨(x,z),⟨hx,trivial⟩,(h x z).symm⟩
  · rintro ⟨⟨x,z⟩,hx,rfl⟩
    exact ⟨_,decode_lift A B N x hx.1 z,h x z⟩

end
end FQHEResearch.StaticD03.Sphere