import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Dimension bound for two families lifted from smaller quotients. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open LinearMap Module

variable {K U V W X Y Z : Type*} [Field K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module K U] [Module K V] [Module K W]
  [Module K X] [Module K Y] [Module K Z] [Module.Finite K U] [Module.Finite K V] [Module.Finite K W]

theorem two_lifts (a : U →ₗ[K] X) (b : V →ₗ[K] Y) (c : W →ₗ[K] Z)
    (p : U →ₗ[K] W) (q : V →ₗ[K] W)
    (hp : ∀ x y, c (p x + q y) = 0 → a x = 0)
    (hq : ∀ y, c (q y) = 0 → b y = 0) :
    finrank K (range a) + finrank K (range b) ≤ finrank K (range c) := by
  obtain ⟨f,hf⟩ := a.rangeRestrict.exists_rightInverse_of_surjective a.range_rangeRestrict
  obtain ⟨g,hg⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  let T := c.rangeRestrict.comp ((p.comp f).coprod (q.comp g))
  have hin : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    rintro ⟨x,y⟩ he
    have ht : c (p (f x) + q (g y)) = 0 := congrArg Subtype.val he
    have hx : x = 0 := by
      calc
        x = a.rangeRestrict (f x) := (DFunLike.congr_fun hf x).symm
        _ = 0 := Subtype.ext (hp _ _ ht)
    subst x
    rw [map_zero, map_zero, zero_add] at ht
    refine Prod.ext rfl ?_
    change y = 0
    calc
      y = b.rangeRestrict (g y) := (DFunLike.congr_fun hg y).symm
      _ = 0 := Subtype.ext (hq _ ht)
  have h := LinearMap.finrank_le_finrank_of_injective hin
  rw [Module.finrank_prod] at h
  exact h

end FQHEResearch.LaughlinE03