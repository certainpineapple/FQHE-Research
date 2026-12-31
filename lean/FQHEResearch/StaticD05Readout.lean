import FQHEResearch.StaticD05Lower

/-! A contact row has a definite outgoing guiding degree. Write
M+1 for the physical block and M+j for the outgoing degree. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

abbrev Read := Wave 4 →ₗ[ℂ] P 4

def Reads (e : Fin 6) (j : ℕ) (L : Read) : Prop :=
  ∀ ⦃M x F⦄, F ∈ Lifts (M+1) x → Relative 4 (M+j) (L F) ∧
    ∀ (t : Incident e) (B : ℕ),
      L (window (M+1) (B+1) t.val F) = slice t.val (M+j) (B+j) (L F)

variable {e : Fin 6} {j : ℕ} {L K : Read}

theorem Reads.add (h : Reads e j L) (g : Reads e j K) : Reads e j (L + K) := by
  intro M x F hF
  refine ⟨((h hF).1.add (g hF).1),fun t B => ?_⟩
  rw [LinearMap.add_apply,LinearMap.add_apply,map_add,(h hF).2,(g hF).2]

theorem Reads.sub (h : Reads e j L) (g : Reads e j K) : Reads e j (L - K) := by
  intro M x F hF
  refine ⟨((h hF).1.sub (g hF).1),fun t B => ?_⟩
  rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,(h hF).2,(g hF).2]

theorem Reads.scale (h : Reads e j L) (c : ℂ) : Reads e j (c • L) := by
  intro M x F hF
  refine ⟨?_,fun t B => ?_⟩
  · rw [LinearMap.smul_apply,← C_mul']; exact (h hF).1.scale c
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,(h hF).2]

def mid (e : Fin 6) : P 4 →ₗ[ℂ] P 4 where
  toFun := center e
  map_add' := map_add _
  map_smul' a x := by simp [center,← C_mul']

theorem Reads.center (h : Reads e j L) : Reads e j (mid e ∘ₗ L) := by
  intro M x F hF
  refine ⟨center_relative_grade e (h hF).1,fun t B => ?_⟩
  rw [LinearMap.comp_apply,(h hF).2]
  exact center_slice t.prop (h hF).1 _

theorem Reads.diff (h : Reads e (j+1) L) : Reads e j (Four.diff e ∘ₗ L) := by
  intro M x F hF
  have hd := diff_grade e (h hF).1
  rw [← Nat.add_assoc,Nat.add_sub_cancel] at hd
  refine ⟨hd,fun t B => ?_⟩
  rw [LinearMap.comp_apply,(h hF).2,← Nat.add_assoc B,diff_slice t.prop (h hF).1,
    ← Nat.add_assoc M,Nat.add_sub_cancel]
  rfl

def get (e : Fin 6) (s : Pattern 4) (a b : Bool) : Read :=
  LinearMap.proj (setPair (ends e).1 (ends e).2 s a b)

def level (e : Fin 6) (s : Pattern 4) := bars (setPair (ends e).1 (ends e).2 s false false)

theorem grade_get (e : Fin 6) (s : Pattern 4) (a b : Bool) :
    Reads e (level e s + 1 + (if a then 1 else 0) + (if b then 1 else 0)) (get e s a b) := by
  let i := (ends e).1
  let j := (ends e).2
  have hn : i ≠ j := distinct e
  have hr : setPair i j (setPair i j s a b) false false = setPair i j s false false := by
    funext k; simp only [setPair,Function.update_apply]; split_ifs <;> rfl
  have hb := reset_bars hn (setPair i j s a b)
  rw [hr,show setPair i j s a b i = a by simp [setPair,hn],
    show setPair i j s a b j = b by simp [setPair]] at hb
  have he (M : ℕ) : M + (level e s + 1 + (if a then 1 else 0) + (if b then 1 else 0)) =
      M+1 + bars (setPair i j s a b) := by
    change M + (bars (setPair i j s false false) + 1 + _ + _) = _
    omega
  intro M x F hF
  rw [he]
  refine ⟨hF.2 _,fun t B => ?_⟩
  rw [he B]
  rfl

end
end FQHEResearch.StaticD05.Four
