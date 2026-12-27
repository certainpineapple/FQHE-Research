import FQHEResearch.StaticD01Spinor
import FQHEResearch.StaticD01Gram
import FQHEResearch.StaticD01Weights

/-! Literal two-level pair amplitudes of D.1 in a homogeneous monomial basis. -/

namespace FQHEResearch.StaticD01
open MeasureTheory Polynomial LinearMap
noncomputable section

abbrev Label (M : ℕ) := Fin 2 × Fin (M+2)
abbrev Table (n M : ℕ) := (Fin n → Label M) → ℂ

variable {n M p : ℕ}

/-- The two levels have bidegrees (M+1,1), with the LLL homogenized. -/
def orbital {R : Type*} [CommRing R] (a b c d : R) (l : Label M) : R :=
  a ^ (M + 1 - l.2.val) * b ^ l.2.val * (if l.1 = 0 then c else d)

def expand {R : Type*} [CommRing R] [Algebra ℂ R] (M : ℕ)
    (a b c d : Fin n → R) : Table n M →ₗ[ℂ] R where
  toFun T := ∑ r, T r • ∏ i, orbital (a i) (b i) (c i) (d i) (r i)
  map_add' T U := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k T := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc]

def wave (n M : ℕ) : Table n M →ₗ[ℂ] SphereField n :=
  expand M u v (fun i => star (u i)) (fun i => star (v i))

def pairSeries (M : ℕ) (e : Pair n) : Table n M →ₗ[ℂ] Jet n :=
  expand M (jetU e M) (jetV e M) (jetBarU e M) (jetBarV e M)

def pairCoeff (M : ℕ) (e : Pair n) (a b : ℕ) :
    Table n M →ₗ[ℂ] SphereField n where
  toFun T := (((pairSeries M e T).coeff a).coeff b)
  map_add' T U := by rw [map_add, coeff_add, coeff_add]
  map_smul' k T := by rw [map_smul, coeff_smul, coeff_smul]; rfl

def amplitude (M : ℕ) (l : Channel n p) : Table n M →ₗ[ℂ] SphereField n :=
  pairCoeff M l.1 l.2.val.1.val l.2.val.2.val

theorem all_channels (T : Table n M) :
    (∀ l : Channel n p, amplitude M l T = 0) ↔
    ∀ (e : Pair n) (a b : ℕ), a + b < p → pairCoeff M e a b T = 0 := by
  constructor
  · intro h e a b hab
    exact h (e, ⟨(⟨a,by omega⟩,⟨b,by omega⟩),hab⟩)
  · intro h l
    exact h l.1 _ _ l.2.prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] Table n M)

def contactMap (l : Channel n p) : E →ₗ[ℂ] Lp ℂ 2 (sphere n) :=
  realization n ∘ₗ amplitude M l ∘ₗ T

def contact (p : ℕ) : E →ₗ[ℂ] E :=
  penalty (sphereWeight p M) (fun l : Channel n p => contactMap T l)

theorem contact_positive (p : ℕ) (hM : 0 < M) : Positive (contact T p) :=
  penalty_positive _ _ (sphereWeight_pos p M hM).le

theorem contact_zero_iff (hM : 0 < M) (x : E) :
    contact T p x = 0 ↔
    ∀ (e : Pair n) (a b : ℕ), a + b < p → pairCoeff M e a b (T x) = 0 := by
  rw [contact, penalty_zero_iff _ _ (sphereWeight_pos p M hM), ← all_channels]
  apply forall_congr'
  intro l
  change realization n (amplitude M l (T x)) = 0 ↔ _
  exact (LinearMap.map_eq_zero_iff _ (realization_injective n))

end
end FQHEResearch.StaticD01
