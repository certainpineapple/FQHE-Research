import FQHEResearch.PairedH03Lift
import FQHEResearch.PairedH01Order
import FQHEResearch.PairedH03Balance

/-! Paper V, (R.17). A fixed coloring, before permutation averaging. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal PairedH01

variable {N a c : ℕ} (e : Fin (N+1) ≃ PairVar a c)
abbrev LeftGroup (e : Fin (N+1) ≃ PairVar a c) : Finset (Fin (N+1)) :=
  univ.image (fun i => e.symm (Sum.inl i))

theorem left_mem (i : Fin a) : e.symm (Sum.inl i) ∈ LeftGroup e :=
  mem_image_of_mem _ (mem_univ i)

theorem right_mem (i : Fin c) : e.symm (Sum.inr i) ∈ (LeftGroup e)ᶜ := by
  simp [LeftGroup]

theorem card_groups : (LeftGroup e).card = a ∧ ((LeftGroup e)ᶜ).card = c := by
  have h : (LeftGroup e).card = a := by
    rw [LeftGroup,card_image_of_injective _ (show Function.Injective (fun i : Fin a => e.symm (Sum.inl i)) from
      e.symm.injective.comp Sum.inl_injective),
      card_univ,Fintype.card_fin]
  refine ⟨h,?_⟩
  have he := Fintype.card_congr e
  simp [PairVar] at he
  rw [card_compl,Fintype.card_fin,h]
  omega

def core (e : Fin (N+1) ≃ PairVar a c) : P N :=
  squareDelta (LeftGroup e)^3 * squareDelta (LeftGroup e)ᶜ

def seed (e : Fin (N+1) ≃ PairVar a c) (q : Poly (PairVar a c)) : P N :=
  core e * rename e.symm q

theorem square_homogeneous (S : Finset (Fin (N+1))) :
    IsHomogeneous (squareDelta S) (2*S.card.choose 2) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [squareDelta] using (isHomogeneous_C (Fin (N+1)) (1:ℂ))
  | @insert i S hi ih =>
    rw [squareDelta_insert _ _ hi,card_insert_of_not_mem hi,Nat.choose,Nat.choose_one_right,
      Nat.mul_add]
    refine IsHomogeneous.mul ?_ ih
    have h := IsHomogeneous.prod S (fun j => (X j - X i : P N)^2) (fun _ => 2)
      (fun j _ => by simpa using ((isHomogeneous_X ℂ j).sub (isHomogeneous_X ℂ i)).pow 2)
    simpa [Nat.mul_comm] using h

theorem seed_degree {d : ℕ} {q : Poly (PairVar a c)} (hq : IsHomogeneous q d) :
    IsHomogeneous (seed e q) (6*a.choose 2 + 2*c.choose 2 + d) := by
  have h := ((square_homogeneous (LeftGroup e)).pow 3).mul
    (square_homogeneous (LeftGroup e)ᶜ)
  rw [(card_groups e).1,(card_groups e).2] at h
  unfold seed core
  convert h.mul (hq.rename_isHomogeneous (f:=⇑e.symm)) using 1
  ring

theorem square_nonzero {J : Type} [NoZeroDivisors (Poly J)] (f : Fin (N+1) → J) (S : Finset (Fin (N+1))) :
    rename f (squareDelta S) ≠ 0 ↔ Set.InjOn f S := by
  constructor
  · intro h i hi j hj he
    by_contra hn
    obtain ⟨Q,hQ⟩ := squareDelta_dvd S hi hj hn
    apply h
    rw [hQ,map_mul,map_pow,map_sub,rename_X,rename_X,he,sub_self,zero_pow (by decide),zero_mul]
  · intro h
    unfold squareDelta
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i hi
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    split
    · rename_i hij
      rw [map_pow,map_sub,rename_X,rename_X]
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hij.ne (h hi hj (X_injective he.symm))))
    · simp

end FQHEResearch.PairedH03
