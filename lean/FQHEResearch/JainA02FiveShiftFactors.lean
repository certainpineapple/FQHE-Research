import FQHEResearch.JainA02Eq15Product
import FQHEResearch.JainA02FiveResidualCancel

open MvPolynomial Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FiveShiftFactors
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02FiveResidualCancel
open FQHEResearch.JainA02Eq15MixedFactor

abbrev U (k s : ℕ) := Fin k⊕Fin s

/-- Eq14 factor on the exact center/singleton sum-labelled
coordinate ring used for the second grouping. -/
noncomputable def Eq14GroupedFactor (k s : ℕ) : RPoly k s :=
  (∏ e : CenterEdge k,(MvPolynomial.X (Sum.inl e.val.2)-MvPolynomial.X (Sum.inl e.val.1))^6)*
  (∏ e : Fin k×Fin s,(MvPolynomial.X (Sum.inl e.1)-MvPolynomial.X (Sum.inr e.2))^2)*
  (∏ e : CenterEdge s,(MvPolynomial.X (Sum.inr e.val.2)-MvPolynomial.X (Sum.inr e.val.1))^2)

/-- Actual common scaling of the two centers about the chosen
singleton. Independent slope R variables Xa and Xb keep
the leading difference nonzero in the spectator ring. -/
def collapse5 {k s : ℕ} (a b : Fin k) (t : Fin s) : U k s→U k s :=
  collapseCenterPair a b t

noncomputable def slope5 {k s : ℕ} (a b : Fin k) (i : U k s) : RPoly k s :=
  if i=Sum.inl a∨i=Sum.inl b then MvPolynomial.X i else 0

noncomputable def fiveShift {k s : ℕ} (a b : Fin k) (t : Fin s) : RPoly k s→+*Polynomial (RPoly k s) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i=>Polynomial.C (MvPolynomial.X (collapse5 a b t i))+Polynomial.X*Polynomial.C (slope5 a b i))

theorem fiveShift_eval_zero {k s : ℕ} (a b : Fin k) (t : Fin s) (P : RPoly k s) :
    (fiveShift a b t P).eval 0=MvPolynomial.rename (collapse5 a b t) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [fiveShift]
  | add P Q hP hQ => simp [map_add,Polynomial.eval_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,Polynomial.eval_mul,hP]
    simp [fiveShift]

theorem fiveShift_difference {k s : ℕ} (a b : Fin k) (t : Fin s) (u v : U k s) :
    fiveShift a b t (MvPolynomial.X v-MvPolynomial.X u)=
      Polynomial.C (MvPolynomial.X (collapse5 a b t v)-MvPolynomial.X (collapse5 a b t u))+
      Polynomial.X*Polynomial.C (slope5 a b v-slope5 a b u) := by
  rw [map_sub]
  simp [fiveShift,Polynomial.C_sub] <;> ring

def insideTriple {k s : ℕ} (a b : Fin k) (t : Fin s) (i : U k s) : Prop :=
  i=Sum.inl a∨i=Sum.inl b∨i=Sum.inr t

theorem collapse5_eq_iff {k s : ℕ} (a b : Fin k) (t : Fin s) (u v : U k s) (hne : u≠v) :
    collapse5 a b t u=collapse5 a b t v↔insideTriple a b t u∧insideTriple a b t v := by
  rcases u with u|u <;> rcases v with v|v <;>
    simp only [collapse5,collapseCenterPair,insideTriple,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,
      Sum.inr_ne_inl,or_false,false_or] at hne ⊢ <;>
    (try split_ifs) <;> simp_all [eq_comm]

theorem slope_difference_ne {k s : ℕ} (a b : Fin k) (t : Fin s) (u v : U k s)
    (hne : u≠v) (hu : insideTriple a b t u) (hv : insideTriple a b t v) :
    slope5 a b v-slope5 a b u≠0 := by
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    simp [slope5,sub_ne_zero,MvPolynomial.X_ne_zero,MvPolynomial.X_injective.eq_iff] at hne ⊢ <;>
    first | exact hne | exact Ne.symm hne

instance insideTripleDecidable {k s : ℕ} (a b : Fin k) (t : Fin s) (i : U k s) :
    Decidable (insideTriple a b t i) := by
  unfold insideTriple
  infer_instance

def edgeOrder5 {k s : ℕ} (a b : Fin k) (t : Fin s) (u v : U k s) : ℕ :=
  if insideTriple a b t u∧insideTriple a b t v then 1 else 0

noncomputable def edgeLeading5 {k s : ℕ} (a b : Fin k) (t : Fin s) (u v : U k s) :
    Polynomial (RPoly k s) :=
  if insideTriple a b t u∧insideTriple a b t v then Polynomial.C (slope5 a b v-slope5 a b u)
  else fiveShift a b t (MvPolynomial.X v-MvPolynomial.X u)

/-- Every literal Eq14 difference factor has shift order
one exactly for the three pair edges and order zero otherwise,
with nonzero constant after removal of the t power. -/
theorem edge_leading5 {k s : ℕ} (a b : Fin k) (t : Fin s) (u v : U k s) (hne : u≠v) :
    fiveShift a b t (MvPolynomial.X v-MvPolynomial.X u)=
      Polynomial.X^(edgeOrder5 a b t u v)*edgeLeading5 a b t u v ∧
    (edgeLeading5 a b t u v).coeff 0≠0 := by
  classical
  unfold edgeOrder5 edgeLeading5
  by_cases h : insideTriple a b t u∧insideTriple a b t v
  · rw [if_pos h,if_pos h]
    have he := (collapse5_eq_iff a b t u v hne).2 h
    refine ⟨?_,?_⟩
    · rw [fiveShift_difference,he,sub_self,map_zero,zero_add,pow_one]
    · simpa using slope_difference_ne a b t u v hne h.1 h.2
  · rw [if_neg h,if_neg h,pow_zero,one_mul]
    refine ⟨rfl,?_⟩
    have hne' : collapse5 a b t u≠collapse5 a b t v :=
      fun he=>h ((collapse5_eq_iff a b t u v hne).1 he)
    rw [fiveShift_difference,Polynomial.coeff_add,Polynomial.coeff_C,if_pos rfl,Polynomial.coeff_X_mul_zero,add_zero]
    exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne hne'.symm)

end FQHEResearch.JainA02FiveShiftFactors
