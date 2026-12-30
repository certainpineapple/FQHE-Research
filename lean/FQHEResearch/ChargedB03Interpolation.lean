import FQHEResearch.ChargedB04OddBound

/-! Paper II, B.23. Polynomial interpolation on a set of variable
nodes. All divisibility and degree calculations are before evaluation. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02CompactEq14 JainA02Eq14Factors JainA02Eq15Product JainA02Eq15Degree

variable {I : Type} [DecidableEq I] {a b : I}

theorem diagonal_dvd {P : MvPolynomial I ℂ}
    (hz : rename (collapseAny a b) P = 0) : X b - X a ∣ P := by
  suffices X b - X a ∣ P - rename (collapseAny a b) P by simpa [hz] using this
  clear hz
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    rw [map_mul,rename_X]
    by_cases hi : i = b
    · subst i
      simp only [collapseAny,if_true] at *
      rw [show P * X b - rename _ P * X a =
        P * (X b - X a) + (P - rename (collapseAny a b) P) * X a by ring]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hP _)
    · rw [show collapseAny a b i = i by simp [collapseAny,hi],← sub_mul]
      exact dvd_mul_of_dvd_left hP _

variable [Fintype I]

noncomputable def nodes (b : I) (S : Finset I) : MvPolynomial I ℂ :=
  ∏ a ∈ S, (X b - X a)

theorem nodes_ne {S : Finset I} (hb : b ∉ S) : nodes b S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a ha =>
    (generic_diff_prime a b (fun h => hb (h ▸ ha))).ne_zero

theorem nodes_dvd {S : Finset I} (hb : b ∉ S) {P : MvPolynomial I ℂ}
    (hz : ∀ a ∈ S, rename (collapseAny a b) P = 0) : nodes b S ∣ P := by
  have h (a) (ha : a ∈ S) : a ≠ b := fun he => hb (he ▸ ha)
  simpa only [nodes,pow_one] using
    variable_prime_powers S (fun a => X b - X a) (fun _ => 1) P
      (fun a ha => generic_diff_prime a b (h a ha))
      (fun a ha c hc hac => generic_distinct_not_dvd a b c b (h a ha) (h c hc)
        (fun he => hac he.1) (fun he => h a ha he.1))
      (fun a ha => by rw [pow_one]; exact diagonal_dvd (hz a ha))

theorem nodes_degree (i : I) {S : Finset I} (hb : b ∉ S) :
    degreeOf i (nodes b S) = if i = b then S.card else if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    simp [nodes]
    rw [← map_one (C : ℂ →+* MvPolynomial I ℂ), degreeOf_C]
  | @insert a S ha ih =>
    have hba : a ≠ b := fun e => hb (e ▸ Finset.mem_insert_self _ _)
    have hbS : b ∉ S := fun h => hb (Finset.mem_insert_of_mem h)
    rw [show nodes b (insert a S) = (X b - X a) * nodes b S by
      simp only [nodes,Finset.prod_insert ha],generic_degree_mul _ _ _
      (generic_diff_prime a b hba).ne_zero (nodes_ne hbS),ih hbS,
      generic_difference_degree _ _ _ hba,Finset.card_insert_of_not_mem ha]
    by_cases e : i = b
    · simp [e, Nat.add_comm]
    by_cases f : i = a
    · subst i; simp [ha,hba]
    simp [e,f]

theorem nodes_ext {S : Finset I} (hb : b ∉ S) {P : MvPolynomial I ℂ}
    (hd : degreeOf b P < S.card)
    (hz : ∀ a ∈ S, rename (collapseAny a b) P = 0) : P = 0 := by
  obtain ⟨Q,hQ⟩ := nodes_dvd hb hz
  by_contra hne
  have hn : Q ≠ 0 := fun he => hne (by rw [hQ,he,mul_zero])
  rw [hQ,generic_degree_mul _ _ _ (nodes_ne hb) hn,nodes_degree b hb,if_pos rfl] at hd
  omega

end FQHEResearch.SingleHole
