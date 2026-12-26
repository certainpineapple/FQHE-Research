import FQHEResearch.FiniteMvPolynomialDomain
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

def chargedCollapse {I : Type*} [DecidableEq I] (i j k : I) : I :=
  if k=j then i else k

noncomputable def chargedDifference {I : Type*} (i j : I) : MvPolynomial I ℂ :=
  X j-X i

theorem chargedDifference_dvd_sub_rename {I : Type*} [DecidableEq I] (i j : I)
    (p : MvPolynomial I ℂ) :
    chargedDifference i j ∣ p-rename (chargedCollapse i j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [chargedDifference]
  | add p q hp hq =>
    rw [map_add]
    rw [show p+q-(rename (chargedCollapse i j) p+rename (chargedCollapse i j) q) =
        (p-rename (chargedCollapse i j) p)+(q-rename (chargedCollapse i j) q) by ring]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul,rename_X]
    have hk : chargedDifference i j ∣
        (X k : MvPolynomial I ℂ)-X (chargedCollapse i j k) := by
      by_cases he : k=j
      · subst k
        simp [chargedDifference,chargedCollapse]
      · simp [chargedCollapse,he]
    rw [show p*X k-rename (chargedCollapse i j) p*X (chargedCollapse i j k) =
      (p-rename (chargedCollapse i j) p)*X k+
        rename (chargedCollapse i j) p*(X k-X (chargedCollapse i j k)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hk _)

theorem chargedDifference_dvd_of_rename_zero {I : Type*} [DecidableEq I]
    (i j : I) (p : MvPolynomial I ℂ)
    (h : rename (chargedCollapse i j) p=0) :
    chargedDifference i j ∣ p := by
  simpa [h] using chargedDifference_dvd_sub_rename i j p

theorem chargedDifference_rename {I : Type*} [DecidableEq I]
    (i j k l : I) :
    rename (chargedCollapse i j) (chargedDifference k l) =
      chargedDifference (chargedCollapse i j k) (chargedCollapse i j l) := by
  simp [chargedDifference]

theorem chargedCollapse_distinct_pair {q : ℕ} (e f : Fin q × Fin q)
    (he : e.1<e.2) (hf : f.1<f.2) (hne : f≠e) :
    chargedCollapse e.1 e.2 f.1 ≠ chargedCollapse e.1 e.2 f.2 := by
  by_cases h1 : f.1=e.2
  · have h2 : f.2≠e.2 := by intro h; rw [h1,h] at hf; exact (lt_irrefl _ hf)
    simp only [chargedCollapse,if_pos h1,if_neg h2]
    intro h
    rw [h1,←h] at hf
    exact (not_lt_of_ge he.le) hf
  · by_cases h2 : f.2=e.2
    · simp only [chargedCollapse,if_neg h1,if_pos h2]
      intro h
      exact hne (Prod.ext h h2)
    · simp only [chargedCollapse,if_neg h1,if_neg h2]
      exact hf.ne

theorem chargedDifference_other_rename_ne_zero {q : ℕ} (e f : Fin q × Fin q)
    (he : e.1<e.2) (hf : f.1<f.2) (hne : f≠e) :
    rename (chargedCollapse e.1 e.2) (chargedDifference f.1 f.2) ≠ 0 := by
  rw [chargedDifference_rename]
  exact sub_ne_zero.mpr (fun h=>
    (chargedCollapse_distinct_pair e f he hf hne) (MvPolynomial.X_injective h.symm))

noncomputable def chargedVandermonde {q : ℕ} : MvPolynomial (Fin q) ℂ :=
  ∏ e ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun e=>e.1<e.2),
    chargedDifference e.1 e.2

theorem chargedDifferences_product_dvd {q : ℕ}
    (S : Finset (Fin q × Fin q)) (hS : ∀ e∈S,e.1<e.2)
    (p : MvPolynomial (Fin q) ℂ)
    (h : ∀ e∈S,rename (chargedCollapse e.1 e.2) p=0) :
    (∏ e∈S, chargedDifference e.1 e.2) ∣ p := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ q
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    have hS' : ∀ f∈S,f.1<f.2 := fun f hf=>hS f (Finset.mem_insert_of_mem hf)
    obtain ⟨Q,hQ⟩ := ih hS' (fun f hf=>h f (Finset.mem_insert_of_mem hf))
    have hn : rename (chargedCollapse e.1 e.2)
        (∏ f∈S,chargedDifference f.1 f.2) ≠ 0 := by
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro f hf
      exact chargedDifference_other_rename_ne_zero e f
        (hS e (Finset.mem_insert_self e S)) (hS' f hf)
        (fun hh=>he (hh ▸ hf))
    have hzero := h e (Finset.mem_insert_self e S)
    rw [hQ,map_mul] at hzero
    have hQzero := (mul_eq_zero.mp hzero).resolve_left hn
    obtain ⟨R,hR⟩ := chargedDifference_dvd_of_rename_zero e.1 e.2 Q hQzero
    refine ⟨R,?_⟩
    rw [hQ,hR,Finset.prod_insert he]
    ring

theorem chargedVandermonde_dvd_of_coincidences {q : ℕ}
    (p : MvPolynomial (Fin q) ℂ)
    (h : ∀ i j : Fin q,i<j → rename (chargedCollapse i j) p=0) :
    chargedVandermonde ∣ p := by
  classical
  unfold chargedVandermonde
  apply chargedDifferences_product_dvd
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e he
    exact h e.1 e.2 (Finset.mem_filter.mp he).2

end FQHEResearch
