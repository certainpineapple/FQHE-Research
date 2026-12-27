import FQHEResearch.JainA08RootLabel
import FQHEResearch.JainA08GraphSqueezing

/-! Paper I, §24. A coefficient on a simultaneous lower face of all
prefix inequalities is multiplicative, including when its value is zero. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08Squeeze
open FQHEResearch.JainA08Support
open FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA08Singlets

variable {m N n : ℕ}

theorem prefix_next (a : Fin m → ℕ) (k : ℕ) (hk : k < m) :
    prefixSum a (k+1) = prefixSum a k + a ⟨k,hk⟩ := by
  have he : (∑ i : Fin m, if i = ⟨k,hk⟩ then a i else 0) = a ⟨k,hk⟩ := by simp
  unfold prefixSum
  rw [← he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [show i = (⟨k,hk⟩ : Fin m) ↔ i.val = k from Fin.ext_iff]
  split_ifs <;> omega

def PrefixLower (d : Fin m →₀ ℕ) (f : MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ t, coeff t f ≠ 0 → ∀ k : ℕ, k ≤ m → prefixSum d k ≤ prefixSum t k

theorem supported_lower {hN : m = 2*n} {p : ℕ} {f : MvPolynomial (Fin m) ℂ}
    (hs : Supported p (indexedRoot hN p) f) : PrefixLower (rootLabel hN p) f := by
  intro d hd k hk
  rcases hk.eq_or_lt with rfl | hk
  · obtain ⟨σ,_,hp⟩ := hs d hd
    have he := hp.dominates.1
    rw [prefix_total, prefix_total] at he
    simp only [Function.comp_apply, Equiv.sum_comp σ d] at he
    rw [prefix_total, prefix_total, he]
    exact le_rfl
  · let b : Fin m := ⟨k,hk⟩
    have he := allowed_subset (hs d hd) (Finset.Iio b)
    rw [Fin.card_Iio, ← prefixSum_eq_Iio] at he
    exact he

theorem residual_supported (hN : N+1 = 2*n) (hn : 2 ≤ n) (i : Layers n) :
    Supported 1 (indexedRoot hN 1) (residual hN i) := by
  have hs := ((squeezed_iff _ _).mp (graph_squeezed hN hn 1 le_rfl i)).1.2
  simpa only [graph, state, Nat.sub_self, pow_zero, one_mul, residual] using hs

theorem prefix_add (a b : Fin m →₀ ℕ) (k : ℕ) :
    prefixSum (a + b : Fin m →₀ ℕ) k = prefixSum a k + prefixSum b k := by
  simp [prefixSum, ← Finset.sum_add_distrib, ite_add_ite]

variable {a b : Fin m →₀ ℕ} {f g : MvPolynomial (Fin m) ℂ}

theorem PrefixLower.mul (hf : PrefixLower a f) (hg : PrefixLower b g) :
    PrefixLower (a+b) (f*g) := by
  intro t ht k hk
  obtain ⟨d,hd,e,he,rfl⟩ := Finset.mem_add.mp (support_mul f g (mem_support_iff.mpr ht))
  rw [prefix_add, prefix_add]
  exact Nat.add_le_add (hf d (mem_support_iff.mp hd) k hk) (hg e (mem_support_iff.mp he) k hk)

theorem PrefixLower.coeff_mul (hf : PrefixLower a f) (hg : PrefixLower b g) :
    coeff (a+b) (f*g) = coeff a f * coeff b g := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_single_of_mem (a,b) (by simp) ?_
  rintro ⟨d,e⟩ hde hne
  have he : d+e = a+b := Finset.mem_antidiagonal.mp hde
  by_contra h
  have hd := left_ne_zero_of_mul h
  have he' := right_ne_zero_of_mul h
  have eq (k : ℕ) (hk : k ≤ m) : prefixSum d k = prefixSum a k := by
    have ha := hf d hd k hk
    have hb := hg e he' k hk
    have H := congrArg (fun t : Fin m →₀ ℕ => prefixSum t k) he
    dsimp only at H
    rw [prefix_add,prefix_add] at H
    omega
  have hda : d = a := by
    ext i
    have hi := eq (i.val+1) i.isLt
    rw [prefix_next d _ i.isLt,prefix_next a _ i.isLt,eq i.val i.isLt.le] at hi
    exact Nat.add_left_cancel hi
  subst d
  exact hne (Prod.ext rfl (add_left_cancel he))

end FQHEResearch.JainA08Graph
