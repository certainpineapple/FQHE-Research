import FQHEResearch.ChargedB08Mode
import Mathlib.LinearAlgebra.Span.Basic

/-! All single-particle maps are realized already at conjugate degree
at most P. Multiplication by the squared second spinor coordinate
supplies a linear factor in the input exponent, by the norm recurrence.
Interpolating separately on each angular diagonal gives matrix units. -/

namespace FQHEResearch.Promotion

variable {P m : ℕ}

noncomputable def band (P m d : ℕ) : Submodule ℂ (Row P m) :=
  Submodule.span ℂ {R | ∃ w : Mode m, w.depth ≤ d ∧ R = w.row P}

theorem mode_mem (w : Mode m) {d : ℕ} (h : w.depth ≤ d) :
    w.row P ∈ band P m d := Submodule.subset_span ⟨w,h,rfl⟩

theorem interpolate (w : Mode m) (S : Finset (Fin (P+1))) {d : ℕ}
    (hd : w.depth + S.card ≤ d) :
    (fun k j => (∏ i ∈ S, ((k.val:ℂ) - i.val)) * w.row P k j) ∈ band P m d := by
  induction S using Finset.induction_on generalizing w with
  | empty => simpa using (mode_mem (P:=P) w (d:=d) (by simpa using hd))
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_not_mem hi] at hd
    have hr := ih w.raise (by simp only [Mode.depth, Mode.raise] at *; omega)
    have hw := ih w (by omega)
    have hs := (band P m d).sub_mem
      ((band P m d).smul_mem (((P+m+w.depth:ℕ):ℂ)+2) hr)
      ((band P m d).smul_mem ((w.v:ℂ)+i.val+1) hw)
    convert hs using 1
    funext k j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_insert hi]
    rw [mul_left_comm _ _ (w.raise.row P k j),w.raise_row]
    ring

def start (k : Fin (P+1)) (j : Fin (P+m+1)) : Mode m :=
  ⟨m+k.val-j.val,j.val-k.val,j.val-(k.val+m),k.val-j.val,by omega⟩

noncomputable def unitRow (k : Fin (P+1)) (j : Fin (P+m+1)) : Row P m :=
  fun i t => if i = k ∧ t = j then 1 else 0

theorem unit_mem (k : Fin (P+1)) (j : Fin (P+m+1)) :
    unitRow k j ∈ band P m P := by
  let w := start k j
  let T := Finset.univ.filter fun i : Fin (P+1) => w.b ≤ i.val ∧ i.val+w.a ≤ P
  have hk : k ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [w,start]
    omega
  have hn : T.card ≤ P+1-w.depth := by
    rw [← Finset.card_range (P+1-w.depth)]
    apply Finset.card_le_card_of_injOn fun i => i.val-w.b
    · intro i hi
      obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range]
      unfold Mode.depth
      omega
    · intro i hi l hl he
      have hi' := (Finset.mem_filter.mp hi).2.1
      have hl' := (Finset.mem_filter.mp hl).2.1
      apply Fin.ext
      dsimp only at he
      omega
  have hh : w.depth ≤ P := by simp only [w,Mode.depth,start]; omega
  have hd := interpolate w (T.erase k) (d:=P)
    (by rw [Finset.card_erase_of_mem hk]; omega)
  let c : ℂ := (∏ i ∈ T.erase k, ((k.val:ℂ)-i.val)) * w.row P k j
  have hc : c ≠ 0 := by
    apply mul_ne_zero _ (w.ne k j (by simp only [w,start]; omega))
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    apply sub_ne_zero.mpr
    exact_mod_cast (show k.val ≠ i.val from fun he =>
      (Finset.mem_erase.mp hi).1 (Fin.ext he.symm))
  apply ((band P m P).smul_mem_iff hc).mp
  convert hd using 1
  funext i t
  simp only [unitRow,Pi.smul_apply,smul_eq_mul]
  by_cases h : t.val + w.b = w.v + i.val
  · by_cases he : i = k
    · subst i
      have ht : t = j := by apply Fin.ext; simp only [w,start] at h; omega
      subst t
      simp [c]
    · have hi : i ∈ T.erase k := by
        refine Finset.mem_erase.mpr ⟨he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
        simp only [w,start] at h ⊢
        omega
      rw [Finset.prod_eq_zero hi (by rw [sub_self]),zero_mul,if_neg (fun e => he e.1),mul_zero]
  · have he : ¬(i = k ∧ t = j) := by
      rintro ⟨rfl,rfl⟩
      simp only [w,start] at h
      omega
    rw [if_neg he,w.off i t h,mul_zero,mul_zero]

theorem band_full (P m : ℕ) : band P m P = ⊤ := by
  refine top_unique fun R _ => ?_
  have he : R = ∑ k, ∑ j, R k j • unitRow k j := by
    funext i t
    simp [Finset.sum_apply,unitRow,ite_and]
  rw [he]
  exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (unit_mem k j)

end FQHEResearch.Promotion
