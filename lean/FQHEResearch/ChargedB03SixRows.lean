import FQHEResearch.ChargedB03Fusion

/-! Only labels 2–5 need to be permuted after the first pair
has been set to zero. The same prefix inequalities then bound
both ends of every short sum. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainSixDirectionPolynomials

structure Seed (F : P 5) : Prop where
  sym : ∀ σ : Equiv.Perm (Fin 6), rename σ F = F
  order : Ordered 0 1 F

variable {F : P 5}

noncomputable def entry (F : P 5) (a b x y : ℕ) := coeff (row a b x y) F

theorem Seed.permute (H : Seed F) (σ : Equiv.Perm (Fin 6)) (d e : Exp)
    (h : ∀ i, d (σ i) = e i) : coeff d F = coeff e F := by
  have he : Finsupp.mapDomain σ e = d := by
    ext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [Finsupp.mapDomain_apply σ.injective,h]
  have hc := coeff_rename_mapDomain _ σ.injective F e
  rwa [he,H.sym] at hc

theorem Seed.ab (H : Seed F) (a b x y : ℕ) :
    entry F a b x y = entry F b a x y := by
  apply H.permute (Equiv.swap 2 3)
  intro i
  fin_cases i <;> simp [row,exp6_apply,Equiv.swap_apply_def]

theorem Seed.bx (H : Seed F) (a b x y : ℕ) :
    entry F a b x y = entry F a x b y := by
  apply H.permute (Equiv.swap 3 4)
  intro i
  fin_cases i <;> simp [row,exp6_apply,Equiv.swap_apply_def]

theorem Seed.xy (H : Seed F) (a b x y : ℕ) :
    entry F a b x y = entry F a b y x := by
  apply H.permute (Equiv.swap 4 5)
  intro i
  fin_cases i <;> simp [row,exp6_apply,Equiv.swap_apply_def]

theorem Seed.cross (H : Seed F) (a b x y : ℕ) :
    entry F a b x y = entry F x y a b := by
  rw [H.bx,H.ab,H.xy,H.bx x a y b]

theorem Seed.bounds (H : Seed F) {a b x y : ℕ} (hn : entry F a b x y ≠ 0) :
    2 ≤ a ∧ 2 ≤ b ∧ 6 ≤ a+x ∧ 6 ≤ b+x ∧ 11 ≤ a+x+y ∧ 11 ≤ b+x+y := by
  have lower {u v x y} (h : entry F u v x y ≠ 0) :
      2 ≤ u ∧ 6 ≤ u+v ∧ 11 ≤ u+v+x := by
    have he := H.order (row u v x y) h
    simp [Bounds,row,exp6_apply] at he
    exact ⟨he.1,he.2.1,he.2.2.1⟩
  have hn' := hn
  rw [H.ab] at hn'
  have aux {u v} (h : entry F u v x y ≠ 0) :
      2 ≤ u ∧ 6 ≤ u+x ∧ 11 ≤ u+x+y := by
    have hu := (lower h).1
    rw [H.bx,H.xy] at h
    exact ⟨hu,(lower h).2⟩
  exact ⟨(aux hn).1,(aux hn').1,(aux hn).2.1,(aux hn').2.1,
    (aux hn).2.2,(aux hn').2.2⟩

theorem Seed.short (H : Seed F) (v x y l r : ℕ) (hr : l+r ≤ v)
    (hb : ∀ a b, a+b=v → 2 ≤ a → 2 ≤ b → 6 ≤ a+x → 6 ≤ b+x →
      11 ≤ a+x+y → 11 ≤ b+x+y → l ≤ a ∧ a ≤ l+r) :
    coeff (idx v x y) (fuse F) =
      ∑ u ∈ Finset.range (r+1), entry F (l+u) (v-(l+u)) x y := by
  let S := (Finset.range (r+1)).image (fun u => l+u)
  have hs : S ⊆ Finset.range (v+1) := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at ha ⊢
    omega
  rw [fuse_coeff,← Finset.sum_subset hs]
  · unfold S
    rw [Finset.sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)]
    rfl
  · intro a ha hn
    rw [Finset.mem_range] at ha
    by_contra hne
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := H.bounds (a:=a) (b:=v-a) (x:=x) (y:=y) hne
    obtain ⟨hl,hu⟩ := hb a (v-a) (by omega) h1 h2 h3 h4 h5 h6
    exact hn (Finset.mem_image.mpr ⟨a-l,Finset.mem_range.mpr (by omega),by omega⟩)

end FQHEResearch.SingleHole.Six
