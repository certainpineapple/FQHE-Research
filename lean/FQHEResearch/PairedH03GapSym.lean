import FQHEResearch.PairedH03GapOrders

/-! Separate symmetry of the full marked product and its quotient. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge

variable {k s : ℕ} {q : Shape} {u : Fin k → Labels q} {a : Fin s → Labels q}
  {T : RPoly k s}

open JainA02Eq15Product JainA02Eq14Symmetry

def fourPerm (σ : Equiv.Perm (Fin q.A)) (τ : Equiv.Perm (Fin q.b))
    (ρ : Equiv.Perm (Fin q.l)) (π : Equiv.Perm (Fin q.v)) : Equiv.Perm (Labels q) :=
  Equiv.sumCongr (Equiv.sumCongr σ τ) (Equiv.sumCongr ρ π)

def fourSym (F : Poly (Labels q)) : Prop :=
  ∀ σ τ ρ π, rename (fourPerm (q:=q) σ τ ρ π) F = F

def between {m n : ℕ} {I : Type} (f : Fin m → I) (g : Fin n → I) (p : ℕ) : Poly I :=
  ∏ e : Fin m × Fin n, (X (g e.2)-X (f e.1))^p

def internalGap {m : ℕ} {I : Type} (f : Fin m → I) (p : ℕ) : Poly I :=
  ∏ e : CenterEdge m, (X (f e.val.2)-X (f e.val.1))^p

theorem between_perm {m n : ℕ} {I : Type} (f : Fin m → I) (g : Fin n → I)
    (p : ℕ) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    between (f ∘ σ) (g ∘ τ) p = between f g p :=
  (Equiv.prodCongr σ τ).prod_comp (fun e : Fin m × Fin n =>
    (X (g e.2) - X (f e.1) : Poly I)^p)

theorem gap_formula (q : Shape) (χ : ℕ) :
    extraFactor q χ =
      internalGap (doubleLabel (q:=q)) (2+2*χ) *
      (internalGap singleLabel 2 * (between doubleLabel singleLabel (2+χ) *
      (between emptyLabel doubleLabel 3 * (between emptyLabel singleLabel 1 *
      (between emptyLabel freeLabel 1 * between singleLabel freeLabel 1))))) := by
  simp only [extraFactor,Fintype.prod_sum_type]
  rfl

theorem gap_sym (q : Shape) (χ : ℕ) : fourSym (extraFactor q χ) := by
  intro σ τ ρ π
  let e := fourPerm (q:=q) σ τ ρ π
  have hc {m n : ℕ} (f : Fin m → Labels q) (g : Fin n → Labels q) (p : ℕ) :
      rename e (between f g p) = between (e ∘ f) (e ∘ g) p := by
    simp [between]
  have hd {m : ℕ} (f : Fin m → Labels q) (p : ℕ) (δ : Equiv.Perm (Fin m))
      (he : e ∘ f = f ∘ δ) :
      rename e (internalGap f (2*p)) = internalGap f (2*p) := by
    have h (x) : e (f x) = f (δ x) := congrFun he x
    simp only [internalGap,map_prod,map_pow,map_sub,rename_X,h]
    exact even_pair_product_permute _ _ _
  change rename e _ = _
  rw [gap_formula,show 2+2*χ = 2*(1+χ) by ring]
  simp only [map_mul,hd doubleLabel (1+χ) τ rfl,hd singleLabel 1 ρ rfl,hc,
    show e ∘ emptyLabel = emptyLabel ∘ σ from rfl,
    show e ∘ doubleLabel = doubleLabel ∘ τ from rfl,
    show e ∘ singleLabel = singleLabel ∘ ρ from rfl,
    show e ∘ freeLabel = freeLabel ∘ π from rfl,between_perm]

theorem quotient_sym {χ : ℕ} {F : Poly (Labels q)} (L : Layout q u a)
    (H : Best u a T) (R : Reduced T) (he : markValue u a T = extraFactor q χ * F) :
    fourSym F := by
  letI := poly_domain (Labels q)
  have hn : extraFactor q χ ≠ 0 := fun h => H.active (by rw [he,h,zero_mul])
  intro σ τ ρ π
  have h := L.permute R (fourPerm (q:=q) σ τ ρ π) (by
    rintro ((i|i)|(i|i)) <;> rfl)
  rw [he,map_mul,gap_sym q χ σ τ ρ π] at h
  exact mul_left_cancel₀ hn h

end FQHEResearch.PairedH03
