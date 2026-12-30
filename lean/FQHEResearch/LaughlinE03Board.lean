import FQHEResearch.LaughlinE03Offsets

/-! A finite index set for the full cut, without any support assumption. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin

variable {s a b : ℕ} {D : Finset ℤ}

abbrev Board (s a b : ℕ) (D : Finset ℤ) :=
  Σ d : D, Orb 3 a (s+a) d.val × Orb 3 b (s+b) d.val

def place (e : Layout (s+1) a b) (x : Board s a b D) : Fin (s+1) →₀ ℕ :=
  idx (join e x.2.1.val (Laughlin.flip (3*s) x.2.2.val))

theorem place_inj (hs : s+1 = a+b) (e : Layout (s+1) a b) :
    Function.Injective (place (D := D) e) := by
  rintro ⟨d,x,y⟩ ⟨d',x',y'⟩ he
  have hh : join e x.val (Laughlin.flip (3*s) y.val) = join e x'.val (Laughlin.flip (3*s) y'.val) :=
    Finsupp.equivFunOnFinite.symm.injective he
  have hx : x.val = x'.val := by simpa using congrArg (north e) hh
  have hd : d = d' := by
    have h := x.property.2
    rw [hx, x'.property.2] at h
    exact Subtype.ext (add_left_cancel h.symm)
  subst d'
  have hy : Laughlin.flip (3*s) y.val = Laughlin.flip (3*s) y'.val := by simpa using congrArg (south e) hh
  have he' : y = y' := by
    apply Subtype.ext
    funext i
    have h := congrFun hy i
    have := y.property.1 i
    have := y'.property.1 i
    unfold Laughlin.flip at h
    omega
  rw [he', show x = x' from Subtype.ext hx]

def Covers (s a : ℕ) (D : Finset ℤ) :=
  ∀ x : Exp a, (∀ i, x i < s+a) → size x - root 3 a ∈ D

def offsets (s a : ℕ) (d : ℤ) : Finset ℤ :=
  insert d (Finset.univ.image fun x : Fin a → Fin (s+a) =>
    size (fun i => (x i).val) - root 3 a)

theorem offsets_cover (s a : ℕ) (d : ℤ) : Covers s a (offsets s a d) := by
  intro x hx
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨fun i => ⟨x i,hx i⟩,Finset.mem_univ _,rfl⟩)

theorem place_surj (hs : s+1 = a+b) (e : Layout (s+1) a b) (hD : Covers s a D)
    (q : Exp (s+1)) (hq : MvPolynomial.coeff (idx q) (Δ (s+1) ^ 3) ≠ 0)
    (hx : ∀ i, north e q i < s+a) (hy : ∀ i, s+a ≤ south e q i) :
    ∃ w : Board s a b D, place e w = idx q := by
  let d : D := ⟨size (north e q) - root 3 a,hD _ hx⟩
  let x : Orb 3 a (s+a) d.val := ⟨north e q,hx,by
    change size (north e q) = _ + (size (north e q) - _)
    omega⟩
  let y : Orb 3 b (s+b) d.val := ⟨Laughlin.flip (3*s) (south e q),fun i => by
    have hb := i.isLt
    have := hy i
    unfold Laughlin.flip
    omega, by
    change size (Laughlin.flip _ (south e q)) = _ + (size (north e q) - _)
    have := offset_eq hs e q hq
    omega⟩
  refine ⟨⟨d,x,y⟩,?_⟩
  have hp : Laughlin.flip (3*s) y.val = south e q := by
    funext i
    exact Nat.sub_sub_self ((support_info hq).1 _)
  change idx (join e (north e q) (Laughlin.flip (3*s) y.val)) = _
  rw [hp, join_parts]

end FQHEResearch.LaughlinE03