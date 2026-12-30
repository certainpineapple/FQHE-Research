import FQHEResearch.ChargedC02Rows

/-! The diagonal corrections to the sample vanish upon extraction. -/

namespace FQHEResearch.ChargedC02
open ChargedC01 JainA05LocalRows JainA02RelativeIdeal
noncomputable section

variable {n p r k : ℕ} {t : Args r} {S : Finset ℂ} {x y : ℂ} {m : Marks (n+1) r}

def residue (p : ℕ) (S : Finset ℂ) (t : Args r) (m : Marks (n+1) r)
    (d : Fin (n+2) → Row) (x : ℂ) (B : Probe) (Z : Fin n → Probe) : ℂ :=
  jet r (fun u => gauge p t u Finset.univ *
    sample (fun a => cleared p S t u (m a) (d a)) (Fin.cons (valueB x) (Fin.cons B Z)))

theorem diagonal (ht : Function.Injective t) (hx : x ∈ S) (hm : Distinct m)
    (d : Fin (n+2) → Row) (Z : Fin n → Probe) :
    residue p S t m d x (jetB x) Z = 0 := by
  apply square_columns (fun u a => cleared p S t u (m a) (d a))
    (fun _ => cleared_family ..) _ (gauge_reg ..)
  intro a b hab
  simp only [Fin.cons_zero,Fin.cons_succ]
  by_cases h : x ∈ omitPoint S t (m a)
  · exact Or.inl fun _ => outside_value h _
  right
  cases ha : m a with
  | none => exact False.elim (h (ha.symm ▸ (show x ∈ omitPoint S t none from hx)))
  | some i =>
    rw [ha,omitPoint,Finset.mem_erase] at h
    have he := not_ne_iff.mp (fun hn => h ⟨hn,hx⟩)
    subst x
    exact ⟨i,fun u hu => by rw [marked_value,hu,zero_mul],
      fun u hu => outside_jet ht hx (fun hb => hab (hm i _ _ ha hb)) hu _⟩

theorem absent (hx : x ∈ S) (h : ∀ i, t i ≠ x) (a : Option (Fin r)) :
    x ∈ omitPoint S t a := by
  classical
  cases a with
  | none => exact hx
  | some j => exact Finset.mem_erase.mpr ⟨(h j).symm,hx⟩

theorem missing (hx : x ∈ S) (hy : y ∈ S) (h : (∀ i, t i ≠ x) ∨ (∀ i, t i ≠ y))
    (d : Fin (n+2) → Row) (Z : Fin n → Probe) :
    residue p S t m d x (valueB y) Z = 0 := by
  unfold residue
  refine Eq.trans (congrArg (jet r) (show _ = (0 : Scalar r) from ?_)) (map_zero _)
  funext u
  apply mul_eq_zero_of_right
  rcases h with h | h
  · apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro i
    simp only [Matrix.of_apply,Fin.cons_zero]
    exact outside_value (absent hx h _) _
  · apply Matrix.det_eq_zero_of_column_eq_zero (Fin.succ 0)
    intro i
    simp only [Matrix.of_apply,Fin.cons_succ,Fin.cons_zero]
    exact outside_value (absent hy h _) _

theorem detector {a : ℕ} (hp : 1 ≤ p) (ha : a+2 = 2*k+1)
    (hx : x ∈ S) (hy : y ∈ S) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hs : ∀ i, z i ∉ S) :
    let Z := centres (chargedPowerKappa p (a+2) (a+3)) (chargedPowerC p) z
    ∃ L : P (width k+1) →ₗ[ℂ] ℂ, ∀ {r : ℕ} (t : Args r) (m : Marks (width k+1) r)
      (d : Fin (width k+2) → Row) (f : P (width k+1)), Function.Injective t → Distinct m →
      (∀ u i, cleared p S t u (m i) (d i) ∈ chargedOriginalRowSpace a ((p*(a+2):ℕ) : ℂ)) →
      Extracts (jet r) (state p S t m d) f → L f = residue p S t m d x (valueB y) Z := by
  intro Z
  obtain ⟨L,b,c,h⟩ := sample_identity hp ha z hz
    (fun i e => hs i (e.symm ▸ hx)) (fun i e => hs i (e.symm ▸ hy))
  refine ⟨L,fun {r} t m d f ht hm hd hf => ?_⟩
  let g (v : ℂ) (B : Probe) := fun u => gauge p t u Finset.univ *
    sample (fun i => cleared p S t u (m i) (d i)) (Fin.cons (valueB v) (Fin.cons B Z))
  have he : g x (valueB y) = (fun u => L (state p S t m d u)) +
      b • g x (jetB x) + c • g y (jetB y) := by
    funext u
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,g,Z,state,map_smul,h _ (hd u)]
    ring
  change L f = jet r (g x (valueB y))
  rw [he,map_add,map_add,map_smul,map_smul,
    show jet r (g x (jetB x)) = 0 from diagonal ht hx hm d Z,
    show jet r (g y (jetB y)) = 0 from diagonal ht hy hm d Z,smul_zero,smul_zero,
    add_zero,add_zero,hf L]

end
end FQHEResearch.ChargedC02
