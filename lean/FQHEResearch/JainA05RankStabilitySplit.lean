import FQHEResearch.JainA05RankStabilitySlices
import FQHEResearch.JainA05Closure

/-! Paper I, §§9 and 11. Differential sweeps factor on separated
inputs for an arbitrary choice of the internal particles. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA05RowPermutation JainA02OperatorDeterminant
open JainA02RelativeIdeal

variable {q r N : ℕ}

abbrev Split (N q r : ℕ) := Fin (N+1) ≃ Fin (q+1) ⊕ Fin (r+1)

def outIdx (e : Split N q r) (i : Fin (q+1)) := e.symm (Sum.inl i)
def inIdx (e : Split N q r) (i : Fin (r+1)) := e.symm (Sum.inr i)

theorem inIdx_inj (e : Split N q r) : Function.Injective (inIdx e) :=
  e.symm.injective.comp Sum.inr_injective

theorem outIdx_inj (e : Split N q r) : Function.Injective (outIdx e) :=
  e.symm.injective.comp Sum.inl_injective

theorem idx_ne (e : Split N q r) (i j) : outIdx e i ≠ inIdx e j := by
  simp [outIdx, inIdx]

theorem partial_inject {f : Fin (r+1) → Fin (N+1)} (hf : Function.Injective f)
    (i : Fin (r+1)) (g : P r) :
    chargedPartial (f i) (rename f g) = rename f (chargedPartial i g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [chargedPartial_C]
  | add g h hg hh => simp [chargedPartial_add, hg, hh]
  | mul_X g j hg =>
    simp only [map_mul, rename_X, chargedPartial_mul, chargedPartial_X, hg, map_add, hf.eq_iff]
    split <;> simp

theorem partial_other (f : Fin (r+1) → Fin (N+1)) (i : Fin (N+1))
    (hi : ∀ j, f j ≠ i) (g : P r) : chargedPartial i (rename f g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [chargedPartial_C]
  | add g h hg hh => simp [chargedPartial_add, hg, hh]
  | mul_X g j hg => simp [chargedPartial_mul, chargedPartial_X, hg, hi]

theorem localRow_inject {f : Fin (r+1) → Fin (N+1)} (hf : Function.Injective f)
    (i : Fin (r+1)) (R : Row) (g : P r) :
    localRow R (f i) (rename f g) = rename f (localRow R i g) := by
  have he (p : Polynomial ℂ) : rename f (chargedLiftRow i p) = chargedLiftRow (f i) p := by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => rw [chargedLiftRow_add, map_add, hp, hr, chargedLiftRow_add]
    | monomial n c => simp [chargedLiftRow, Polynomial.eval₂_monomial]
  simp only [localRow_apply, chargedRowAt, partial_inject hf, map_add, map_mul, he]

theorem sweep_inject {f : Fin (r+1) → Fin (N+1)} (hf : Function.Injective f)
    (R : Fin (N+1) → Row) (l : List (Fin (r+1))) (g : P r) (h : P N)
    (hh : ∀ i, chargedPartial (f i) h = 0) :
    sweep (fun i => localRow (R i) i) (l.map f) (h * rename f g) =
      h * rename f (sweep (fun i => localRow (R (f i)) i) l g) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, sweep, ih, sweep, ← localRow_inject hf]
    exact chargedRowAt_mul_independent _ _ _ _ _ (hh i)

theorem split_list (e : Split N q r) :
    ((List.finRange (q+1)).map (outIdx e) ++ (List.finRange (r+1)).map (inIdx e)).Perm
      (List.finRange (N+1)) := by
  have hq := (List.nodup_finRange (q+1)).map (outIdx_inj e)
  have hr := (List.nodup_finRange (r+1)).map (inIdx_inj e)
  have hd : List.Disjoint ((List.finRange (q+1)).map (outIdx e))
      ((List.finRange (r+1)).map (inIdx e)) := by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hy
    exact idx_ne e i j hj.symm
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hq,hr,hd⟩)
    (List.nodup_finRange _)).mpr
  intro i
  obtain ⟨b,rfl⟩ := e.symm.surjective i
  cases b <;> simp [outIdx,inIdx]

theorem sweep_split (e : Split N q r) (R : Fin (N+1) → Row) (F : P q) (G : P r) :
    sweepRows (rename (outIdx e) F * rename (inIdx e) G) R =
      rename (outIdx e) (sweepRows F (R ∘ outIdx e)) *
      rename (inIdx e) (sweepRows G (R ∘ inIdx e)) := by
  have h (l m : List (Fin (N+1))) (H : P N) :
      sweep (fun i => localRow (R i) i) (l++m) H =
        sweep (fun i => localRow (R i) i) l (sweep (fun i => localRow (R i) i) m H) := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.cons_append, sweep, ih, sweep]
  rw [sweepRows_apply, sweep_perm R (split_list e).symm, h,
    sweep_inject (inIdx_inj e) R _ _ _ (fun i => partial_other _ _ (fun j => idx_ne e j i) _),
    mul_comm, sweep_inject (outIdx_inj e) R _ _ _ (fun i =>
      partial_other _ _ (fun j => (idx_ne e i j).symm) _), mul_comm]
  rfl

end FQHEResearch.JainA05RankStability.Exterior
