import FQHEResearch.ChargedC01Residue

/-! Matrix evaluation of (B.45). All marked columns are diagonal,
so their top mixed jet leaves only an ordinary minor at parameter zero. -/

open Polynomial Matrix
namespace FQHEResearch.ChargedC01
open JainA05LocalRows JainA05RowProducts
noncomputable section

variable {q r b p : ℕ} {t : Args r} {S : Finset ℂ}

def ordinaryMap (S : Finset ℂ) (d : Row) : ℂ[X] →ₗ[ℂ] Row where
  toFun f := times (chargedCenterProduct S) f d
  map_add' a b := by
    apply Prod.ext <;> simp only [times,LinearMap.coe_mk,AddHom.coe_mk,
      JainA05RowProducts.leftMul,JainA05RowProducts.rightMul,
      Prod.fst_add,Prod.snd_add,derivative_add] <;> ring
  map_smul' c a := by
    apply Prod.ext <;> simp only [times,LinearMap.coe_mk,AddHom.coe_mk,
      JainA05RowProducts.leftMul,JainA05RowProducts.rightMul,Prod.smul_fst,Prod.smul_snd,
      RingHom.id_apply,smul_eq_C_mul,derivative_C_mul] <;> ring

abbrev Read (b : ℕ) := Fin b → Row →ₗ[ℂ] ℂ

def lowerBlock (p : ℕ) (S : Finset ℂ) (t u : Args r) (Y : Fin b → Row) (l : Read b) :=
  Matrix.of fun i j => l j (cleared p S t u none (Y i))

theorem lower_reg (p : ℕ) (S : Finset ℂ) (t : Args r) (Y : Fin b → Row) (l : Read b) :
    Regular (fun u => (lowerBlock p S t u Y l).det) := by
  have h (i j : Fin b) : Regular (fun u => lowerBlock p S t u Y l i j) :=
    ((regular_insertions p t none).map (ordinaryMap S (Y i))).regular (l j)
  simp only [Matrix.det_apply']
  have hs (s : Finset (Equiv.Perm (Fin b))) : Regular (fun u =>
      ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, lowerBlock p S t u Y l (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using reg_const (r:=r) 0
    | @insert σ s hσ ih =>
      simp only [Finset.sum_insert hσ]
      exact ((reg_const _).mul (reg_prod _ (fun i u => lowerBlock p S t u Y l (σ i) i)
        (fun i _ => h _ _))).add ih
  exact hs _

abbrev Frame (q r b : ℕ) := Fin (q+1) ≃ Fin r ⊕ Fin b

def marks (e : Frame q r b) : Marks q r := Sum.elim some (fun _ => none) ∘ e

def dataRows (e : Frame q r b) (Y : Fin b → Row) : Fin (q+1) → Row :=
  Sum.elim (fun _ => 0) Y ∘ e

def columns (e : Frame q r b) (t : Args r) (l : Read b) : Read (q+1) :=
  Sum.elim (fun i => residue (t i)) l ∘ e

def filled (p : ℕ) (S : Finset ℂ) (t u : Args r) (e : Frame q r b) (Y : Fin b → Row)
    (a : Fin (q+1)) := cleared p S t u (marks e a) (dataRows e Y a)

theorem marks_distinct (e : Frame q r b) : Distinct (marks e) := by
  intro i a b ha hb
  apply e.injective
  simp only [marks,Function.comp_apply] at ha hb
  cases h : e a <;> cases k : e b <;> simp [h,k] at ha hb ⊢
  exact ha.trans hb.symm

theorem marked_matrix (p : ℕ) (ht : Function.Injective t) (hs : ∀ i, t i ∈ S)
    (e : Frame q r b) (Y : Fin b → Row) (l : Read b) (u : Args r) :
    (Matrix.of fun a j => columns e t l j (filled p S t u e Y a)).det =
      (∏ i, u i) * (∏ i, residueFactor p S t u i) * (lowerBlock p S t u Y l).det := by
  classical
  let A := Matrix.of fun a j => columns e t l j (filled p S t u e Y a)
  let B := Matrix.of fun (i : Fin r) (j : Fin b) => l j (cleared p S t u (some i) 0)
  have he : A.submatrix e.symm e.symm =
      fromBlocks (diagonal (fun i => u i * residueFactor p S t u i)) B 0 (lowerBlock p S t u Y l) := by
    ext a j
    rcases a with i|i <;> rcases j with j|j <;>
      simp [A,B,columns,filled,marks,dataRows,lowerBlock,diagonal_apply]
    · split
      next hij => subst j; exact residue_mark _ _ _ _ _ _
      next hij => exact residue_away _ _ (Finset.mem_erase.mpr ⟨ht.ne (Ne.symm hij),hs j⟩) _
    · exact residue_away _ _ (hs j) _
  change A.det = _
  rw [← det_submatrix_equiv_self e.symm A,he,det_fromBlocks_zero₂₁,det_diagonal,
    Finset.prod_mul_distrib]

end
end FQHEResearch.ChargedC01
