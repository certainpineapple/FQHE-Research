import FQHEResearch.JainElectronicFullChoice
import FQHEResearch.JainElectronicSequentialSweep

open scoped BigOperators
namespace FQHEResearch.JainElectronicEndpointContraction
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicFullChoice
open FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicSequentialSweep
open FQHEResearch.JainElectronicLocalAggregation
open FQHEResearch.JainLocalTransfer

variable {A : Type*} [Fintype A]

def snocA {n : ℕ} (a : Fin n → A) (b : A) : Fin (n+1) → A := Fin.snoc a b
@[simp] theorem snocA_castSucc {n : ℕ} (a : Fin n → A) (b : A) (i : Fin n) : snocA a b (Fin.castSucc i)=a i := by unfold snocA; simp
@[simp] theorem snocA_last {n : ℕ} (a : Fin n → A) (b : A) : snocA a b (Fin.last n)=b := by unfold snocA; simp

def lastTailEquiv (n : ℕ) : (A × (Fin n → A)) ≃ (Fin (n+1) → A) where
  toFun p := snocA p.2 p.1
  invFun a := (a (Fin.last n),fun i => a (Fin.castSucc i))
  left_inv p := by
    rcases p with ⟨b,a⟩
    apply Prod.ext
    · simp
    · funext i
      simp
  right_inv a := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro i
      simp

theorem snoc_nextCoord (x : A → ℝ) {n : ℕ} (a : Fin n → A) (b : A) (i : Fin n) :
    x (snocA a b i.succ)=nextCoord x a (x b) i := by
  unfold nextCoord
  by_cases h : i.val+1<n
  · rw [dif_pos h]
    have he : i.succ=Fin.castSucc (⟨i.val+1,h⟩ : Fin n) := Fin.ext rfl
    rw [he,snocA_castSucc]
  · rw [dif_neg h]
    have hi := i.isLt
    have he : i.succ=Fin.last n := by apply Fin.ext; simp <;> omega
    rw [he,snocA_last]

/-- One fixed terminal choice: the complete chain product is
literally a finite path with the actual right endpoint retained. -/
theorem choice_path_product (k q : ℕ) (s : Fin (k+2) → Bool)
    (a : Fin (k+1) → LocalChoice q) (b : LocalChoice q) :
    (∏ j,signedLocalWeight q (s j) (snocA a b j))*chainKernel k q (snocA a b) =
      signedLocalWeight q (s (Fin.last (k+1))) b*((q : ℝ)*coord q b)*
      pathTerm (coord q) (k+1) (fun j => signedLocalWeight q (s (Fin.castSucc j)))
        a (fun u => (q : ℝ)*u) (coord q b) := by
  rw [Fin.prod_univ_castSucc,pathTerm_product]
  unfold chainKernel
  have hz : (0 : Fin (k+2))=Fin.castSucc (0 : Fin (k+1)) := Fin.ext rfl
  rw [hz,snocA_castSucc,snocA_last]
  simp_rw [snocA_castSucc,snoc_nextCoord]
  ring

/-- Exact contraction of the FULL finite local-choice chain to
one right-endpoint sum and the sequential sweep over all previous
pairs. This matches the literal actual polynomial coefficient by
actual_coefficient_full_choice. -/
theorem full_choice_endpoint_sweep (k q : ℕ) (s : Fin (k+2) → Bool) :
    (∑ a : Fin (k+2) → LocalChoice q,
      (∏ j,signedLocalWeight q (s j) (a j))*chainKernel k q a) =
      ∑ b : LocalChoice q,
        signedLocalWeight q (s (Fin.last (k+1))) b*((q : ℝ)*coord q b)*
          indexedSweep (coord q) (k+1) (fun j => signedLocalWeight q (s (Fin.castSucc j)))
            (fun u => (q : ℝ)*u) (coord q b) := by
  classical
  rw [← (lastTailEquiv (A:=LocalChoice q) (k+1)).sum_comp,Fintype.sum_prod_type]
  simp only [lastTailEquiv,Equiv.coe_fn_mk]
  simp_rw [choice_path_product]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.mul_sum,exact_finite_sequential_sweep]

/-- Actual contraction of the right physical endpoint against an
arbitrary affine row, yielding the exact final column v=(X,X-2). -/
theorem rightEndpoint_row (q : ℕ) (hq : 0<q) (z : ℝ × ℝ) :
    (∑ b : LocalChoice q,signedLocalWeight q true b*
      ((q : ℝ)*coord q b*rowFn z (coord q b))) =
      -(q : ℝ)*(z.1*parameter (q : ℝ)+z.2*(parameter (q : ℝ)-2)) := by
  rw [signedLocalWeight_sum q true (fun u => (q : ℝ)*u*rowFn z u),localAggregate_S q hq]
  unfold rowFn parameter
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  field_simp [hqR]
  <;> ring

end FQHEResearch.JainElectronicEndpointContraction
