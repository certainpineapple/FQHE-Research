import FQHEResearch.ChargedB04OneHigh

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

abbrev Third (m : ℕ) := Fin (m+5)

noncomputable def occupation (m : ℕ) (j : Third m) :=
  chargedQPGroupOccupiedLabels (2*m+1) (m+1) 0 (chargedQPPairBaseEquiv m) 1 (m+5) (fun _=>j)

noncomputable def tensor (m : ℕ) (j : Third m) :=
  chargedQPWedgeTensor (chargedQPOccupiedMatrix (occupation m j))

noncomputable def orbital (s m : ℕ) (U V W : Label m → ℂ[X]) (j : Third m) : State m :=
  actualProjection s m U V W (tensor m j)

theorem tensor_single (m : ℕ) (S : Index m) :
    chargedB02QPMixedTensors m 1 (m+5) S = tensor m (chargedB02HighTuple S 0) := by
  have ht : chargedB02HighTuple S = fun _=>chargedB02HighTuple S 0 := by
    funext i
    exact congrArg _ (Fin.ext (by simp) : i=0)
  rw [chargedB02QPMixedTensors,ht]
  rfl

theorem project_sum (s m : ℕ) (U V W : Label m → ℂ[X]) (f : Index m→ℂ) :
    project s m U V W f =
      ∑ S, f S • orbital s m U V W (chargedB02HighTuple S 0) := by
  change (∑ S, MvPolynomial.C (f S)*
    actualProjection s m U V W (chargedB02QPMixedTensors m 1 (m+5) S)) = _
  apply Finset.sum_congr rfl
  intro S _
  rw [tensor_single,orbital,MvPolynomial.smul_eq_C_mul]

theorem orbital_ne (s m : ℕ) (hs : 1≤s)
    (U V W : Label m → ℂ[X]) (hUV : PhysicalRows (s*slots m) m U V W)
    (j : Third m) : orbital s m U V W j ≠ 0 := by
  classical
  let S : Index m := ⟨{j},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp⟩⟩
  have he : chargedB02HighTuple S 0 = j := by
    have h : chargedB02HighTuple S 0 ∈ Finset.univ.image (chargedB02HighTuple S) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [chargedB02HighTuple_image] at h
    exact Finset.mem_singleton.mp h
  let f : Index m → ℂ := fun T=>if T=S then 1 else 0
  have hf : f ≠ 0 := fun h=>by simpa [f] using congrFun h S
  have h := nonzero s m hs U V W hUV f hf
  rw [project_sum] at h
  simpa [f,he] using h

noncomputable def highRow (m : ℕ) (A B : Third m → ℂ[X]) (j : Third m) : Row :=
  (A j,B j,X^j.val)

theorem occupied_frame (P m : ℕ) (A B : Third m → ℂ[X]) (j : Third m) :
    (fun i=>(chargedQPLabelA (m+2) (m+5) (P:ℂ) A (occupation m j i),
      chargedQPLabelB (m+2) (m+5) B (occupation m j i),
      chargedQPLabelC (m+2) (m+5) (occupation m j i))) =
      frame P m (highRow m A B j) := by
  funext i
  obtain ⟨t,rfl⟩ := (order m).symm.surjective i
  cases t with
  | inl r =>
    have hr : occupation m j ((order m).symm (.inl r))=Sum.inl r :=
      chargedQPGroupOccupiedLabels_low _ _ _ _ 1 _ _ _
    rw [hr,frame,Equiv.apply_symm_apply]
    rfl
  | inr r =>
    have hr : occupation m j ((order m).symm (.inr r))=Sum.inr j :=
      chargedQPGroupOccupiedLabels_high _ _ _ _ 1 _ _ _
    rw [hr,frame,Equiv.apply_symm_apply]
    rfl

noncomputable def scale (s m : ℕ) : ℂ :=
  (chargedQPQuadraticDen (s*slots m+m))^(slots m+1)

theorem scale_ne (s m : ℕ) : scale s m ≠ 0 :=
  pow_ne_zero _ (chargedQPQuadraticDen_ne _)

/-- Match each actual sphere integral to the alternating differential
determinant. Validity of the high row comes from the physical flux bound. -/
theorem orbital_wave (s m : ℕ) (U V W : Label m → ℂ[X])
    (hUV : PhysicalRows (s*slots m) m U V W) :
    ∃ d : Third m → Row, ∀ j,
      Valid (s*slots m) m (d j) ∧ (d j).2.2 = X^j.val ∧
      scale s m • orbital s m U V W j = wave s m (d j) := by
  let P := s*slots m
  obtain ⟨hb,Ahi,Bhi,hr⟩ := hUV
  let A := chargedQPLabelA (m+2) (m+5) (P:ℂ) Ahi
  let B := chargedQPLabelB (m+2) (m+5) Bhi
  let C₀ := chargedQPLabelC (m+2) (m+5)
  have hrow (r : Label m) (k : ℕ) (hk : k≤P) :
      (chargedQPRowAction (A r) (B r) (C₀ r) (X^k)).natDegree≤P+m := by
    dsimp only [A,B,C₀,P]
    rw [←(hr r).1,←(hr r).2.1,←(hr r).2.2]
    exact chargedQPSecondPhysicalRow_degree P m k (U r) (V r) (W r) hk
      (hb r).1 (hb r).2.1 (hb r).2.2
  have hW (r : Label m) (k : ℕ) (j : Fin (P+m+1)) (hk : k≤P) :
      chargedQPQuadraticDen (P+m)*chargedQPPhysicalLabelCoeff (P+m) U V W r k j=
        (chargedQPRowAction (A r) (B r) (C₀ r) (X^k)).coeff j.val := by
    dsimp only [A,B,C₀,P]
    rw [←(hr r).1,←(hr r).2.1,←(hr r).2.2]
    exact chargedQPPhysicalLabelCoeff_scaled P m U V W hb r k hk j
  refine ⟨highRow m Ahi Bhi,fun j=>⟨hrow (.inr j),rfl,?_⟩⟩
  rw [orbital,actualProjection_eq s m U V W hb,MvPolynomial.smul_eq_C_mul,scale,
    chargedPowerPhysicalTensorPolynomial_scaled (power:=s) A B C₀ (tensor m j)
      (List.finRange (slots m+1)) (List.nodup_finRange _) (by simp) le_rfl hrow _ _ hW,
    tensor,projected_alt]
  exact congrArg (fun D=>alt D (chargedVandermonde^s)) (occupied_frame P m Ahi Bhi j)

end FQHEResearch.SingleQP
