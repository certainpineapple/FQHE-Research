import FQHEResearch.ChargedB03TopDim

/-! A fixed linear readout on the original, statistics-bearing
polynomial. Division is used only on the range of multiplication. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02GroupingShiftBridge
open JainA02FiveShiftFactors JainA05PairMap JainA05LocalKernel JainA02RestrictionOrbit
open JainA02FirstPairPhysical

section
variable {I : Type} (F : MvPolynomial I ℂ)

private theorem cancel_exists (hn : F ≠ 0) :
    ∃ g : MvPolynomial I ℂ →ₗ[ℂ] MvPolynomial I ℂ, ∀ x, g (F*x) = x := by
  let f := LinearMap.mulLeft ℂ F
  have hf : Function.Injective f := fun x y h => mul_left_cancel₀ hn h
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨g,fun x => DFunLike.congr_fun hg x⟩

noncomputable def cancelFactor : MvPolynomial I ℂ →ₗ[ℂ] MvPolynomial I ℂ := by
  classical
  exact if hn : F ≠ 0 then (cancel_exists F hn).choose else 0

theorem cancel_mul (hn : F ≠ 0) (x) : cancelFactor F (F*x) = x := by
  rw [cancelFactor,dif_pos hn]
  exact (cancel_exists F hn).choose_spec x

end

noncomputable def split (n : ℕ) : Fin (2*n+1) ≃ (Fin n × Fin 2) ⊕ Fin 1 :=
  Fintype.equivOfCardEq (by simp [Nat.mul_comm])

noncomputable def pairs (n : ℕ) : Fin (2*n+1) → Fin n ⊕ Fin 1 :=
  Sum.map Prod.fst id ∘ split n

theorem paired (n : ℕ) : Paired (pairs n) := by
  let e := split n
  constructor
  · intro i
    have he : preFiber (pairs n) (Sum.inl i) =
        Finset.univ.image (fun t : Fin 2 => e.symm (Sum.inl (i,t))) := by
      ext j
      obtain ⟨x,rfl⟩ := e.symm.surjective j
      cases x with
      | inl y =>
        rcases y with ⟨u,v⟩
        simp [preFiber,pairs,e,eq_comm]
      | inr t => simp [preFiber,pairs,e]
    rw [he,Finset.card_image_of_injective _ (by
      intro x y h; simpa using h),Finset.card_univ,Fintype.card_fin]
  · intro t
    have he : preFiber (pairs n) (Sum.inr t) = {e.symm (Sum.inr t)} := by
      ext j
      obtain ⟨x,rfl⟩ := e.symm.surjective j
      cases x <;> simp [preFiber,pairs,e]
    rw [he,Finset.card_singleton]

variable {n p : ℕ}

theorem pairs_eq {Q : P (2*n)} (hQ : Residual Q)
    {f : Fin (2*n+1) → Fin n ⊕ Fin 1} (hf : Paired f) :
    rename (pairs n) Q = rename f Q := by
  apply symmetric_restriction_eq Q hQ.sym
  intro j
  simp only [Fintype.card_subtype]
  cases j with
  | inl i => exact ((paired n).center i).trans (hf.center i).symm
  | inr t => exact ((paired n).single t).trans (hf.single t).symm

noncomputable def readout (p : ℕ) (i : Fin n) : P (2*n) →ₗ[ℂ] Centers n :=
  (cancelFactor (weight i)).comp <|
    (rename (Sum.elim id (fun _ : Fin 1 => i))).toLinearMap.comp <|
      (cancelFactor (Eq14GroupedFactor n 1)).comp <|
        (rename (pairs n)).toLinearMap.comp (cancelFactor (Delta (2*n)^(p-1)))

theorem readout_eq (i : Fin n) {f Q : P (2*n)}
    (hf : f = Delta (2*n)^(p-1)*Q) {T : RPoly n 1}
    (he : rename (pairs n) Q = Eq14GroupedFactor n 1 * T)
    (hn : rename (pairs n) Q ≠ 0) {D : Centers n}
    (hd : place (fun _ => i) T = weight i * D) : readout p i f = D := by
  have hG : Eq14GroupedFactor n 1 ≠ 0 := fun hz => hn (by rw [he,hz,zero_mul])
  simp only [readout,LinearMap.comp_apply,AlgHom.toLinearMap_apply,hf,
    cancel_mul _ (pow_ne_zero _ (Delta_ne _)),he,cancel_mul _ hG]
  rw [← place,hd,cancel_mul _ (weight_ne _)]

end FQHEResearch.SingleHole
