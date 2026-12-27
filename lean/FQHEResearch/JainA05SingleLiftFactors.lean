import FQHEResearch.JainA05SingleLiftZero

/-! The one-pair chart inherits singleton symmetry. Merging any two
of those singletons factors through the two-pair chart. -/

open MvPolynomial
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02GroupingShiftBridge JainA02CompactEq14
open JainA02Eq14Symmetry JainA02FiveShiftFactors
open JainA05FiveChart JainA05PairResidual JainA05LocalKernel

abbrev Index := Fin 1 ⊕ Fin 3
abbrev Chart := RPoly 1 3

variable {Q : P 4}

def permTail (τ : Equiv.Perm (Fin 3)) : Fin 5 → Fin 5 :=
  Fin.cons 0 (Fin.cons 1 (fun i => (τ i).succ.succ))

private theorem permTail_inv (τ : Equiv.Perm (Fin 3)) (i : Fin 5) :
    permTail τ.symm (permTail τ i) = i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rfl
  · rfl
  · simp [permTail]

def tailPerm (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 5) :=
  ⟨permTail τ,permTail τ.symm,permTail_inv τ,permTail_inv τ.symm⟩

theorem single_tail (i : Fin 3) : single i.succ.succ = .inr i := by fin_cases i <;> rfl

theorem single_sym (hQ : Residual Q) (σ : Equiv.Perm (Fin 3)) :
    rename (Sum.map id σ) (rename single Q) = rename single Q := by
  have he : (Sum.map id σ) ∘ single = single ∘ (tailPerm σ) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rfl
    · rfl
    · change (Sum.map id σ) (single k.succ.succ) = single (permTail σ k.succ.succ)
      simp [single_tail,permTail]
  rw [rename_rename,he,← rename_rename,hQ.sym]

def SingletonSym (F : Chart) : Prop :=
  ∀ σ : Equiv.Perm (Fin 3), rename (Sum.map id σ) F = F

theorem single_merge (hQ : Residual Q) (hz : rename double Q = 0)
    (i j : Fin 3) (hij : i ≠ j) :
    rename (collapseAny (Sum.inr i) (Sum.inr j)) (rename single Q) = 0 := by
  obtain ⟨σ,h₀,h₁⟩ := send_two (show (0 : Fin 3) ≠ 1 by decide) hij
  let g : Index → Index := collapseAny (Sum.inr i) (Sum.inr j)
  let d := Sum.elim ![Sum.inl (0 : Fin 1),Sum.inr i] (fun _ : Fin 1 => g (.inr (σ 2)))
  have he : (g ∘ Sum.map id σ) ∘ single = d ∘ double := by
    have hi : g (.inr i) = .inr i := by simp [g,collapseAny,hij]
    have hj : g (.inr j) = .inr i := by simp [g,collapseAny]
    have ha : g (.inl 0) = .inl 0 := rfl
    funext a
    fin_cases a <;> simp [single,double,d,h₀,h₁,hi,hj,ha]
  rw [← single_sym hQ σ,rename_rename,rename_rename]
  change rename ((g ∘ Sum.map id σ) ∘ single) Q = 0
  rw [he,← rename_rename,hz,map_zero]

theorem single_factorization (hQ : Residual Q) (hz : rename double Q = 0) :
    ∃ T : Chart, rename single Q = Eq14GroupedFactor 1 3 * T ∧ SingletonSym T := by
  by_cases hm : rename single Q = 0
  · exact ⟨0,by rw [hm,mul_zero],fun _ => map_zero _⟩
  have hsym (a b : Fin 3) :
      rename (Equiv.swap (Sum.inr a) (Sum.inr b)) (rename single Q) = rename single Q := by
    have he : (Equiv.swap (Sum.inr a) (Sum.inr b) : Index → Index) =
        Sum.map id (Equiv.swap a b) := by
      funext i
      rcases i with i|i <;> simp [Equiv.swap_apply_def]
      split_ifs <;> rfl
    rw [he,single_sym hQ]
  obtain ⟨T,hT⟩ := paired_dvd single_paired hQ (single_merge hQ hz) hsym
  refine ⟨T,hT,fun σ => ?_⟩
  have hn : Eq14GroupedFactor 1 3 ≠ 0 := fun h => hm (by rw [hT,h,zero_mul])
  have he := single_sym hQ σ
  rw [hT,map_mul,Eq14_singleton_sym] at he
  exact mul_left_cancel₀ hn he

end FQHEResearch.JainA05SingleLift
