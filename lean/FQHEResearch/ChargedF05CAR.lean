import FQHEResearch.ChargedF05Fock

/-! Exterior algebra identities for the operators of W.7. -/

noncomputable section
namespace FQHEResearch.OrbitalWindow

variable {ℓ m : ℕ}

theorem create_swap (i j : Fin ℓ) (f : State ℓ m) :
    create i (create j f) = -create j (create i f) := by
  induction m with
  | zero =>
    apply cut_ext
    intro k
    rw [map_neg,cut_create,cut_create,cut_create_vacuum,cut_create_vacuum]
    split_ifs <;> (try simp only [map_zero]) <;> abel
  | succ m ih =>
    apply cut_ext
    intro k
    rw [map_neg,cut_create,cut_create,cut_create,cut_create,map_sub,map_sub,ih]
    split_ifs <;> (try simp only [map_zero]) <;> abel

theorem number {f : State ℓ (m+1)} (hf : Skew _ f) :
    ∑ i, create i (cut i f) = ((m : ℂ) + 1) • f := by
  induction m with
  | zero =>
    apply cut_ext
    intro j
    simp only [map_sum,cut_create_vacuum,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Nat.cast_zero,zero_add,one_smul]
  | succ m ih =>
    apply cut_ext
    intro j
    have he (i : Fin ℓ) : create i (cut j (cut i f)) = -create i (cut i (cut j f)) := by
      rw [hf.2 i j,map_neg]
    simp only [map_sum,cut_create,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,
      if_true,he,map_neg,Finset.sum_neg_distrib,ih (hf.cut_mem j),map_smul,Nat.cast_succ]
    rw [sub_neg_eq_add,add_smul ((m : ℂ)+1),one_smul]
    exact add_comm _ _

end FQHEResearch.OrbitalWindow
