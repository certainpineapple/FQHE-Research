import FQHEResearch.ChargedF05Image

/-! Symmetric factors on either block have the same value when the
two centers exchange roles. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
variable {m n : ℕ}

theorem flip_invariant (f g : V m →+* V n) (hC : ∀ z, f (C z) = g (C z))
    (hp : ∀ a, f (powers m a) = g (powers m a)) (G : V m) (hg : Sym G) : f G = g G := by
  obtain ⟨F,rfl⟩ := realizeFree_exists G hg
  clear hg
  induction F using MvPolynomial.induction_on with
  | C z => simpa [realizeFree] using hC z
  | add F G h e => simp only [map_add,h,e]
  | mul_X F i h =>
    rw [map_mul,map_mul,map_mul,h]
    simp only [realizeFree,aeval_X,hp]

theorem pin_flip (q : Chart 2 0) (G : V (n+2)) (hg : Sym G) :
    pinTwo (flip q) G = pinTwo q G := by
  apply flip_invariant _ _ _ _ G hg
  · intro z; simp [pinTwo,pin,chargedResidueHeadSpecialize_C]
  · intro a
    simp only [pinTwo,RingHom.comp_apply,flip_one,flip_zero,pin_powers,map_add]
    simp [pin,chargedResidueHeadSpecialize_C,add_left_comm]

theorem spec_flip (q : Chart 2 0) (G : V (n+4)) (hg : Sym G) :
    specTwo (flip q) G = specTwo q G := by
  apply flip_invariant _ _ _ _ G hg
  · intro z; simp [specTwo,chargedPairSpecialize_C]
  · intro a
    simp only [specTwo,RingHom.comp_apply,flip_one,flip_zero,spec_powers,map_add,
      chargedPairSpecialize_C]
    ring

theorem eval_one (H : Center 1) :
    ∃ f : Uni, ∀ q : Chart 1 0, eval q.w H = f.eval (q.w 0) := by
  induction H using MvPolynomial.induction_on with
  | C z => exact ⟨Polynomial.C z,by simp⟩
  | add H G h g =>
    obtain ⟨f,hf⟩ := h
    obtain ⟨a,ha⟩ := g
    exact ⟨f+a,fun q => by rw [map_add,hf,ha,Polynomial.eval_add]⟩
  | mul_X H i h =>
    obtain ⟨f,hf⟩ := h
    exact ⟨f*Polynomial.X,fun q => by rw [map_mul,hf,eval_X,Subsingleton.elim i 0,
      Polynomial.eval_mul,Polynomial.eval_X]⟩

end FQHEResearch.OrbitalWindow.Mark
