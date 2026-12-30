import FQHEResearch.ChargedC01Jet

/-! Calculus modulo the individual squares of the parameters. Equality
is tested by top extraction after every polynomial multiplier. -/

open Function
namespace FQHEResearch.ChargedC01

variable {r : ℕ} {i : Fin r} {f g h k : Scalar r}

structure Free (i : Fin r) (f : Scalar r) : Prop where
  reg : Regular f
  independent : ∀ u, f (update u i 0) = f u

theorem free_const (c : ℂ) : Free i (fun _ => c) := ⟨reg_const _,fun _ => rfl⟩

theorem free_arg {j : Fin r} (hj : j ≠ i) : Free i (fun u => u j) :=
  ⟨reg_arg _,fun _ => update_of_ne hj _ _⟩

theorem Free.mul (hf : Free i f) (hg : Free i g) : Free i (fun u => f u * g u) :=
  ⟨hf.reg.mul hg.reg,fun u => by rw [hf.independent,hg.independent]⟩

theorem Free.add (hf : Free i f) (hg : Free i g) : Free i (fun u => f u + g u) :=
  ⟨hf.reg.add hg.reg,fun u => by rw [hf.independent,hg.independent]⟩

theorem Free.sub (hf : Free i f) (hg : Free i g) : Free i (fun u => f u - g u) :=
  ⟨hf.reg.sub hg.reg,fun u => by rw [hf.independent,hg.independent]⟩

def Same (f g : Scalar r) : Prop :=
  ∀ w : Scalar r, Regular w → jet r (fun u => w u * f u) = jet r (fun u => w u * g u)

theorem Same.refl (f : Scalar r) : Same f f := fun _ _ => rfl

theorem Same.trans (ha : Same f g) (hb : Same g h) : Same f h :=
  fun w hw => (ha w hw).trans (hb w hw)

theorem Same.mul (ha : Same f g) (hb : Same h k) (hh : Regular h) (hg : Regular g) :
    Same (fun u => f u * h u) (fun u => g u * k u) := by
  intro w hw
  have h1 := ha _ (hw.mul hh)
  have h2 := hb _ (hw.mul hg)
  simp only [mul_assoc] at h1 h2
  simp only [mul_comm (h _) (f _),mul_comm (h _) (g _)] at h1
  exact h1.trans h2

theorem same_square (i : Fin r) (a : Scalar r) (ha : Regular a)
    (he : ∀ u, f u - g u = u i ^ 2 * a u) : Same f g := by
  intro w hw
  rw [← sub_eq_zero,← map_sub]
  have hd : (fun u => w u * f u) - (fun u => w u * g u) =
      fun u => u i ^ 2 * (w u * a u) := by
    ext u
    rw [Pi.sub_apply,← mul_sub,he,mul_left_comm]
  rw [hd,jet_square _ (hw.mul ha)]

/-- At a marked coordinate the first variation, including the derivative
in the electron variable, is independent of the corresponding parameter. -/
structure Flat (i : Fin r) (f d : Scalar r) : Prop where
  reg : Regular f
  grad : Regular d
  value : ∃ b, Free i b ∧ Same (fun u => f u + u i * d u) b

theorem Free.flat (hf : Free i f) : Flat i f (fun _ => 0) :=
  ⟨hf.reg,reg_const _,f,hf,by simp only [mul_zero,add_zero]; exact Same.refl _⟩

theorem Flat.zero (hf : Flat i f g) (hw : Free i h) :
    jet r (fun u => h u * (f u + u i * g u)) = 0 := by
  obtain ⟨b,hb,he⟩ := hf.value
  rw [he _ hw.reg]
  exact jet_missing i (hw.mul hb).reg (hw.mul hb).independent

theorem Flat.mul (ha : Flat i f g) (hb : Flat i h k) :
    Flat i (fun u => f u * h u) (fun u => g u * h u + f u * k u) := by
  refine ⟨ha.reg.mul hb.reg,(ha.grad.mul hb.reg).add (ha.reg.mul hb.grad),?_⟩
  obtain ⟨a,fa,ea⟩ := ha.value
  obtain ⟨b,fb,eb⟩ := hb.value
  refine ⟨_,fa.mul fb,Same.trans ?_ (ea.mul eb (hb.reg.add ((reg_arg i).mul hb.grad)) fa.reg)⟩
  exact same_square i _ (((reg_const (-1)).mul ha.grad).mul hb.grad) (by intro u; ring)

end FQHEResearch.ChargedC01
