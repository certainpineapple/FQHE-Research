import FQHEResearch.PairedH03Ray

/-! Recover the scalar linear relation for a pair of marked sites from
the polynomial six-site test, allowing arbitrary spectator pairings. -/

open MvPolynomial
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal JainA05PairMap JainA02GroupingShiftBridge SingleHole

variable {N k s : ℕ} {p : P N} {t : ℂ} {f : Fin (N+1) → Site k s}

theorem fuse_map {e : Sites N} (q : SingleHole.Sites k s) (he : f ∘ e = q.six) :
    ∃ ρ, TwoPairs e ρ ∧ f ∘ ρ = f := by
  let ρ := fun i => if i = e 1 then e 0 else if i = e 3 then e 2 else i
  refine ⟨ρ,?_,?_⟩
  · constructor <;> simp [ρ,e.injective.eq_iff]
  · funext i
    have h (l) : f (e l) = q.six l := congrFun he l
    by_cases hi : i = e 1
    · simp [hi,ρ,h,SingleHole.Sites.six]
    by_cases hj : i = e 3
    · simp [hj,ρ,h,SingleHole.Sites.six,e.injective.eq_iff]
    simp [ρ,hi,hj]

theorem response (hp : Contact t p) (hf : Paired f) (q : SingleHole.Sites k s)
    {z : Point k s} (hz : q.joined z) :
    ∃ a b c : ℂ, 4*(3*t-2)*a + (2-t)*b + t^2*c = 0 ∧
      ∀ x y : ℂ, (line z (q.velocity 0 1 x y) (rename f p)).coeff 18 =
        rayA x y * a + rayB x y * b + rayC x y * c := by
  obtain ⟨e,he,_⟩ := q.select hf
  obtain ⟨ρ,hρ,hfρ⟩ := fuse_map q he
  obtain ⟨a,b,c,hr,hj⟩ := hp e ρ hρ
  have hc (i) : (z ∘ f) (e i) = (z ∘ f) (e 0) := by
    change z ((f ∘ e) i) = z ((f ∘ e) 0)
    rw [he,q.six_equal hz,q.six_equal hz]
  refine ⟨eval (z ∘ f) a,eval (z ∘ f) b,eval (z ∘ f) c,?_,?_⟩
  · simpa only [row,map_zero,map_mul,map_add,eval_C] using congrArg (eval (z ∘ f)) hr
  intro x y
  let u := q.velocity 0 1 x y ∘ f
  have hu : u ∘ e = ![0,0,1,1,x,y] := by
    rw [show u ∘ e = q.velocity 0 1 x y ∘ q.six by rw [← he]; rfl]
    exact funext (q.six_velocity 1 x y)
  have hh := Polynomial.X_pow_dvd_iff.mp (ray_order (u:=u) hc hj) 18 (by decide)
  rw [map_sub,Polynomial.coeff_sub,ray_jet hc hu,← line_rename f z (q.velocity 0 1 x y),
    rename_rename,hfρ] at hh
  exact sub_eq_zero.mp hh

end FQHEResearch.PairedH03
