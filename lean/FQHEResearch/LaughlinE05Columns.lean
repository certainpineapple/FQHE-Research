import FQHEResearch.LaughlinE05Orbitals

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04
open MvPolynomial Finset
noncomputable section

variable {a b m r L M d S flux : ℕ}

theorem component_coeff (p : P a) (e : Sector a m L d) :
    coeff e.val (delta a ^ m * homogeneousComponent d p) =
    coeff e.val (delta a ^ m * p) := by
  rw [delta_component,coeff_homogeneousComponent,if_pos]
  rw [Finsupp.degree_eq_weight_one]
  exact (sum_exponents e.val).symm.trans e.property.2.2

theorem amplitudes_wave (hm : m+1=2*r) (q : Sym a) (e : Occupation a L S) :
    amplitudes a L S flux (wave L hm q) e =
      normFactor flux e.val * coeff e.val (delta a ^ m * q.val) := by
  rw [amplitudes_apply,wave_coeff hm q e.property.2.1]

theorem outside_degree (hm : m+1=2*r) {q : Sym a} (hq : q.val.IsHomogeneous d)
    (hs : S ≠ m*a.choose 2+d) :
    amplitudes a L S flux (wave L hm q) = 0 := by
  funext e
  rw [amplitudes_wave]
  apply mul_eq_zero_of_right
  by_contra hn
  exact hs (e.property.2.2.symm.trans ((sum_exponents e.val).trans
    (((delta_homogeneous a m).mul hq) hn)))

theorem wave_in_orbital (h : Polar a b m r L M) (ha : 0 < a) (q : Sym a) (S : ℕ) :
    amplitudes a L S (m*(a+b-1)) (wave L h.odd q) ∈ orbitalSpan a b m L M S := by
  by_cases hs : S < m*a.choose 2
  · have hz : amplitudes a L S (m*(a+b-1)) (wave L h.odd q) = 0 := by
      funext e
      rw [amplitudes_wave]
      apply mul_eq_zero_of_right
      rw [← sum_homogeneousComponent q.val,mul_sum,coeff_sum]
      refine sum_eq_zero fun d _ => ?_
      by_contra hn
      have he := ((delta_homogeneous a m).mul (homogeneousComponent_isHomogeneous d q.val)) hn
      rw [← sum_exponents,e.property.2.2] at he
      omega
    rw [hz]
    exact Submodule.zero_mem _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hs)
  rw [orbitalSpan_packets h ha]
  refine ⟨_,⟨homogeneousComponent j q.val,sym_component q j,rfl⟩,?_⟩
  funext e
  rw [amplitudes_wave]
  exact congrArg (normFactor _ e.val * ·) (component_coeff q.val e)

theorem from_column (h : Polar a b m r L M) (ha : 0 < a) (x : State a L)
    (j : ℕ) (hx : amplitudes a L (m*a.choose 2+j) (m*(a+b-1)) x ∈
        orbitalSpan a b m L M (m*a.choose 2+j)) :
    ∃ q : Sym a, q.val.IsHomogeneous j ∧
      amplitudes a L (m*a.choose 2+j) (m*(a+b-1)) (wave L h.odd q) =
        amplitudes a L (m*a.choose 2+j) (m*(a+b-1)) x := by
  rw [orbitalSpan_packets h ha] at hx
  obtain ⟨_,⟨p,hp,rfl⟩,he⟩ := hx
  refine ⟨⟨p,space_symm hp⟩,space_homogeneous hp,?_⟩
  refine Eq.trans ?_ he
  funext e
  rw [amplitudes_wave]
  rfl

end
end FQHEResearch.LaughlinE05
