import AscentSeries.BlockAutomaton
import AscentSeries.RationalSections
import AscentSeries.PairSeries

namespace AscentAvoidance.Records
open Finset Blocks
noncomputable section

theorem ends_rational (K : ℕ) (i : Index K) : ends K i∈ratTwo := by
  have eq : ends K i = ∑ j∈range (low i+1), (low i).choose j • bi (marked j (fun _ => true)) := by
    apply bi_ext; intro p z
    simp only [ends,atDegree,bi,PowerSeries.coeff_mk,map_sum,map_nsmul,terminal,marked,if_true]
  rw [eq]; apply ratTwo.sum_mem; intro j _
  exact ratTwo.nsmul_mem (marked_rational j 0 _ (by simp)) _

theorem matrix_rational (K : ℕ) (i u : Index K) : matrix K i u∈ratTwo := by
  let mark := fun (j q : ℕ) => decide (st u=st i-j+q ∧ low i-j≤low u)
  have eq : matrix K i u = ∑ j∈range (low i+1), (low i).choose j • bi (marked j (mark j)) := by
    apply bi_ext; intro p z
    simp only [matrix,atDegree,bi,PowerSeries.coeff_mk,map_sum,map_nsmul,move,marked,mark,decide_eq_true_eq]
  rw [eq]; apply ratTwo.sum_mem; intro j _
  apply ratTwo.nsmul_mem
  apply marked_rational j (st u+1) (mark j)
  intro n
  by_cases h : n≤st u+1
  · simp [min_eq_right h]
  · simp [mark,min_eq_left (by omega : st u+1≤n),show st u≠st i-j+(st u+1) by omega,
        show st u≠st i-j+n by omega]

/-- Every entry of the finite column in (3) is rational jointly in x and y. -/
theorem entry_rational (K s b : ℕ) : entry K s b∈ratTwo := by
  unfold entry; split
  · exact inverse_column_mem _ _ (matrix_rational K) (ends_rational K) _
  · exact ratTwo.zero_mem

private theorem polynomial_mem (p : Polynomial ℚ) : (p:PowerSeries ℚ)∈ratOne :=
  into_fractions polyOne ⟨p,rfl⟩

theorem rational_iff_polynomials (F : PowerSeries ℚ) : F∈ratOne ↔
    ∃ p q : Polynomial ℚ, q.coeff 0≠0 ∧ F*(q:PowerSeries ℚ)=(p:PowerSeries ℚ) := by
  have unit (q : Polynomial ℚ) : IsUnit (q:PowerSeries ℚ) ↔ q.coeff 0≠0 := by
    rw [PowerSeries.isUnit_iff_constantCoeff,← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe,isUnit_iff_ne_zero]
  constructor
  · rintro ⟨a,⟨p,rfl⟩,b,⟨q,rfl⟩,uq,h⟩
    exact ⟨p,q,(unit q).mp uq,h⟩
  · rintro ⟨p,q,uq,h⟩
    exact ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,(unit q).mpr uq,h⟩

theorem pair_summand_rational (s : ℕ) : pairColumn s∈ratOne := by
  have hx : (PowerSeries.X:PowerSeries ℚ)∈ratOne := by simpa using polynomial_mem Polynomial.X
  apply ratOne.mul_mem _ (ratOne.sum_mem (fun b _ => section_rational (entry_rational s s b) 0))
  apply ratOne.mul_mem (ratOne.pow_mem hx _) _
  apply fractions_closed polyOne ((1-PowerSeries.X)^(2*s+1)) _
    (ratOne.pow_mem (ratOne.sub_mem ratOne.one_mem hx) _)
  exact (PowerSeries.invOneSubPow ℚ (2*s+1)).inv_val

theorem initial_rational : PowerSeries.C (PowerSeries ℚ) initialZeros∈ratTwo := by
  let C := PowerSeries.C (PowerSeries ℚ)
  have eq : (1-byZero)*(C initialZeros)=byZero := by
    simpa [C,byZero] using congrArg C initial_zeros_identity
  have unit : IsUnit (1-byZero) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.isUnit_iff_constantCoeff]
    simp [byZero]
  have inv := fractions_closed polyTwo (1-byZero) _ (ratTwo.sub_mem ratTwo.one_mem rat_y)
    (show (1-byZero)*(↑unit.unit⁻¹:BiSeries)=1 by simp)
  have he : C initialZeros=(↑unit.unit⁻¹:BiSeries)*byZero := by
    calc
      _ = (↑unit.unit⁻¹:BiSeries)*((1-byZero)*C initialZeros) := by rw [← mul_assoc]; simp
      _ = _ := congrArg ((↑unit.unit⁻¹:BiSeries)*·) eq
  change C initialZeros∈ratTwo
  rw [he]; exact ratTwo.mul_mem inv rat_y

/-- The k-th summand in (5), including the external factor x^k. -/
theorem single_summand_rational (k : ℕ) :
    (PowerSeries.X : PowerSeries ℚ)^k * PowerSeries.mk (fun p =>
       atDegree p k (PowerSeries.C _ initialZeros * entry k 1 0)) ∈ ratOne := by
  have hx : (PowerSeries.X:PowerSeries ℚ)∈ratOne := by simpa using polynomial_mem Polynomial.X
  exact ratOne.mul_mem (ratOne.pow_mem hx _) (section_rational (ratTwo.mul_mem initial_rational (entry_rational ..)) k)

theorem pair_support (s n : ℕ) (h : n<2*s) : PowerSeries.coeff ℚ n (pairColumn s)=0 := by
  rw [pairColumn,binaryFactor,mul_assoc,PowerSeries.coeff_X_pow_mul',if_neg (Nat.not_le_of_lt h)]

theorem single_support (k n : ℕ) (h : n<k) : PowerSeries.coeff ℚ n
    ((PowerSeries.X : PowerSeries ℚ)^k * PowerSeries.mk (fun p =>
       atDegree p k (PowerSeries.C _ initialZeros * entry k 1 0)))=0 := by
  rw [PowerSeries.coeff_X_pow_mul',if_neg (Nat.not_le_of_lt h)]

end
end AscentAvoidance.Records
