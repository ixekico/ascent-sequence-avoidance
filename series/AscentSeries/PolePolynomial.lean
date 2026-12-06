import AscentSeries.ReducedSeries
import Mathlib.RingTheory.Polynomial.HilbertPoly
namespace AscentAvoidance.FirstRank
open Transfer
noncomputable section

def poleBound (d : ℕ) := (d+2).choose 2
def term (d : ℕ) (cs : List ℕ) : Polynomial ℤ :=
  Polynomial.X^(cs.length+1) * (1-Polynomial.X)^(poleBound d-visits initial cs)
def polynomial (d : ℕ) : Polynomial ℤ := ((roots d).map (term d)).sum

def embedPolynomial (p : Polynomial ℤ) : R :=
  ((p.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)

private theorem term_clears (d : ℕ) {cs : List ℕ} (hc : cs ∈ roots d) :
    (1-X)^poleBound d * (X * weight initial cs) = embedPolynomial (term d cs) := by
  let j := visits initial cs
  have hj : j ≤ poleBound d := root_visits d hc
  have hcan : ((1-X) : R)*(1-X)⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simp [X])
  have hi : ((1-X)*(1-X)⁻¹:R)^j=1 := by rw [hcan,one_pow]
  rw [mul_pow] at hi
  have ht : poleBound d-j+j=poleBound d := Nat.sub_add_cancel hj
  simp only [weight,embedPolynomial,term,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,Polynomial.coe_mul,
    Polynomial.coe_pow,Polynomial.coe_X,Polynomial.coe_sub,Polynomial.coe_one]
  change (1-X)^poleBound d * (X * (X^cs.length*((1-X)⁻¹)^j)) =
    X^(cs.length+1)*(1-X)^(poleBound d-j)
  conv_lhs => rw [← ht,pow_add]
  rw [pow_succ]
  linear_combination (1-X)^(poleBound d-j)*X^(cs.length+1)*hi

/-- An explicit integer numerator for every slice, using the uniform
triangular exponent proved for paths from the literal initial state. -/
theorem clears_denominator (d : ℕ) :
    (1-X)^poleBound d * sliceSeries d = embedPolynomial (polynomial d) := by
  rw [initial_expansion,← mul_assoc,← List.sum_map_mul_left]
  unfold polynomial
  have he (l : List (List ℕ)) : embedPolynomial (l.map (term d)).sum =
      (l.map (fun cs => embedPolynomial (term d cs))).sum := by
    induction l with
    | nil => simp [embedPolynomial]
    | cons a l ih => simp [embedPolynomial] at ih ⊢; exact ih
  rw [he]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cs hc
  simpa [mul_assoc] using term_clears d hc

def tight (d : ℕ) := (roots d).filter (fun cs => visits initial cs == poleBound d)

theorem numerator_at_one (d : ℕ) : (polynomial d).eval 1 = (tight d).length := by
  have go (l : List (List ℕ)) (bound : ∀ cs∈l, visits initial cs ≤ poleBound d) :
      ((l.map (term d)).sum).eval 1 =
      ((l.filter (fun cs => visits initial cs == poleBound d)).length : ℤ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := bound a (by simp)
      have ht := ih (fun cs h => bound cs (List.mem_cons_of_mem _ h))
      by_cases he : visits initial a = poleBound d
      · simp [term,he,ht,add_comm]
      · have hpos : poleBound d - visits initial a ≠ 0 := by omega
        simp [term,he,hpos,ht]
  exact go (roots d) (fun _ h => root_visits d h)

def rationalNumerator (d : ℕ) := (polynomial d).map (Int.castRingHom ℚ)
def eventualPolynomial (d : ℕ) : Polynomial ℚ := (rationalNumerator d).hilbertPoly (poleBound d)

theorem eventual_count (d n : ℕ) (hn : (rationalNumerator d).natDegree < n) :
    (sliceCount n d : ℚ) = (eventualPolynomial d).eval (n:ℚ) := by
  have hi := clears_denominator d
  have he : sliceSeries d = (rationalNumerator d : R) *
      (PowerSeries.invOneSubPow ℚ (poleBound d) : R) := by
    change (1-X)^poleBound d * sliceSeries d = (rationalNumerator d : R) at hi
    rw [← hi]
    have hunit := PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ
      0 (poleBound d)
    simp only [Nat.zero_add,PowerSeries.invOneSubPow_zero,Units.val_one] at hunit
    calc
      _ = 1 * sliceSeries d := by simp
      _ = (((1-X)^poleBound d)*(PowerSeries.invOneSubPow ℚ (poleBound d) : R))*sliceSeries d :=
        congrArg (· * sliceSeries d) hunit.symm
      _ = _ := by ring
  have h := congrArg (PowerSeries.coeff ℚ n) he
  rw [Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn] at h
  simpa only [sliceSeries,PowerSeries.coeff_mk,eventualPolynomial] using h

theorem coeff_hilbert (p : Polynomial ℚ) (k : ℕ) :
    (p.hilbertPoly (k+1)).coeff k = p.eval 1 * (k.factorial : ℚ)⁻¹ := by
  rw [Polynomial.hilbertPoly_succ,Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_smul,smul_eq_mul,Polynomial.coeff_preHilbertPoly_self,
    ← Finset.sum_mul,Polynomial.eval_eq_sum,Polynomial.sum_def,one_pow,mul_one]

theorem degree_le (d : ℕ) : (eventualPolynomial d).natDegree ≤ poleBound d-1 := by
  have hd : 0<poleBound d := Nat.choose_pos (by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [eventualPolynomial,hk,Polynomial.hilbertPoly_succ,Nat.add_sub_cancel]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_smul_le ..).trans (Polynomial.natDegree_preHilbertPoly ℚ k i).le

end
end AscentAvoidance.FirstRank
