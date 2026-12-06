import AscentSeries.Extremal
namespace AscentAvoidance.FirstRank
open Filter
noncomputable section

theorem top_coefficient (d : ℕ) : (eventualPolynomial d).coeff (poleBound d-1) =
    ((poleBound d-1).factorial : ℚ)⁻¹ := by
  have hp : 0<poleBound d := Nat.choose_pos (by omega)
  have he : (rationalNumerator d).eval 1=1 := by
    simp [rationalNumerator,Polynomial.eval_map,sharp_numerator]
  have step : poleBound d-1+1=poleBound d := by omega
  have hh := coeff_hilbert (rationalNumerator d) (poleBound d-1)
  rw [he,one_mul,step] at hh
  exact hh

theorem exact_degree (d : ℕ) :
    (eventualPolynomial d).natDegree = poleBound d-1 ∧
    (eventualPolynomial d).leadingCoeff = ((poleBound d-1).factorial : ℚ)⁻¹ := by
  have hn : (eventualPolynomial d).coeff (poleBound d-1) ≠ 0 := by
    rw [top_coefficient]
    exact inv_ne_zero (by exact_mod_cast (poleBound d-1).factorial_ne_zero)
  have hd := le_antisymm (degree_le d) (Polynomial.le_natDegree_of_ne_zero hn)
  exact ⟨hd,by rw [Polynomial.leadingCoeff,hd,top_coefficient]⟩

/-- The exact numerator, and the eventual polynomial with its degree and
leading coefficient, for the literal length/nonrise enumeration. -/
theorem exact_pole (d : ℕ) :
    ∃ P : Polynomial ℤ, P.eval 1=1 ∧
      (1-Transfer.X)^((d+2).choose 2)*sliceSeries d = embedPolynomial P ∧
      ∃ f : Polynomial ℚ, f.natDegree=(d+2).choose 2-1 ∧
        f.leadingCoeff=(((d+2).choose 2-1).factorial:ℚ)⁻¹ ∧
        ∀ᶠ n : ℕ in atTop, (sliceCount n d:ℚ)=f.eval (n:ℚ) := by
  refine ⟨polynomial d,sharp_numerator d,clears_denominator d,eventualPolynomial d,
    (exact_degree d).1,(exact_degree d).2,?_⟩
  filter_upwards [eventually_gt_atTop (rationalNumerator d).natDegree] with n hn
  exact eventual_count d n hn

end
end AscentAvoidance.FirstRank
