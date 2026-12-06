import AscentSeries.RecurrenceGap
import Mathlib.RingTheory.PowerSeries.Derivative

namespace AscentAvoidance.Growth
open Finset Polynomial
open scoped BigOperators
noncomputable section

/-- A formal ordinary differential equation of finite order; the coefficient
of its highest derivative is nonzero. -/
def DFinite (F : PowerSeries ℝ) : Prop :=
  ∃ (J : ℕ) (p : Fin (J+1) → Polynomial ℝ), p (Fin.last J)≠0 ∧
    ∑ i, (p i : PowerSeries ℝ) *
      ((PowerSeries.derivative ℝ)^[i.val] F) = 0

def risingPolynomial (a : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | j+1 => risingPolynomial a j * (X + C ((a+j+1:ℕ):ℝ))

theorem rising_monic (a j : ℕ) : (risingPolynomial a j).Monic ∧ (risingPolynomial a j).natDegree=j := by
  induction j with
  | zero => simp [risingPolynomial]
  | succ j ih =>
    rw [risingPolynomial]
    have hm := Polynomial.monic_X_add_C ((a+j+1:ℕ):ℝ)
    exact ⟨ih.1.mul hm,by rw [natDegree_mul ih.1.ne_zero hm.ne_zero,ih.2,natDegree_X_add_C]⟩

theorem jet_coeff (F : PowerSeries ℝ) (a j n : ℕ) :
    PowerSeries.coeff ℝ (n+a) ((PowerSeries.derivative ℝ)^[j] F) =
      (risingPolynomial a j).eval (n:ℝ)*PowerSeries.coeff ℝ (n+a+j) F := by
  induction j generalizing F with
  | zero => simp [risingPolynomial]
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih,PowerSeries.coeff_derivative,risingPolynomial,
      Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    push_cast; ring

private theorem operator_coeff (p : Polynomial ℝ) (D : ℕ) (hD : p.natDegree≤D)
    (F : PowerSeries ℝ) (j n : ℕ) :
    PowerSeries.coeff ℝ (n+D) ((p : PowerSeries ℝ)*((PowerSeries.derivative ℝ)^[j] F)) =
      ∑ h∈range (D+1), p.coeff h * ((risingPolynomial (D-h) j).eval (n:ℝ) *
        PowerSeries.coeff ℝ (n+(D-h)+j) F) := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]
  calc
    _ = ∑ h∈range (D+1), p.coeff h*PowerSeries.coeff ℝ (n+D-h) ((PowerSeries.derivative ℝ)^[j] F) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro h _ hn
      have hi : D<h := by simp at hn; omega
      simp [coeff_eq_zero_of_natDegree_lt (hD.trans_lt hi)]
    _ = _ := by
      apply sum_congr rfl
      intro h hh
      have hi := mem_range.mp hh
      rw [show n+D-h=n+(D-h) by omega,jet_coeff]

/-- Coefficient extraction transforms any nontrivial polynomial ODE into
a nontrivial polynomial recurrence. The highest derivative singles out
a nonzero leading coefficient on a diagonal. -/
theorem DFinite.pRecursive {F : PowerSeries ℝ} (hf : DFinite F) :
    PRecursive (fun n => PowerSeries.coeff ℝ n F) := by
  classical
  obtain ⟨J,p,hlead,heq⟩ := hf
  let D := univ.sup (fun i => (p i).natDegree)
  have hd (i : Fin (J+1)) : (p i).natDegree≤D := le_sup (f := fun j => (p j).natDegree) (mem_univ i)
  let last := Fin.last J
  let h₀ := (p last).natDegree
  let r₀ := D-h₀+J
  let term := fun (i : Fin (J+1)) h => Polynomial.C ((p i).coeff h)*risingPolynomial (D-h) i.val
  let q := fun (r : Fin (D+J+1)) =>
    ∑ i : Fin (J+1), ∑ h∈range (D+1), if D-h+i.val=r.val then term i h else 0
  let idx : Fin (D+J+1) := ⟨r₀,by dsimp [r₀]; omega⟩
  refine ⟨D+J,q,⟨idx,?_⟩,0,?_⟩
  · have h0 := hd last
    have hmem : h₀∈range (D+1) := mem_range.mpr (by dsimp [h₀]; omega)
    have zeroLower {i : Fin (J+1)} (hi : i≠last) (h : ℕ) : (term i h).coeff J=0 := by
      rw [show (term i h).coeff J = (p i).coeff h * (risingPolynomial (D-h) i.val).coeff J from coeff_C_mul ..]
      have lt : i.val<J := by have := i.isLt; have hn : i.val≠J := fun e => hi (Fin.ext e); omega
      rw [coeff_eq_zero_of_natDegree_lt ((rising_monic ..).2.trans_lt lt),mul_zero]
    have diag : (q idx).coeff J=(p last).coeff h₀ := by
      simp only [q,finset_sum_coeff]
      rw [sum_eq_single last]
      · rw [sum_eq_single h₀]
        · rw [if_pos (show D-h₀+last.val=idx.val from rfl),coeff_C_mul]
          obtain ⟨mon,deg⟩ := rising_monic (D-h₀) J
          have ht : (risingPolynomial (D-h₀) J).coeff J=1 := by
            simpa only [deg] using mon.coeff_natDegree
          change _*(risingPolynomial (D-h₀) J).coeff J=_
          rw [ht,mul_one]
        · intro h hh ne
          have h' := mem_range.mp hh
          have hn : D-h+last.val≠idx.val := by
            change D-h+J≠D-h₀+J
            change h₀≤D at h0
            omega
          simp [hn]
        · simp [hmem]
      · intro i _ ne
        apply sum_eq_zero
        intro h _
        split <;> simp [zeroLower ne]
      · simp
    intro eq
    have nz := Polynomial.leadingCoeff_ne_zero.mpr hlead
    exact nz (show (p last).leadingCoeff=0 by rw [← Polynomial.coeff_natDegree,← diag,eq]; simp)
  · intro n _
    have ann := congrArg (PowerSeries.coeff ℝ (n+D)) heq
    simp only [map_sum,map_zero] at ann
    let value := fun r : ℕ => PowerSeries.coeff ℝ (n+r) F
    calc
      _ = ∑ r : Fin (D+J+1), ∑ i : Fin (J+1), ∑ h∈range (D+1),
            (if D-h+i.val=r.val then (term i h).eval (n:ℝ)*value r.val else 0) := by
        apply sum_congr rfl
        intro r _
        simp only [q,Polynomial.eval_finset_sum,sum_mul]
        apply sum_congr rfl; intro i _
        apply sum_congr rfl; intro h _
        split <;> simp [value]
      _ = ∑ i : Fin (J+1), ∑ h∈range (D+1), (term i h).eval (n:ℝ)*value (D-h+i.val) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        apply sum_congr rfl
        intro h _
        let v : Fin (D+J+1) := ⟨D-h+i.val,by have := i.isLt; omega⟩
        rw [sum_eq_single v]
        · simp [v]
        · intro r _ ne
          simp [show D-h+i.val≠r.val from fun e => ne (Fin.ext e.symm)]
        · simp
      _ = ∑ i : Fin (J+1), PowerSeries.coeff ℝ (n+D) ((p i : PowerSeries ℝ)*
          ((PowerSeries.derivative ℝ)^[i.val] F)) := by
        apply sum_congr rfl; intro i _
        rw [operator_coeff _ _ (hd i)]
        apply sum_congr rfl; intro h _
        simp [term,value,Nat.add_assoc,mul_assoc]
      _ = 0 := ann

theorem count_not_dfinite {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both) :
    ¬ DFinite (PowerSeries.mk (fun n => (count mode n:ℝ))) := by
  intro hf
  apply count_not_recursive hm
  simpa using hf.pRecursive

end
end AscentAvoidance.Growth
