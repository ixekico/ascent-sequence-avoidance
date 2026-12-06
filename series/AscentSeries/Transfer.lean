import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! Finite transfer matrices over formal power series. Dimensions may be
empty. Matrix entries count letters, so different letters with the same
endpoint retain their multiplicities. -/
namespace AscentAvoidance.Transfer
noncomputable section
open scoped BigOperators Matrix

abbrev R := PowerSeries ℚ
abbrev X : R := PowerSeries.X
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unit_det {A : Type*} [CommRing A] {M : Matrix ι ι (PowerSeries A)}
    (h : ∀ i j, PowerSeries.constantCoeff A (M i j) = 0) :
    IsUnit (1-M).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff,RingHom.map_det]
  have hz : (PowerSeries.constantCoeff A).mapMatrix M = 0 := by
    ext i j; exact h i j
  change IsUnit (((PowerSeries.constantCoeff A).mapMatrix (1-M)).det)
  rw [map_sub,map_one,hz,sub_zero,Matrix.det_one]
  exact isUnit_one

theorem solve {A : Type*} [CommRing A] {M : Matrix ι ι (PowerSeries A)}
    (hM : ∀ i j, PowerSeries.constantCoeff A (M i j) = 0)
    {f b : ι → PowerSeries A} (h : f = b + M *ᵥ f) : f = (1-M)⁻¹ *ᵥ b := by
  have h' : (1-M) *ᵥ f = b := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    exact sub_eq_iff_eq_add.mpr h
  rw [← h', Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (unit_det hM),Matrix.one_mulVec]

def weighted (A : Matrix ι ι ℕ) : Matrix ι ι R :=
  fun i j => X * PowerSeries.C ℚ (A i j : ℚ)

omit [Fintype ι] [DecidableEq ι] in
theorem proper_weight (A : Matrix ι ι ℕ) (i j : ι) :
    PowerSeries.constantCoeff ℚ (weighted A i j) = 0 := by simp [weighted,X]

def walks (A B : Matrix ι ι ℕ) : ℕ → ℕ → ι → ℕ
  | 0, d, _ => if d=0 then 1 else 0
  | n+1, 0, i => ∑ j, A i j * walks A B n 0 j
  | n+1, d+1, i => (∑ j, A i j * walks A B n (d+1) j) + ∑ j, B i j * walks A B n d j

def F (A B : Matrix ι ι ℕ) (d : ℕ) (i : ι) : R :=
  PowerSeries.mk (fun n => (walks A B n d i : ℚ))

omit [DecidableEq ι] in
private theorem coeff_weight_zero (A : Matrix ι ι ℕ) (v : ι → R) (i : ι) :
    PowerSeries.coeff ℚ 0 ((weighted A *ᵥ v) i) = 0 := by
  simp [Matrix.mulVec,dotProduct,weighted,mul_assoc,X,PowerSeries.coeff_zero_X_mul]

omit [DecidableEq ι] in
private theorem coeff_weight_succ (A : Matrix ι ι ℕ) (v : ι → R) (i : ι) (n : ℕ) :
    PowerSeries.coeff ℚ (n+1) ((weighted A *ᵥ v) i) =
      ∑ j, (A i j : ℚ) * PowerSeries.coeff ℚ n (v j) := by
  simp only [Matrix.mulVec,dotProduct,weighted,mul_assoc,X,map_sum,
    PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul]

omit [DecidableEq ι] in
theorem zero_series (A B : Matrix ι ι ℕ) :
    F A B 0 = (fun _ => 1) + weighted A *ᵥ F A B 0 := by
  funext i
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [Pi.add_apply,map_add,coeff_weight_zero,F,PowerSeries.coeff_mk,walks]; simp
  | succ n =>
    simp [Pi.add_apply,coeff_weight_succ,F,walks,PowerSeries.coeff_one]

omit [DecidableEq ι] in
theorem succ_series (A B : Matrix ι ι ℕ) (d : ℕ) :
    F A B (d+1) = weighted B *ᵥ F A B d + weighted A *ᵥ F A B (d+1) := by
  funext i
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [Pi.add_apply,map_add,coeff_weight_zero,F,PowerSeries.coeff_mk,walks]; simp
  | succ n => simp [Pi.add_apply,coeff_weight_succ,F,walks,add_comm]

def resolvent (A : Matrix ι ι ℕ) := (1-weighted A)⁻¹

theorem transfer (A B : Matrix ι ι ℕ) (d : ℕ) :
    F A B d = (resolvent A * (weighted B * resolvent A)^d) *ᵥ (fun _ => 1) := by
  induction d with
  | zero => simpa [resolvent] using solve (proper_weight A) (zero_series A B)
  | succ d ih =>
    rw [solve (proper_weight A) (succ_series A B d),ih]
    simp only [Matrix.mulVec_mulVec,pow_succ' _ d,resolvent,Matrix.mul_assoc]

end
end AscentAvoidance.Transfer
