import AscentSeries.RationalRings
namespace AscentAvoidance.Records
open Finset
open scoped Matrix
noncomputable section

variable {ι : Type*}

def readWord (step : ι→ℕ→ι) : ι → List ℕ → ι
  | i, [] => i
  | i, a::v => readWord step (step i a) v

def weightedWords (A : ℕ) (step : ι→ℕ→ι) (finish : ι→ℚ) (i : ι) (p z : ℕ) : ℚ :=
  ∑ w∈allWords (A+1) (p+z), if w.count 0=z then finish (readWord step i w) else 0

theorem weighted_step (A : ℕ) (step : ι→ℕ→ι) (finish : ι→ℚ) (i : ι) (p z : ℕ) :
    weightedWords A step finish i p z =
    (if p=0 ∧ z=0 then finish i else 0) +
    (if z=0 then 0 else weightedWords A step finish (step i 0) p (z-1)) +
    (if p=0 then 0 else ∑ a∈range A,weightedWords A step finish (step i (a+1)) (p-1) z) := by
  by_cases empty : p=0 ∧ z=0
  · obtain ⟨rfl,rfl⟩ := empty; simp [weightedWords,allWords_zero,readWord]
  rw [if_neg empty,zero_add]
  let n := p+z-1
  have hN : p+z=n+1 := by dsimp [n]; omega
  conv_lhs => rw [weightedWords,hN,allWords_sum,sum_range_succ']
  rw [add_comm]
  congr 1
  · by_cases hz : z=0
    · simp [hz,readWord]
    · rw [if_neg hz,weightedWords,show p+(z-1)=n by omega]
      apply sum_congr rfl; intro w _
      simp only [List.count_cons_self,readWord,show w.count 0+1=z ↔ w.count 0=z-1 by omega]
  · by_cases hp : p=0
    · rw [if_pos hp]
      apply sum_eq_zero; intro a _
      apply sum_eq_zero; intro w hw
      have hl := ((mem_allWords ..).mp hw).1
      have hw' := List.count_le_length (l := w) (a := 0)
      simp [List.count_cons,show w.count 0≠z by omega]
    · rw [if_neg hp]
      apply sum_congr rfl; intro a _
      simp [weightedWords,show p-1+z=n by omega,readWord]

def origin : BiSeries →+* ℚ := (PowerSeries.constantCoeff ℚ).comp (PowerSeries.constantCoeff (PowerSeries ℚ))

theorem det_bivariate {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι BiSeries}
    (h : ∀ i j,origin (M i j)=0) : IsUnit (1-M).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.isUnit_iff_constantCoeff]
  change IsUnit (origin (1-M).det)
  rw [RingHom.map_det]
  have hz : origin.mapMatrix M=0 := by ext i j; exact h i j
  change IsUnit ((origin.mapMatrix (1-M)).det)
  rw [map_sub,map_one,hz,sub_zero,Matrix.det_one]
  exact isUnit_one

def letterMatrix [Fintype ι] [DecidableEq ι] (A : ℕ) (step : ι→ℕ→ι) : Matrix ι ι BiSeries :=
  fun i j => ∑ a∈range (A+1), if step i a=j then (if a=0 then byZero else bx) else 0

theorem letter_row [Fintype ι] [DecidableEq ι] (A : ℕ) (step : ι→ℕ→ι) (i : ι) (f : ι→BiSeries) :
    (letterMatrix A step *ᵥ f) i = byZero*f (step i 0) + bx * ∑ a∈range A,f (step i (a+1)) := by
  change (∑ j,letterMatrix A step i j*f j)=_
  simp only [letterMatrix,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true]
  rw [sum_range_succ']
  simp [mul_sum,add_comm]

theorem at_bx (F : BiSeries) (p z : ℕ) :
    atDegree p z (bx*F)=if p=0 then 0 else atDegree (p-1) z F := by
  cases p <;> simp [bx,atDegree,PowerSeries.coeff_zero_X_mul,PowerSeries.coeff_succ_X_mul]
theorem at_y (F : BiSeries) (p z : ℕ) :
    atDegree p z (byZero*F)=if z=0 then 0 else atDegree p (z-1) F := by
  cases z <;> simp [byZero,atDegree,PowerSeries.coeff_C_mul,PowerSeries.coeff_zero_X_mul,PowerSeries.coeff_succ_X_mul]
theorem at_scalar (q : ℚ) (p z : ℕ) :
    atDegree p z (scalar q)=if p=0 ∧ z=0 then q else 0 := by
  cases p <;> cases z <;> simp [scalar,atDegree,PowerSeries.coeff_C]

/-- A finite-state word language with one zero letter and A positive letters
has a bivariate rational generating function. Terminal weights may be rational. -/
theorem finite_language_rational [Fintype ι] [DecidableEq ι] (A : ℕ)
    (step : ι→ℕ→ι) (finish : ι→ℚ) (i : ι) : bi (weightedWords A step finish i) ∈ ratTwo := by
  let F := fun i => bi (weightedWords A step finish i)
  let M := letterMatrix A step
  let d := fun i => scalar (finish i)
  have eq : F=d+M *ᵥ F := by
    funext j; apply PowerSeries.ext; intro p; apply PowerSeries.ext; intro z
    change atDegree p z (bi _)=atDegree p z (scalar (finish j)+(letterMatrix A step *ᵥ F) j)
    rw [letter_row,at_bi,weighted_step]
    have add (U W : BiSeries) : atDegree p z (U+W)=atDegree p z U+atDegree p z W := by simp [atDegree]
    rw [add,add,at_scalar,at_bx,at_y,← add_assoc]
    simp [F,atDegree,bi]
  have ratM (i j) : M i j∈ratTwo := by
    apply ratTwo.sum_mem; intro a _
    split <;> first | exact ratTwo.zero_mem | split <;> first | exact rat_x | exact rat_y
  have unit : IsUnit (1-M).det := by
    apply det_bivariate
    intro i j
    simp only [M,letterMatrix,map_sum]
    apply sum_eq_zero; intro a _
    by_cases h : step i a=j
    · rw [if_pos h]; split <;> simp [bx,byZero,origin]
    · rw [if_neg h,map_zero]
  have sol : F=(1-M)⁻¹ *ᵥ d := by
    have lin : (1-M) *ᵥ F=d := by
      rw [Matrix.sub_mulVec,Matrix.one_mulVec]; exact sub_eq_iff_eq_add.mpr eq
    rw [← lin,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ unit,Matrix.one_mulVec]
  change F i∈ratTwo
  rw [sol]; exact inverse_column_mem M d ratM (fun j => rat_scalar _) i

end
end AscentAvoidance.Records
