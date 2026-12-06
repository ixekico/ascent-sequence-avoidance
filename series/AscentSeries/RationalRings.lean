import AscentSeries.SingleSeries
namespace AscentAvoidance.Records
open Finset
open scoped Matrix
noncomputable section

/-- Fractions of elements of P with a denominator invertible in the ambient
ring. For polynomial power series these are the rational germs at zero. -/
def fractions {R : Type*} [CommRing R] (P : Subring R) : Subring R where
  carrier := {x | ∃ a∈P, ∃ b∈P, IsUnit b ∧ x*b=a}
  zero_mem' := ⟨0,P.zero_mem,1,P.one_mem,isUnit_one,by simp⟩
  one_mem' := ⟨1,P.one_mem,1,P.one_mem,isUnit_one,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,b,hb,ub,ea⟩ ⟨c,hc,d,hd,ud,ec⟩
    exact ⟨a*d+c*b,P.add_mem (P.mul_mem ha hd) (P.mul_mem hc hb),b*d,P.mul_mem hb hd,ub.mul ud,
      by linear_combination d*ea+b*ec⟩
  mul_mem' := by
    rintro x y ⟨a,ha,b,hb,ub,ea⟩ ⟨c,hc,d,hd,ud,ec⟩
    exact ⟨a*c,P.mul_mem ha hc,b*d,P.mul_mem hb hd,ub.mul ud,
      by rw [← ea,← ec]; ring⟩
  neg_mem' := by
    rintro x ⟨a,ha,b,hb,ub,ea⟩; exact ⟨-a,P.neg_mem ha,b,hb,ub,by rw [neg_mul,ea]⟩

def inverseClosed {R : Type*} [CommRing R] (S : Subring R) :=
  ∀ a b : R, a∈S → a*b=1 → b∈S

theorem into_fractions {R : Type*} [CommRing R] (P : Subring R) : P≤fractions P :=
  fun x hx => ⟨x,hx,1,P.one_mem,isUnit_one,mul_one _⟩

theorem fractions_closed {R : Type*} [CommRing R] (P : Subring R) : inverseClosed (fractions P) := by
  rintro x y ⟨a,ha,b,hb,ub,eq⟩ h
  refine ⟨b,hb,a,ha,(eq ▸ (isUnit_of_mul_eq_one x y h).mul ub),?_⟩
  rw [← eq,mul_left_comm,← mul_assoc,h,one_mul]

theorem fractions_le {R : Type*} [CommRing R] {P S : Subring R} (incl : P≤S)
    (hc : inverseClosed S) : fractions P≤S := by
  rintro x ⟨a,ha,b,hb,ub,eq⟩
  have inv : (↑ub.unit⁻¹:R)∈S := hc b _ (incl hb) (by simp)
  have e : x=a*(↑ub.unit⁻¹:R) := by rw [← eq,mul_assoc]; simp
  rw [e]; exact S.mul_mem (incl ha) inv

theorem matrix_inverse_mem {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : Subring R) (hc : inverseClosed S) (A : Matrix ι ι R) (ha : ∀ i j, A i j∈S)
    (i j : ι) : A⁻¹ i j∈S := by
  let B : Matrix ι ι S := fun i j => ⟨A i j,ha i j⟩
  have lift : (S.subtype).mapMatrix B=A := rfl
  have hd : A.det∈S := by rw [← lift,← RingHom.map_det]; exact B.det.property
  have adj : A.adjugate i j ∈ S := by
    have e := S.subtype.map_adjugate B
    change _ = ((S.subtype).mapMatrix B).adjugate at e
    rw [lift] at e
    rw [← e]; exact (B.adjugate i j).property
  by_cases unit : IsUnit A.det
  · rw [Matrix.nonsing_inv_apply _ unit]
    exact S.mul_mem (hc _ _ hd (by simp)) adj
  · simp [Matrix.nonsing_inv_apply_not_isUnit _ unit,S.zero_mem]

def polyOne : Subring (PowerSeries ℚ) := Polynomial.coeToPowerSeries.ringHom.range
def ratOne := fractions polyOne

def bx : BiSeries := PowerSeries.X
def byZero : BiSeries := PowerSeries.C _ PowerSeries.X
def scalar (q : ℚ) : BiSeries := PowerSeries.C _ (PowerSeries.C _ q)
def generators : Set BiSeries := {v | v=bx ∨ v=byZero ∨ ∃ q,v=scalar q}
def polyTwo := Subring.closure generators
def ratTwo := fractions polyTwo

theorem rat_x : bx∈ratTwo := into_fractions _ (Subring.subset_closure (show bx∈generators from .inl rfl))
theorem rat_y : byZero∈ratTwo := into_fractions _ (Subring.subset_closure (show byZero∈generators from .inr (.inl rfl)))
theorem rat_scalar (q : ℚ) : scalar q∈ratTwo :=
  into_fractions _ (Subring.subset_closure (show scalar q∈generators from .inr (.inr ⟨q,rfl⟩)))

theorem inverse_column_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι BiSeries) (d : ι→BiSeries) (hm : ∀ i j, M i j∈ratTwo) (hd : ∀ i,d i∈ratTwo) (i : ι) :
    ((1-M)⁻¹ *ᵥ d) i∈ratTwo := by
  apply ratTwo.sum_mem; intro j _
  apply ratTwo.mul_mem _ (hd j)
  apply matrix_inverse_mem _ (fractions_closed _) (1-M) _ i j
  intro u v
  apply ratTwo.sub_mem _ (hm u v)
  by_cases h : u=v <;> simp [Matrix.one_apply,h,ratTwo.zero_mem,ratTwo.one_mem]

end
end AscentAvoidance.Records
