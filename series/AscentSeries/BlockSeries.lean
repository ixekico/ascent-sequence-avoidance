import AscentSeries.BlockCounts
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
namespace AscentAvoidance.Blocks
open scoped BigOperators
open Growth
noncomputable section

abbrev Coeff := Polynomial ℤ
abbrev BlockSeries := PowerSeries Coeff
abbrev u : Coeff := Polynomial.X
abbrev X : BlockSeries := PowerSeries.X
def B (j : ℕ) : BlockSeries := PowerSeries.mk (rowPoly j)
def du (A : BlockSeries) : BlockSeries :=
  PowerSeries.mk fun n => Polynomial.derivative (PowerSeries.coeff Coeff n A)

theorem slot_polynomial {L : ℕ} {w : List ℕ} (hlen : w.length=L) (hw : w≠[]) :
    slotWeight w = (1-u)*mass w + u*(L:Coeff)*mass w +
      (u*(1-u))*Polynomial.derivative (mass w) := by
  cases w with
  | nil => contradiction
  | cons a xs =>
    set q := rises a xs
    have hcount : q + nonrises a xs + 1 = L := by
      rw [← hlen,List.length_cons];exact congrArg (·+1) (rises_nonrises a xs)
    have cast : (q:Coeff) + (nonrises a xs : Coeff)+1=(L:Coeff) := by exact_mod_cast hcount
    have hd : u * Polynomial.derivative (u^q) = (q:Coeff)*u^q := by
      cases q with
      | zero => simp
      | succ q =>
        unfold u
        rw [Polynomial.derivative_X_pow]
        simp only [Nat.succ_sub_one,pow_succ,Nat.cast_succ,map_add,map_one,map_natCast]
        ring
    change ((q+1:ℕ):Coeff)*u^q + (nonrises a xs:Coeff)*u^(q+1) = _
    change _ = (1-u)*u^q + u*(L:Coeff)*u^q +(u*(1-u))*Polynomial.derivative (u^q)
    rw [← cast,Nat.cast_add,Nat.cast_one,pow_succ]
    linear_combination -(1-u)*hd

private theorem sum_slots {l : List (List ℕ)} {L : ℕ} (hl : ∀ w∈l, w.length=L ∧ w≠[]) :
    (l.map slotWeight).sum = (1-u)*(l.map mass).sum + u*(L:Coeff)*(l.map mass).sum +
      (u*(1-u))*Polynomial.derivative (l.map mass).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have h := hl w (by simp)
    have ih' := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons,List.sum_cons,map_add,slot_polynomial h.1 h.2,ih']
    ring

theorem row_step (j L : ℕ) :
    rowPoly (j+1) (L+1) = rowPoly (j+1) L + (1-u)*rowPoly j L +
      u*(L:Coeff)*rowPoly j L + u*(1-u)*Polynomial.derivative (rowPoly j L) := by
  rw [rowPoly_succ,sum_slots]
  · unfold rowPoly; ring
  · intro w hw
    obtain ⟨len,h⟩ := (blockWords_spec _ _ _).mp hw
    exact ⟨len,fun e => by have := h.1; simp [e] at this⟩

@[simp] theorem B_coeff (j n : ℕ) : PowerSeries.coeff Coeff n (B j)=rowPoly j n :=
  PowerSeries.coeff_mk ..

@[simp] theorem row_zero (j : ℕ) : rowPoly j 0 = 0 := by cases j <;> simp [rowPoly,blockWords]

@[simp] theorem asc_zero_run (k : ℕ) : asc (List.replicate k 0) = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [List.replicate_succ,asc]
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ,rises] using ih

theorem B_base : (1-X)*B 0=X := by
  have base (n : ℕ) : rowPoly 0 (n+1) = 1 := by
    simp only [rowPoly,blockWords,Nat.succ_ne_zero,if_false,List.map_singleton,List.sum_singleton,
      mass,asc_zero_run,pow_zero]
  rw [sub_mul,one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [X,B,PowerSeries.constantCoeff_mk]
  | succ n =>
    rw [map_sub,PowerSeries.coeff_succ_X_mul,B_coeff,B_coeff]
    cases n <;> simp [base,X,PowerSeries.coeff_X]

theorem X_deriv_coeff (A : BlockSeries) (n : ℕ) :
    PowerSeries.coeff Coeff n (X*PowerSeries.derivative Coeff A) =
    (n:Coeff)*PowerSeries.coeff Coeff n A := by
  cases n with
  | zero => simp [X]
  | succ n => simp [X,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,mul_comm]

/-- The bare-block differential identity (1), with its unit denominator cleared. -/
theorem B_step (j : ℕ) :
    (1-X)*B (j+1) = X*(PowerSeries.C Coeff (1-u)*B j +
      PowerSeries.C Coeff u*(X*PowerSeries.derivative Coeff (B j)) +
      PowerSeries.C Coeff (u*(1-u))*du (B j)) := by
  rw [sub_mul,one_mul]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [X,B,PowerSeries.constantCoeff_mk]
  | succ n =>
    simp only [LinearMap.map_sub,LinearMap.map_add,PowerSeries.coeff_succ_X_mul,B_coeff,PowerSeries.coeff_C_mul,
      X_deriv_coeff,du,PowerSeries.coeff_mk]
    rw [row_step]; ring

end
end AscentAvoidance.Blocks
