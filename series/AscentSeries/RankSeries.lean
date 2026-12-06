import AscentAvoidance.HighRank
import AscentSeries.Differences
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace AscentAvoidance.Series
open HighRank
open scoped BigOperators
noncomputable section

abbrev FPS := PowerSeries ℚ
abbrev x : FPS := PowerSeries.X
def q : FPS := 1 - x
def G (s : State) : FPS := PowerSeries.mk (fun n => (continuations n s : ℚ))
def H : FPS := PowerSeries.mk (fun n => (count .high n : ℚ))
def Z (m : ℕ) := G ⟨m,none⟩
def P (m i : ℕ) := G ⟨m,some i⟩
def U (m : ℕ) := P (m+1) 0
def L (m : ℕ) := P (m+1) m
def S (m : ℕ) := ∑ i ∈ Finset.range (m+1), P (m+1) i

private theorem sum_list_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem G_step (s : State) :
    G s = 1 + x * ∑ c ∈ Finset.range (s.stock+2), G (step s c) := by
  ext n
  cases n with
  | zero => simp [G,continuations,PowerSeries.coeff_zero_X_mul]
  | succ n =>
    simp [G,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,continuations,sum_list_range]

theorem H_step : H = 1 + x * Z 0 := by
  ext n
  cases n with
  | zero => simp [H,count,enumerate,PowerSeries.coeff_zero_X_mul]
  | succ n => simp [H,Z,G,initial,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,rank_count]

private theorem sum_codes (m : ℕ) (f : ℕ → FPS) :
    ∑ i ∈ Finset.range (m+2), f i = f 0 + f 1 + ∑ r ∈ Finset.range m, f (r+2) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  ring

theorem zero_eq (m : ℕ) :
    Z m = 1+x*(Z m + P (m+1) 0 + ∑ r ∈ Finset.range m, P m r) := by
  simpa [Z,P,step,cut,sum_codes] using G_step ⟨m,none⟩

theorem positive_eq (m i : ℕ) :
    P m i = 1+x*(Z m + P m 0 + ∑ r ∈ Finset.range m,
      if r < i then P (m-1) r else P m r) := by
  rw [P, G_step, sum_codes]
  simp only [step,cut,Option.getD_some,Option.some_ne_none,if_false]
  congr 3
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r < i <;> simp [hr,P]

theorem adjacent (m i : ℕ) (hi : i < m+1) :
    P (m+1) (i+1) = q * P (m+1) i + x * P m i := by
  have eqsum :
      (∑ r ∈ Finset.range (m+1), if r < i+1 then P m r else P (m+1) r) =
      (∑ r ∈ Finset.range (m+1), if r < i then P m r else P (m+1) r) +
         (P m i - P (m+1) i) := by
    calc
      _ = ∑ r ∈ Finset.range (m+1),
          ((if r < i then P m r else P (m+1) r) +
           (if r = i then P m i-P (m+1) i else 0)) := by
          apply Finset.sum_congr rfl
          intro r _
          by_cases he : r = i
          · subst r; simp
          · have hsame : r < i+1 ↔ r < i := by omega
            simp [hsame,he]
      _ = _ := by simp [Finset.sum_add_distrib,Finset.mem_range.mpr hi]
  have h0 := positive_eq (m+1) i
  have h1 := positive_eq (m+1) (i+1)
  simp only [Nat.add_sub_cancel] at h0 h1
  rw [eqsum] at h1
  unfold q
  linear_combination h1 - h0

theorem z_to_positive (m : ℕ) : Z m = q * P m 0 + x * P (m+1) 0 := by
  have h1 := positive_eq m 0
  simp only [Nat.not_lt_zero,if_false] at h1
  unfold q
  linear_combination zero_eq m - h1

theorem base_eq (m : ℕ) :
    q^2 * U m = 1 + x^2 * U (m+1) + x * S m := by
  have h := positive_eq (m+1) 0
  simp only [Nat.not_lt_zero,if_false] at h
  rw [z_to_positive] at h
  unfold U S q at *
  linear_combination h

theorem H_boundary : q * H = 1 + x^2 * U 0 := by
  have h := zero_eq 0
  simp only [Finset.range_zero,Finset.sum_empty,add_zero] at h
  unfold U q
  linear_combination (1-x)*H_step + x*h

theorem diagonal_eq : L = diagonal q U := by
  have row (i m : ℕ) : averageRows q i U m = P (m+i+1) i := by
    induction i generalizing m with
    | zero => simp [averageRows,U]
    | succ i ih =>
      simp only [averageRows,ih]
      have h := adjacent (m+i+1) i (by omega)
      have hidx : m+1+i+1 = m+i+1+1 := by omega
      rw [hidx]
      rw [show 1-q = x by unfold q; ring]
      simpa only [Nat.add_assoc] using h.symm
  funext i
  simpa [diagonal,L] using (row i 0).symm

theorem sum_difference (m : ℕ) :
    x * (S (m+1)-S m) = U (m+1) - q * L (m+1) := by
  have hs :
      (∑ i ∈ Finset.range (m+1), P (m+2) (i+1)) =
      q * (∑ i ∈ Finset.range (m+1), P (m+2) i) + x * S m := by
    rw [S,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi => adjacent (m+1) i (by
      have := Finset.mem_range.mp hi; omega))
  have htail : S (m+1) = (∑ i ∈ Finset.range (m+1), P (m+2) i) + L (m+1) :=
    Finset.sum_range_succ _ _
  have hhead : S (m+1) = (∑ i ∈ Finset.range (m+1), P (m+2) (i+1)) + U (m+1) :=
    Finset.sum_range_succ' _ _
  unfold q at *
  linear_combination hhead + hs - (1-x)*htail

/-- V j is v_(j+1) in the paper, obtained by a finite difference at zero. -/
def V (j : ℕ) := differences j U 0

theorem first_row : (q-2*x)*V 0 = 1 + x^2 * V 1 := by
  have h := base_eq 0
  have hs : S 0 = U 0 := by simp [S,U]
  rw [hs] at h
  simp only [V,differences,delta,q] at *
  linear_combination h

theorem next_row (k : ℕ) :
    (q^(k+2)-2*x) * V (k+1) = x^2*V (k+2) + (1-q^(k+1))*V k := by
  have heq : (fun m => q^2 * delta U m) =
      (fun m => x^2 * delta U (m+1) + U (m+1) - q * L (m+1)) := by
    funext m
    simp only [delta]
    linear_combination base_eq (m+1) - base_eq m + sum_difference m
  have he := congrArg (fun f => differences k f 0) heq
  simp only [differences_sub,differences_add,differences_scale,differences_shift] at he
  have hL : differences k L 1 = q^k * V k + q^(k+1) * V (k+1) := by
    rw [differences_step k L 0, diagonal_eq, differences_diagonal,differences_diagonal]
    rfl
  change q^2 * V (k+1) = x^2 * differences (k+1) U 1 + differences k U 1 -
    q * differences k L 1 at he
  rw [differences_step (k+1) U 0,differences_step k U 0,hL] at he
  change q^2 * V (k+1) = x^2 * (V (k+1)+V (k+2)) + (V k+V (k+1)) -
    q * (q^k * V k + q^(k+1)*V (k+1)) at he
  rw [show q^(k+2) = q*q^(k+1) by rw [pow_succ]; ring]
  rw [pow_succ q k] at he ⊢
  unfold q at *
  linear_combination he

end
end AscentAvoidance.Series
