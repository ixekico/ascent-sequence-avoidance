import AscentSeries.CodingBound
import AscentSeries.Entropy
import Mathlib.Analysis.Asymptotics.Defs

namespace AscentAvoidance.Growth
open Real Filter Finset Asymptotics
open scoped BigOperators Topology
noncomputable section

def upperConstant : ℝ := entropyConstant + 64*log 2 + 2

theorem count_positive {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both) (n : ℕ) :
    0<count mode n := by
  apply lt_of_lt_of_le _ (both_le hm n)
  cases n with
  | zero => decide
  | succ k =>
    have h := block_lower 0 0 0 k 0 (by decide)
    simpa [Nat.add_comm] using h

theorem sharp_upper_all {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (n : ℕ) (hn : 200≤log (n:ℝ)) :
    log (count mode n : ℝ) ≤ center n + upperConstant*n := by
  classical
  cases n with
  | zero => norm_num at hn
  | succ m =>
    let N := m+1
    let B := side N
    let M := exp (center N + (entropyConstant+64*log 2)*N)
    have np : 0<N := Nat.zero_lt_succ _
    have hs := side_facts N np
    have two : (2:ℝ)^(64*N) = exp ((64*log 2)*N) := by
      rw [show (64*log 2)*(N:ℝ) = (64*N:ℕ)*log 2 by push_cast; ring,Real.exp_nat_mul]
      rw [Real.exp_log (by norm_num : (0:ℝ)<2)]
    have each (v k : ℕ) (hv : v≤N) (hk : k≤v) : ((menu N B v k).card:ℝ) ≤ M := by
      let t := (B+1)^v*(N+(v+2)^2).choose (N-v)
      have ht : 0 < t := Nat.mul_pos (pow_pos (by omega) _) (Nat.choose_pos (by omega))
      have ho : log (t:ℝ) ≤ center N + entropyConstant*N :=
        optimize N v B hv hn hs.2.1 hs.2.2.1 hs.2.2.2
      have lt' : (t:ℝ) ≤ exp (center N+entropyConstant*N) := by
        rw [← exp_le_exp,exp_log (by exact_mod_cast ht)] at ho
        exact ho
      have bound : (menu N B v k).card ≤ 2^(64*N)*t := by
        simpa [t,Nat.mul_assoc] using menu_upper N v k np hv hk
      calc
        _ ≤ (2:ℝ)^(64*N)*(t:ℝ) := by exact_mod_cast bound
        _ ≤ (2:ℝ)^(64*N)*exp (center N+entropyConstant*N) :=
          mul_le_mul_of_nonneg_left lt' (by positivity)
        _ = M := by rw [two,←exp_add]; unfold M; congr 1; ring
    have main : (count mode N : ℝ) ≤
        ∑ v ∈ range (N+1), ∑ k ∈ range (v+1), ((menu N B v k).card:ℝ) := by
      exact_mod_cast bucket_sum mode hm m
    have row (v : ℕ) (hv : v∈range (N+1)) :
        (∑ k ∈ range (v+1), ((menu N B v k).card:ℝ)) ≤ ((N:ℝ)+1)*M := by
      calc
        _ ≤ ∑ _k ∈ range (v+1), M := sum_le_sum (fun k hk =>
          each v k (Nat.lt_succ_iff.mp (mem_range.mp hv)) (Nat.lt_succ_iff.mp (mem_range.mp hk)))
        _ = ((v:ℝ)+1)*M := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast mem_range.mp hv) (exp_pos _).le
    have bound := main.trans (sum_le_sum row)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at bound
    have hg : (N:ℝ)+1 ≤ exp N := Real.add_one_le_exp _
    have upper : (count mode N : ℝ) ≤ exp (center N + upperConstant*N) := by
      calc
        _ ≤ ((N:ℝ)+1)*(((N:ℝ)+1)*M) := bound
        _ ≤ exp N*(exp N*M) := by gcongr
        _ = _ := by unfold M upperConstant; rw [← exp_add,← exp_add]; congr 1; ring
    change log (count mode N : ℝ) ≤ center N + upperConstant*(N:ℝ)
    simpa only [Real.log_exp] using
      Real.log_le_log (show (0:ℝ)<count mode N by exact_mod_cast count_positive hm N) upper

theorem eventually_large_log : ∀ᶠ n : ℕ in atTop, 200≤log (n:ℝ) := by
  filter_upwards [eventually_ge_atTop (⌈exp 200⌉₊)] with n hn
  have he : exp 200 ≤ (n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [← Real.log_exp 200]
  exact Real.log_le_log (exp_pos _) he

/-- The claimed two logarithmic terms for each of the original three
counting sequences, with an O(n) remainder as n tends to infinity. -/
theorem log_growth {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both) :
    (fun n : ℕ => log (count mode n : ℝ)-center n) =O[atTop] (fun n : ℕ => (n:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (max (6+log 18) upperConstant)
  filter_upwards [eventually_large_log] with n hn
  have low := sharp_lower_all hm n hn
  have high := sharp_upper_all hm n hn
  simp only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤n by positivity)]
  apply abs_le.mpr
  constructor
  · have hh := mul_le_mul_of_nonneg_right (le_max_left (6+log 18) upperConstant)
      (show 0≤(n:ℝ) by positivity)
    linarith
  · have hh := mul_le_mul_of_nonneg_right (le_max_right (6+log 18) upperConstant)
      (show 0≤(n:ℝ) by positivity)
    linarith

end
end AscentAvoidance.Growth
