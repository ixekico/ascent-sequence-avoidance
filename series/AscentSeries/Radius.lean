import AscentSeries.PeakIndex
import Mathlib.Analysis.SpecificLimits.Normed

namespace AscentAvoidance.Growth
open Real Filter
open scoped Topology
noncomputable section

/-- The terms of the ordinary series stay at least one eventually at every
positive real argument. Its radius of convergence is therefore zero. -/
theorem ordinary_terms {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (r : ℝ) (hr : 0<r) : ∀ᶠ n : ℕ in atTop, 1≤(count mode n:ℝ)*r^n := by
  have ev : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_large_log, ev.eventually_ge_atTop (2*(6+log 18+2*log 4-log r+2))]
    with n hn hb
  have hp : 0<log (n:ℝ) := by linarith
  have ll := log_le_sub_one_of_pos (show 0<log (n:ℝ)/4 by positivity)
  rw [log_div hp.ne' (by norm_num)] at ll
  have low := sharp_lower_all hm n hn
  unfold center at low
  have hn' : 0≤(n:ℝ) := by positivity
  have aux (L Q B D U : ℝ) (hb : 2*(D+2*U-B+2)≤L) (hQ : Q-U≤L/4-1) :
      0≤L-2*Q-D+B := by linarith
  have h := aux _ _ _ _ _ hb ll
  have hc : 0<(count mode n:ℝ) := by exact_mod_cast count_positive hm n
  apply (log_le_log_iff zero_lt_one (mul_pos hc (pow_pos hr _))).mp
  rw [log_one,log_mul hc.ne' (pow_ne_zero _ hr.ne'),log_pow]
  nlinarith only [low,mul_nonneg hn' h]

theorem ordinary_radius_zero {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (r : ℝ) (hr : 0<r) : ¬ Summable (fun n => (count mode n:ℝ)*r^n) := by
  intro hs
  have hlt := hs.tendsto_atTop_zero.eventually_lt_const zero_lt_one
  obtain ⟨n,hn,hl⟩ := ((ordinary_terms hm r hr).and hlt).exists
  exact (not_lt_of_ge hn) hl

/-- Absolute convergence of the exponential generating series at every
real argument. The same majorant applies to the modulus of a complex argument. -/
theorem exponential_entire {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (r : ℝ) : Summable (fun n => |normalizedCount mode n*r^n|) := by
  let t := max 1 (2*|r|)
  have ht : 1≤t := le_max_left ..
  have big : 2*|r|≤t := le_max_right ..
  apply Summable.of_norm_bounded_eventually (g := fun n : ℕ => (1/2:ℝ)^n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [small_tilt hm t ht] with n hn
  simp only [Real.norm_eq_abs,abs_abs,abs_mul,abs_pow,abs_of_pos (normalized_pos hm n)]
  have ev : |r|≤t*(1/2:ℝ) := by linarith
  calc
    _ ≤ normalizedCount mode n*(t*(1/2:ℝ))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ev n) (normalized_pos hm n).le
    _ = (normalizedCount mode n*t^n)*(1/2:ℝ)^n := by rw [mul_pow]; ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hn (show 0≤(1/2:ℝ)^n by positivity)

end
end AscentAvoidance.Growth
