import AscentSeries.LogGrowth

/-! A real-variable alternative to the entire-function order argument.
An exponentially tilted exponential-generating coefficient has a global
maximum at indices that grow faster than any given power of the tilt. -/
namespace AscentAvoidance.Growth
open Real Filter Finset
open scoped Topology
noncomputable section

def normalizedCount (mode : Mode) (n : ℕ) : ℝ := (count mode n : ℝ)/n.factorial

private theorem length_extensions (mode : Mode) (k maxB l B : ℕ) (s : Monitor) (h : B≤maxB) :
    (extensions mode k l B s).length ≤ (maxB+1).ascFactorial k := by
  induction k generalizing l B maxB s with
  | zero => simp [extensions]
  | succ k ih =>
    have hbranch (z : ℕ) : (extensions mode k z (nextBound l B z) (s.advance mode z)).length ≤
        (maxB+2).ascFactorial k := ih _ _ _ _ (by unfold nextBound; split <;> omega)
    have bound (L : List ℕ) :
        (L.flatMap (fun z => (extensions mode k z (nextBound l B z) (s.advance mode z)).map (z :: ·))).length
        ≤ L.length*(maxB+2).ascFactorial k := by
      induction L with
      | nil => simp
      | cons z L hi =>
        simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
          Nat.add_mul,one_mul]
        have := hbranch z; omega
    have hc : (choices s B).length≤maxB+1 := by
      have h' := List.length_filter_le (fun z => !s.blocked.contains z) (List.range (B+1))
      simpa [choices] using h'.trans (by simp; omega)
    exact (bound _).trans ((Nat.mul_le_mul_right _ hc).trans_eq
      ((Nat.succ_ascFactorial (maxB+1) k).trans Nat.ascFactorial_succ.symm))

theorem count_le_factorial (mode : Mode) (n : ℕ) : count mode n ≤ n.factorial := by
  cases n with
  | zero => simp [count,enumerate]
  | succ n =>
    have he := length_extensions mode n 1 0 1 (Monitor.empty.advance mode 0) le_rfl
    have hh := Nat.factorial_mul_ascFactorial 1 n
    simp only [Nat.factorial_one,one_mul] at hh
    simpa [count,enumerate,hh,Nat.add_comm] using he

theorem normalized_le_one (mode : Mode) (n : ℕ) : normalizedCount mode n≤1 := by
  unfold normalizedCount
  apply (div_le_one (by exact_mod_cast Nat.factorial_pos n)).mpr
  exact_mod_cast count_le_factorial mode n

theorem normalized_pos {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both) (n : ℕ) :
    0<normalizedCount mode n := div_pos (by exact_mod_cast count_positive hm n)
      (by exact_mod_cast Nat.factorial_pos n)

theorem normalized_bounds {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (n : ℕ) (hn : 200≤log (n:ℝ)) :
    -(2*(n:ℝ)*log (log n))-(6+log 18)*n ≤ log (normalizedCount mode n) ∧
    log (normalizedCount mode n) ≤ -(2*(n:ℝ)*log (log n))+(upperConstant+1)*n := by
  have hp := count_positive hm n
  have fn := Nat.factorial_pos n
  rw [normalizedCount,log_div (by exact_mod_cast hp.ne') (by exact_mod_cast fn.ne')]
  have hhi := sharp_upper_all hm n hn
  have hlo := sharp_lower_all hm n hn
  have fl := log_factorial_lower n
  have fu := log_le_log (show 0 < (n.factorial:ℝ) by exact_mod_cast fn)
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast n.factorial_le_pow)
  rw [log_pow] at fu
  unfold center at hhi hlo
  constructor <;> linarith

theorem small_tilt {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (t : ℝ) (ht : 1≤t) : ∀ᶠ n : ℕ in atTop, normalizedCount mode n*t^n≤1 := by
  have hlog : Tendsto (fun n : ℕ => log (log (n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_large_log,hlog.eventually_ge_atTop ((upperConstant+1+log t)/2)] with n hn hl
  have hi := (normalized_bounds hm n hn).2
  have hneg := mul_le_mul_of_nonneg_left hl (show 0≤(n:ℝ) by positivity)
  have hp := normalized_pos hm n
  have tp : 0<t := by linarith
  apply (log_le_log_iff (mul_pos hp (pow_pos tp n)) zero_lt_one).mp
  rw [log_mul hp.ne' (pow_ne_zero _ tp.ne'),log_pow,log_one]
  nlinarith only [hi,hneg]

set_option maxHeartbeats 600000 in
/-- For any prescribed polynomial scale and threshold, some global maximizer
of b(m)t^m lies beyond that scale, with b(m)=a(m)/m!. -/
theorem large_peak {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (k N₀ : ℕ) (T : ℝ) :
    ∃ t m : ℕ, 2≤t ∧ T<(t:ℝ) ∧ t^(k+1)+k+N₀<m ∧
      ∀ j, normalizedCount mode j*(t:ℝ)^j ≤ normalizedCount mode m*(t:ℝ)^m := by
  let C : ℝ := 6+log 18
  let J : ℕ := k+4
  let A := max 200 (4*(C+2*log (J:ℝ)+2*log 8+4))
  obtain ⟨t,ht⟩ := exists_nat_gt (max (exp A) (max T (max 4 (k+N₀:ℕ))))
  have et : exp A < (t:ℝ) := lt_of_le_of_lt (le_max_left ..) ht
  have tl : A ≤ log (t:ℝ) := by simpa using log_le_log (exp_pos A) et.le
  have tT : T<(t:ℝ) := (le_max_left ..).trans_lt ((le_max_right ..).trans_lt ht)
  have big := (le_max_right T (max 4 (k+N₀:ℕ))).trans_lt ((le_max_right ..).trans_lt ht)
  have t4 : 4<t := by exact_mod_cast ((le_max_left ..).trans_lt big : (4:ℝ)<t)
  have tk : k+N₀<t := by exact_mod_cast ((le_max_right ..).trans_lt big : ((k+N₀:ℕ):ℝ)<t)
  have tp : 0<(t:ℝ) := lt_trans (exp_pos A) et
  have Llarge : (200:ℝ)≤log t := (le_max_left ..).trans tl
  have Lbudget : 4*(C+2*log (J:ℝ)+2*log 8+4) ≤ log t := (le_max_right ..).trans tl
  have Jpos : 0<(J:ℝ) := by dsimp [J]; positivity
  let n := t^J
  have hn : log (n:ℝ) = (J:ℝ)*log t := by simp [n,log_pow]
  have Jone : 1≤(J:ℝ) := by dsimp [J]; push_cast; linarith
  have Lpos : 0<log (t:ℝ) := by linarith
  have hnL : 200≤log (n:ℝ) := by rw [hn]; nlinarith [mul_le_mul_of_nonneg_right Jone Lpos.le]
  have ltLog := log_le_sub_one_of_pos (show 0 < log (t:ℝ)/8 by positivity)
  rw [log_div Lpos.ne' (by norm_num)] at ltLog
  have hll : 2*log (log (n:ℝ)) + C ≤ log (t:ℝ)/2 := by
    rw [hn,log_mul Jpos.ne' Lpos.ne']
    have aux (L D U H Q : ℝ) (hb : 4*(D+2*U+2*H+4)≤L)
        (hq : Q-H≤L/8-1) : 2*(U+Q)+D≤L/2 := by linarith
    exact aux _ _ _ _ _ Lbudget ltLog
  have low := (normalized_bounds hm n hnL).1
  change -(2*(n:ℝ)*log (log n))-C*n ≤ _ at low
  have lower : (n:ℝ)*log t/2 ≤ log (normalizedCount mode n*(t:ℝ)^n) := by
    rw [log_mul (normalized_pos hm n).ne' (pow_ne_zero _ tp.ne'),log_pow]
    have aux (v D L Q B : ℝ) (vp : 0≤v) (hb : -(2*v*Q)-D*v≤B)
        (hq : 2*Q+D≤L/2) : v*L/2≤B+v*L := by
      nlinarith only [hb,mul_le_mul_of_nonneg_left hq vp]
    exact aux _ _ _ _ _ (by positivity) low hll
  let f := fun j : ℕ => normalizedCount mode j*(t:ℝ)^j
  obtain ⟨cut,hcut⟩ := eventually_atTop.mp (small_tilt hm t (by exact_mod_cast (show 1≤t by omega)))
  let set := range (max cut n+1)
  have has0 : 0∈set := by simp [set]
  obtain ⟨m,hmem,hmax⟩ := exists_max_image set f ⟨0,has0⟩
  have full (j : ℕ) : f j≤f m := by
    by_cases hj : j∈set
    · exact hmax j hj
    · have hj' : cut≤j := by simp [set] at hj; omega
      exact (hcut j hj').trans (by simpa [f,normalizedCount,count,enumerate] using hmax 0 has0)
  have hbound : f n≤(t:ℝ)^m := (full n).trans (by
    have := mul_le_mul_of_nonneg_right (normalized_le_one mode m) (pow_pos tp m).le
    simpa [f] using this)
  have hmval := log_le_log (show 0<f n from mul_pos (normalized_pos hm n) (pow_pos tp n)) hbound
  rw [log_pow] at hmval
  have hhalf : n ≤ 2*m := by
    have hr : (n:ℝ) ≤ 2*m := by
      apply le_of_not_gt
      intro he
      have hh := mul_lt_mul_of_pos_right he Lpos
      change log (normalizedCount mode n*(t:ℝ)^n) ≤ _ at hmval
      linarith only [lower,hmval,hh]
    exact_mod_cast hr
  have tkpow : t≤t^(k+1) := by simpa using Nat.pow_le_pow_right (by omega : 0<t) (show 1≤k+1 by omega)
  have t3 : 8≤t^3 := by exact (show 2^3≤t^3 from Nat.pow_le_pow_left (by omega) _)
  have nbig : 2*(t^(k+1)+k+N₀)<n := by
    change _ < t^(k+4)
    calc
      2*(t^(k+1)+k+N₀) < t^(k+1)*8 := by omega
      _ ≤ t^(k+1)*t^3 := Nat.mul_le_mul_left _ t3
      _ = t^(k+4) := (pow_add t (k+1) 3).symm
  exact ⟨t,m,by omega,tT,by omega,full⟩

end
end AscentAvoidance.Growth
