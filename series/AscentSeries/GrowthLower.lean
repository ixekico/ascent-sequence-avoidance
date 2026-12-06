import AscentSeries.GrowthWords
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AscentAvoidance.Growth
open Real Filter
open scoped Topology
noncomputable section

theorem both_le {mode : Mode} (hm : mode = .first ∨ mode = .middle ∨ mode = .both) (n : ℕ) :
    count .both n ≤ count mode n := by
  have sub : (enumerate .both n).toFinset ⊆ (enumerate mode n).toFinset := by
    intro w h
    obtain ⟨hl,ha,hboth⟩ := (enumerate_spec .both n w).mp (List.mem_toFinset.mp h)
    apply List.mem_toFinset.mpr
    apply (enumerate_spec _ _ _).mpr
    refine ⟨hl,ha,?_⟩
    rcases hm with rfl | rfl | rfl
    · exact fun bad => hboth ((both_iff _).mpr (.inl bad))
    · exact fun bad => hboth ((both_iff _).mpr (.inr bad))
    · exact hboth
  simpa only [List.toFinset_card_of_nodup (enumerate_nodup _ _),count] using Finset.card_le_card sub

theorem log_factorial_lower (m : ℕ) :
    (m : ℝ)*log m-m ≤ log (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases he : m=0
    · subst m; norm_num
    have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero he)
    have hp : 0 < (m : ℝ)+1 := by linarith
    have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hr := log_le_sub_one_of_pos (div_pos hp hm)
    rw [log_div hp.ne' hm.ne'] at hr
    have h1 := mul_le_mul_of_nonneg_left hr hm.le
    have heq : (m : ℝ)*(((m:ℝ)+1)/m-1) = 1 := by field_simp
    rw [heq] at h1
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul hp.ne' hf.ne']
    linarith

def center (n : ℕ) := (n:ℝ)*log n - 2*n*log (log n)

set_option maxHeartbeats 800000 in
/-- Logarithmic growth forced by independently permuted columns. -/
theorem sharp_lower_of_blocks (seq : ℕ→ℕ)
    (blocks : ∀ g h m pad r : ℕ, m*h+g*m≤r →
      m.factorial^(h*g)≤seq (1+pad+2*r+g*(m*h)))
    (n : ℕ) (hn : 200 ≤ log (n : ℝ)) :
    center n - (6+log 18)*n ≤ log (seq n : ℝ) := by
  let L := log (n : ℝ)
  let h := ⌈L⌉₊
  let k := (h+4)*h
  let m := (n-1)/k
  let a := (n-1)%k
  have hL : (200:ℝ) ≤ L := hn
  have npos : 0 < n := by
    by_contra hn'; have : n=0 := by omega
    subst n; norm_num at hn
  have hceil : L ≤ (h:ℝ) := Nat.le_ceil _
  have hceil' : (h:ℝ) < L+1 := Nat.ceil_lt_add_one (by linarith)
  have hp : 0 < h := by
    by_contra h'; have : h=0 := by omega
    rw [this] at hceil; norm_num at hceil; linarith
  have kp : 0 < k := Nat.mul_pos (by omega) hp
  have ha : a < k := Nat.mod_lt _ kp
  have splitN : 1+a+k*m = n := by
    have he : a+k*m = n-1 := Nat.mod_add_div (n-1) k
    rw [Nat.add_assoc,he]; omega
  have heq : (n:ℝ) = 1+a+((h:ℝ)+4)*h*m := by
    have h0 : n = 1+a+(h+4)*h*m := splitN.symm
    exact_mod_cast h0
  have leA : (a:ℝ) < ((h:ℝ)+4)*h := by exact_mod_cast ha
  have hkle : ((h:ℝ)+4)*h ≤ 6*L^2 := by
    calc
      _ ≤ (3*L)*(2*L) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ = _ := by ring
  have boundL : 7*L^3 ≤ (n:ℝ) := by
    have he := Real.pow_div_factorial_le_exp L (by linarith : 0 ≤ L) 4
    have er : exp L = n := Real.exp_log (by exact_mod_cast npos)
    rw [er] at he
    norm_num [Nat.factorial] at he
    have hpow : 168*L^3 ≤ L*L^3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith only [he,hpow]
  have hcost : (1+(a:ℝ))*L ≤ n := by
    have hmul := mul_le_mul_of_nonneg_right (le_trans leA.le hkle) (by linarith : 0 ≤ L)
    have hp3 : L ≤ L^3 := by nlinarith [sq_nonneg (L-1),mul_nonneg (show 0≤L by linarith) (sq_nonneg (L-1))]
    nlinarith
  have mpos : 0 < m := by
    by_cases hm : m=0
    swap
    · exact Nat.pos_of_ne_zero hm
    exfalso
    rw [hm] at heq
    simp only [Nat.cast_zero,mul_zero,add_zero] at heq
    have hn1 : (0:ℝ) < n := by exact_mod_cast npos
    have hcontra := mul_pos hn1 (show 0<L-1 by linarith)
    rw [← heq] at hcost
    nlinarith only [hcost,hcontra]
  have hbig : (n:ℝ) ≤ (18*L^2)*(m:ℝ) := by
    have hm : 1 ≤ (m:ℝ) := by exact_mod_cast mpos
    have one : 1 ≤ 6*L^2 := by nlinarith [sq_nonneg (L-1)]
    have m₁ := mul_le_mul_of_nonneg_right hkle (show 0≤(m:ℝ) by positivity)
    have m₂ := mul_le_mul_of_nonneg_left hm (show 0≤6*L^2 by positivity)
    nlinarith only [heq,leA,hkle,one,m₁,m₂]
  have hlog := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast npos) hbig
  have Lp : 0 < L := by linarith
  have Mp : 0 < (m:ℝ) := by exact_mod_cast mpos
  rw [log_mul (by positivity) Mp.ne',log_mul (by norm_num) (by positivity),log_pow] at hlog
  change L ≤ log 18 + 2*log L + log (m:ℝ) at hlog
  let r := 2*h*m
  have hroom : m*h + h*m ≤ r := by dsimp [r]; nlinarith
  have hl := blocks h h m a r hroom
  have hnlen : 1+a+2*r+h*(m*h)=n := by
    rw [← splitN]
    dsimp [k,r]; ring
  rw [hnlen] at hl
  have hfac : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hcnt := Real.log_le_log (show 0 < ((m.factorial : ℝ)^(h*h)) by positivity)
    (show ((m.factorial : ℝ)^(h*h)) ≤ (seq n:ℝ) by exact_mod_cast hl)
  rw [log_pow,Nat.cast_mul] at hcnt
  have hfact := mul_le_mul_of_nonneg_left (log_factorial_lower m) (show 0≤(h:ℝ)*h by positivity)
  let D : ℝ := (h:ℝ)*h*m
  have hD : D ≤ n := by
    dsimp [D]; nlinarith only [heq,show 0 ≤ (h:ℝ)*m by positivity,show 0 ≤ (a:ℝ) by positivity]
  have hloss : ((n:ℝ)-D)*L ≤ 5*n := by
    have hmul := mul_le_mul_of_nonneg_left hceil (show 0 ≤ (h:ℝ)*m by positivity)
    have hgap : (n:ℝ)-D = 1+a+4*h*m := by dsimp [D]; rw [heq]; ring
    rw [hgap,add_mul]
    calc
      _ ≤ (n:ℝ) + 4*D := add_le_add hcost (by dsimp [D]; nlinarith only [hmul])
      _ ≤ _ := by linarith only [hD]
  have hnon : 0 ≤ 2*log L+(1+log 18) := by
    have h₁ := log_nonneg (show 1≤L by linarith)
    have h₂ := log_nonneg (show (1:ℝ)≤18 by norm_num)
    linarith
  have hx := mul_le_mul_of_nonneg_right hD hnon
  have hy := mul_le_mul_of_nonneg_left hlog (show 0≤D by dsimp [D]; positivity)
  dsimp [D] at hx hy hloss
  change (n:ℝ)*L - 2*n*log L - (6+log 18)*n ≤ _
  nlinarith only [hcnt,hfact,hx,hy,hloss]

theorem sharp_lower (n : ℕ) (hn : 200 ≤ log (n : ℝ)) :
    center n - (6+log 18)*n ≤ log (count .both n : ℝ) :=
  sharp_lower_of_blocks (count .both) block_lower n hn

theorem sharp_lower_all {mode : Mode} (hm : mode = .first ∨ mode = .middle ∨ mode = .both)
    (n : ℕ) (hn : 200 ≤ log (n : ℝ)) :
    center n - (6+log 18)*n ≤ log (count mode n : ℝ) := by
  have hpos : 0 < count .both n := by
    cases n with
    | zero => decide
    | succ n =>
      have h := block_lower 0 0 0 n 0 (by decide)
      simpa [Nat.add_comm] using h
  exact (sharp_lower n hn).trans
    (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast both_le hm n))

end
end AscentAvoidance.Growth
