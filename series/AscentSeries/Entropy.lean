import AscentSeries.GrowthLower
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Sqrt
namespace AscentAvoidance.Growth
open Real
noncomputable section

theorem log_choose_scaled (n T k : ℕ) (hn : 0<n) (hk : k≤n) (hT : n≤T) :
    log (T.choose k : ℝ) ≤ (k:ℝ)*(log T-log n) + 2*n := by
  by_cases h0 : k=0
  · subst k; simp
  have kp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have tp : 0 < (T:ℝ) := by exact_mod_cast (lt_of_lt_of_le hn hT)
  have fp : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hc := Real.log_le_log (show 0<(T.choose k:ℝ) by exact_mod_cast Nat.choose_pos (hk.trans hT))
    (Nat.choose_le_pow_div (α := ℝ) k T)
  rw [log_div (pow_ne_zero _ tp.ne') fp.ne',log_pow] at hc
  have entropy := Real.log_le_sub_one_of_pos (div_pos np kp)
  rw [log_div np.ne' kp.ne'] at entropy
  have hscale := mul_le_mul_of_nonneg_left entropy kp.le
  have he : (k:ℝ)*((n:ℝ)/k-1) = n-k := by field_simp
  rw [he] at hscale
  have hn' : (k:ℝ)≤n := by exact_mod_cast hk
  nlinarith only [hc,hscale,log_factorial_lower k,np.le,hn']

def entropyConstant : ℝ := 9 + log 9 + 2*log 4

set_option maxHeartbeats 500000 in
theorem optimize (n v B : ℕ) (hv : v≤n) (hn : 200≤log (n:ℝ)) (hb : n≤B*B)
    (hb' : B^2≤4*n) (hb'' : (B+1)^2≤9*n) :
    log (((B+1)^v * (n+(v+2)^2).choose (n-v) : ℕ):ℝ) ≤ center n + entropyConstant*n := by
  let L := log (n:ℝ)
  let g : ℝ := B+v+2
  have hL : 200 ≤ L := hn
  have hp : 0 < n := by
    by_contra h
    have eq : n=0 := by omega
    subst n; norm_num at hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hp
  have lp : 0<L := by linarith
  have gp : 0<g := by dsimp [g]; positivity
  have vp : 0≤(v:ℝ) := by positivity
  have bp : 0≤(B:ℝ) := by positivity
  have vn : (v:ℝ)≤n := by exact_mod_cast hv
  have hT : (n:ℝ)+((v:ℝ)+2)^2 ≤ g^2 := by
    have hr : (n:ℝ)≤(B:ℝ)*B := by exact_mod_cast hb
    dsimp [g]; nlinarith only [hr,bp,vp,mul_nonneg bp vp]
  have sideLog : 2*log ((B:ℝ)+1) ≤ log 9 + L := by
    have hr : ((B:ℝ)+1)^2≤9*n := by exact_mod_cast hb''
    have hs := log_le_log (show 0<((B:ℝ)+1)^2 by positivity) hr
    rwa [log_pow,log_mul (by norm_num) np.ne'] at hs
  have hlogT := log_le_log (show 0 < (n:ℝ)+((v:ℝ)+2)^2 by positivity) hT
  rw [log_pow] at hlogT
  have chooseBound := log_choose_scaled n (n+(v+2)^2) (n-v) hp (Nat.sub_le ..) (by omega)
  push_cast [Nat.cast_sub hv] at chooseBound
  have diffPos : 0≤(n:ℝ)-v := by linarith
  have ck := mul_le_mul_of_nonneg_left hlogT diffPos
  have sk := mul_le_mul_of_nonneg_left sideLog vp
  have ratio : -((v:ℝ)*(log g-L)) ≤ n := by
    by_cases vz : v=0
    · simp [vz,np.le]
    · have vp' : 0<(v:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero vz
      have cmp := log_le_log vp' (show (v:ℝ)≤g by dsimp [g]; linarith)
      have entr := log_le_sub_one_of_pos (div_pos np vp')
      rw [log_div np.ne' vp'.ne'] at entr
      have sm := mul_le_mul_of_nonneg_left entr vp
      have hm : (v:ℝ)*((n:ℝ)/v-1)=n-v := by field_simp
      rw [hm] at sm
      change _ ≤ _ at sm
      change (v:ℝ)*(L-log v)≤n-v at sm
      nlinarith only [sm,mul_le_mul_of_nonneg_left cmp vp,vp]
  have tangent := log_le_sub_one_of_pos (show 0<g*L/(4*n) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul gp.ne' lp.ne',
    log_mul (by norm_num) np.ne'] at tangent
  have tt := mul_le_mul_of_nonneg_left tangent np.le
  have denom : (n:ℝ)*(g*L/(4*n)-1) = g*L/4-n := by field_simp; ring
  rw [denom] at tt
  change (n:ℝ)*(log g+log L-(log 4+L))≤g*L/4-n at tt
  have Lsq : L^2≤2*n := by
    have he := Real.pow_div_factorial_le_exp L lp.le 2
    rw [Real.exp_log np] at he
    norm_num [Nat.factorial] at he; linarith
  have Bsq : (B:ℝ)^2 ≤ 4*n := by exact_mod_cast hb'
  have small : ((B:ℝ)+2)*L ≤ 9*n := by
    have hln := log_le_sub_one_of_pos np
    change L≤n-1 at hln
    nlinarith only [Lsq,Bsq,sq_nonneg ((B:ℝ)-L),hln,np.le]
  have bp' : 0 < (B:ℝ)+1 := by positivity
  have posChoose : 0<((n+(v+2)^2).choose (n-v):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  push_cast
  rw [log_mul (pow_ne_zero _ bp'.ne') posChoose.ne',log_pow]
  change log _ ≤ _ at chooseBound
  change log _ ≤ ((n:ℝ)-v)*(log ((n:ℝ)+(v+2)^2)-L)+2*n at chooseBound
  have log9pos : 0≤log (9:ℝ) := log_nonneg (by norm_num)
  have bonus := mul_le_mul_of_nonneg_right vn log9pos
  change _ ≤ (n:ℝ)*L-2*n*log L+entropyConstant*n
  unfold entropyConstant
  have gL : g*L = ((B:ℝ)+2)*L + (v:ℝ)*L := by dsimp [g]; ring
  rw [gL] at tt
  norm_num1 at ck
  have stage : (v:ℝ)*log ((B:ℝ)+1) + log ((n+(v+2)^2).choose (n-v):ℝ) ≤
      ((n:ℝ)-v)*(2*log g - L)+2*n+(v:ℝ)*(log 9+L)/2 := by
    nlinarith only [chooseBound,ck,sk]
  apply stage.trans
  nlinarith only [ratio,tt,small,bonus,log9pos,np.le,mul_nonneg vp log9pos]

end
end AscentAvoidance.Growth
