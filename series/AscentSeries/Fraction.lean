import AscentSeries.RankSeries

/-! Exact convergents and the first omitted coefficient of the 0122 fraction.
All series operations below take place in the formal ring ℚ⟦X⟧. -/
namespace AscentAvoidance.Series
noncomputable section

def diagTerm (k : ℕ) : FPS := q^(k+1)-2*x
def beta (k : ℕ) : FPS := 1-q^(k+1)
def numerator (k : ℕ) : FPS := x^2 * beta k
def denom (k : ℕ) (t : FPS) : FPS := diagTerm k - numerator k * t
def reciprocal (k : ℕ) (t : FPS) : FPS := (denom k t)⁻¹

def tail (k : ℕ) : ℕ → FPS
  | 0 => 0
  | n+1 => reciprocal k (tail (k+1) n)

def convergent (n : ℕ) : FPS := q⁻¹ * (1 + x^2 * tail 0 n)

def source : ℕ → FPS
  | 0 => 1
  | k+1 => beta k * V k

theorem tridiagonal (k : ℕ) :
    diagTerm k * V k = source k + x^2 * V (k+1) := by
  cases k with
  | zero => simpa [diagTerm,source] using first_row
  | succ k =>
    simpa only [diagTerm,source,beta] using (next_row k).trans (add_comm _ _)

abbrev constant : FPS →+* ℚ := PowerSeries.constantCoeff ℚ

@[simp] theorem constant_q : constant q = 1 := by simp [q,x]
@[simp] theorem constant_denom (k : ℕ) (t : FPS) : constant (denom k t) = 1 := by
  simp [denom,diagTerm,numerator,beta,q,x]

theorem reciprocal_cancel (k : ℕ) (t : FPS) : reciprocal k t * denom k t = 1 := by
  unfold reciprocal
  apply PowerSeries.inv_mul_cancel
  change constant (denom k t) ≠ 0
  rw [constant_denom]
  exact one_ne_zero

@[simp] theorem constant_reciprocal (k : ℕ) (t : FPS) : constant (reciprocal k t) = 1 := by
  unfold reciprocal
  rw [PowerSeries.constantCoeff_inv,constant_denom,inv_one]

theorem reciprocal_difference (k : ℕ) (a b : FPS) :
    reciprocal k a - reciprocal k b =
      reciprocal k a * reciprocal k b * numerator k * (a-b) := by
  calc
    _ = reciprocal k a * (reciprocal k b * denom k b) -
        reciprocal k b * (reciprocal k a * denom k a) := by
          rw [reciprocal_cancel,reciprocal_cancel]; ring
    _ = _ := by unfold denom; ring

theorem elimination (k n : ℕ) : ∃ E : FPS,
    V k = tail k n * source k + x^(2*n)*E := by
  induction n generalizing k with
  | zero => exact ⟨V k,by simp [tail]⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih (k+1)
    let c := tail (k+1) n
    let a := reciprocal k c
    refine ⟨a*e,?_⟩
    have hr := tridiagonal k
    rw [he] at hr
    change diagTerm k * V k = source k + x^2 * (c*(beta k*V k)+x^(2*n)*e) at hr
    change V k = a * source k + x^(2*(n+1))*(a*e)
    calc
      V k = a * (denom k c * V k) := by
        rw [← mul_assoc,show a * denom k c = 1 from reciprocal_cancel k c,one_mul]
      _ = _ := by
        rw [show 2*(n+1) = 2+2*n by omega,pow_add]
        unfold denom numerator
        linear_combination a*hr

def geom : ℕ → FPS
  | 0 => 1
  | k+1 => geom k + q^(k+1)

@[simp] theorem constant_geom (k : ℕ) : constant (geom k) = (k+1 : ℕ) := by
  induction k with
  | zero => simp [geom]
  | succ k ih => simp [geom,ih]

theorem beta_factor (k : ℕ) : beta k = x * geom k := by
  induction k with
  | zero => simp [beta,geom,q]
  | succ k ih =>
    change 1-q^((k+1)+1) = x * (geom k + q^(k+1))
    change 1-q^(k+1) = x*geom k at ih
    rw [pow_succ]
    have hq : 1-q = x := by unfold q; ring
    calc
      _ = (1-q^(k+1)) + (1-q)*q^(k+1) := by ring
      _ = _ := by rw [ih,hq]; ring

def weight (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (k+1) * weight (k+1) n

theorem weight_factorial (k n : ℕ) : weight k n * k.factorial = (k+n).factorial := by
  induction n generalizing k with
  | zero => simp [weight]
  | succ n ih =>
    have h := ih (k+1)
    rw [Nat.factorial_succ] at h
    simpa [weight,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem gap (k n extra : ℕ) : ∃ E : FPS,
    tail k (n+(extra+1)) - tail k n = x^(3*n)*E ∧ constant E = weight k n := by
  induction n generalizing k with
  | zero =>
    exact ⟨tail k (extra+1),by simp [tail],by simp [tail,weight]⟩
  | succ n ih =>
    obtain ⟨e,he,hc⟩ := ih (k+1)
    let a := tail (k+1) (n+(extra+1))
    let b := tail (k+1) n
    refine ⟨reciprocal k a * reciprocal k b * geom k * e,?_,?_⟩
    · rw [show (n+1)+(extra+1) = (n+(extra+1))+1 by omega]
      change reciprocal k a - reciprocal k b = _
      rw [reciprocal_difference,show a-b = x^(3*n)*e from he,
        numerator,beta_factor,show 3*(n+1) = 3*n+3 by omega,pow_add]
      ring
    · simp [hc,weight]

theorem H_normalized : H = q⁻¹*(1+x^2*V 0) := by
  have hq : q⁻¹*q = 1 := PowerSeries.inv_mul_cancel _ (by
    rw [show PowerSeries.constantCoeff ℚ q = 1 from constant_q]; norm_num)
  calc
    H = (q⁻¹*q)*H := by rw [hq,one_mul]
    _ = _ := by rw [mul_assoc,H_boundary]; rfl

/-- For every depth, this is an exact factorization of the error for the OGF
of the literal ascent-sequence counting problem, including its leading term. -/
theorem exact_error (N : ℕ) : ∃ E : FPS,
    H - convergent N = x^(3*N+2)*E ∧ constant E = N.factorial := by
  obtain ⟨e,he⟩ := elimination 0 (N+(N+1))
  obtain ⟨f,hf,hc⟩ := gap 0 N N
  simp only [source,mul_one] at he
  have hw : weight 0 N = N.factorial := by simpa using weight_factorial 0 N
  have hExp : 2*(N+(N+1)) = 3*N+(N+2) := by omega
  refine ⟨q⁻¹ * (f+x^(N+2)*e),?_,?_⟩
  · rw [H_normalized,convergent,he,show tail 0 (N+(N+1)) = x^(3*N)*f + tail 0 N
        from sub_eq_iff_eq_add.mp hf, hExp,pow_add x (3*N) (N+2),pow_add x (3*N) 2]
    ring
  · rw [hw] at hc
    simp [PowerSeries.constantCoeff_inv,constant_q,hc,x]

theorem coefficient_agreement (N n : ℕ) (hn : n < 3*N+2) :
    PowerSeries.coeff ℚ n (convergent N) = (count .high n : ℚ) := by
  obtain ⟨e,he,_⟩ := exact_error N
  have hz := (PowerSeries.X_pow_dvd_iff (R := ℚ)).mp ⟨e,he⟩ n hn
  have hr : (count .high n : ℚ) - PowerSeries.coeff ℚ n (convergent N) = 0 := by
    simpa only [map_sub,H,PowerSeries.coeff_mk] using hz
  exact (sub_eq_zero.mp hr).symm

theorem first_error (N : ℕ) :
    (count .high (3*N+2) : ℚ) - PowerSeries.coeff ℚ (3*N+2) (convergent N) = N.factorial := by
  obtain ⟨e,he,hc⟩ := exact_error N
  have h := congrArg (PowerSeries.coeff ℚ (3*N+2)) he
  have hcoeff : PowerSeries.coeff ℚ (3*N+2) (x^(3*N+2)*e) = constant e := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      (PowerSeries.coeff_X_pow_mul e (3*N+2) 0)
  rwa [map_sub,H,PowerSeries.coeff_mk,hcoeff,hc] at h

end
end AscentAvoidance.Series
