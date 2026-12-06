import AscentSeries.PeakIndex
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace AscentAvoidance.Growth
open Real Finset
open scoped BigOperators
noncomputable section

/-- A nontrivial polynomial-coefficient recurrence, required only eventually. -/
def PRecursive (a : ℕ→ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k+1) → Polynomial ℝ), (∃ i, p i≠0) ∧
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∑ i, (p i).eval (n:ℝ)*a (n+i.val) = 0

private def mass (p : Polynomial ℝ) (d : ℕ) := ∑ t∈range (d+1), |p.coeff t|

private theorem poly_error (p : Polynomial ℝ) (d : ℕ) (hd : p.natDegree≤d) (y : ℝ) (hy : 1≤y) :
    |p.eval y/y^d-p.coeff d| ≤ mass p d / y := by
  have hp : 0<y := by linarith
  have hd' : 0 < y^d := pow_pos hp _
  have eq := Polynomial.eval_eq_sum_range' (p := p) (Nat.lt_succ_iff.mpr hd) y
  rw [sum_range_succ] at eq
  have e : p.eval y/y^d-p.coeff d =
      (∑ t∈range d, p.coeff t*y^t)/y^d := by rw [eq]; field_simp; ring
  rw [e,abs_div,abs_of_pos hd']
  apply (div_le_iff₀ hd').mpr
  have bounds (t) (ht : t∈range d) :
      |p.coeff t*y^t| ≤ |p.coeff t| * (y^d/y) := by
    rw [abs_mul,abs_of_pos (pow_pos hp _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (le_div_iff₀ hp).mpr
    rw [← pow_succ]
    exact pow_le_pow_right₀ hy (mem_range.mp ht)
  calc
    _ ≤ ∑ t∈range d, |p.coeff t*y^t| := abs_sum_le_sum_abs ..
    _ ≤ ∑ t∈range d, |p.coeff t| * (y^d/y) := sum_le_sum bounds
    _ = (∑ t∈range d, |p.coeff t|)*(y^d/y) := (sum_mul ..).symm
    _ ≤ mass p d * (y^d/y) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [mass,sum_range_succ]; linarith [abs_nonneg (p.coeff d)]
    _ = _ := by ring

theorem normalized_not_recursive {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both) :
    ¬ PRecursive (normalizedCount mode) := by
  classical
  rintro ⟨k,p,⟨i₀,hi₀⟩,N,hrec⟩
  let degrees := univ.biUnion (fun i : Fin (k+1) => (p i).support)
  have hne : degrees.Nonempty := by
    obtain ⟨u,hu⟩ := Polynomial.support_nonempty.mpr hi₀
    exact ⟨u,mem_biUnion.mpr ⟨i₀,mem_univ _,hu⟩⟩
  let d := degrees.max' hne
  have hd (i : Fin (k+1)) : (p i).natDegree≤d := by
    by_cases h : p i=0
    · simp [h]
    · exact le_max' _ _ (mem_biUnion.mpr ⟨i,mem_univ _,Polynomial.natDegree_mem_support_of_nonzero h⟩)
  let a := fun i : Fin (k+1) => (p i).coeff d
  let pivots := univ.filter (fun i => a i≠0)
  have hpiv : pivots.Nonempty := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (show d∈degrees from max'_mem _ _)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,Polynomial.mem_support_iff.mp hi⟩⟩
  let s := pivots.min' hpiv
  have hlead : a s≠0 := (mem_filter.mp (show s∈pivots from min'_mem _ _)).2
  have earlier {i : Fin (k+1)} (h : i<s) : a i=0 := by
    by_contra h'
    have := min'_le pivots i (mem_filter.mpr ⟨mem_univ _,h'⟩)
    exact (not_lt_of_ge this) h
  let C := ∑ i, mass (p i) d
  have hmpos (i : Fin (k+1)) : 0≤mass (p i) d := sum_nonneg (fun _ _ => abs_nonneg _)
  have hmass (i : Fin (k+1)) : mass (p i) d ≤ C := single_le_sum (fun j _ => hmpos j) (mem_univ i)
  have Cpos : 0≤C := (hmpos s).trans (hmass s)
  have hc (i : Fin (k+1)) : |a i| ≤ C := (single_le_sum (fun j (_ : j∈range (d+1)) =>
    abs_nonneg ((p i).coeff j)) (mem_range.mpr (Nat.lt_succ_self d))).trans (hmass i)
  obtain ⟨t,m,ht2,hT,hindex,hpeak⟩ := large_peak hm k N
    (2*((k:ℝ)+1)*C / |a s|)
  let n := m-s.val
  have hsk := s.isLt
  have eqm : n+s.val=m := by dsimp [n]; omega
  have hnN : N≤n := by dsimp [n]; omega
  have hpower : t^(k+1)≤n := by dsimp [n]; omega
  have hn : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by
    have hpos : 0<t^(k+1) := Nat.pow_pos (by omega); omega)
  have ht : 1≤(t:ℝ) := by exact_mod_cast (show 1≤t by omega)
  have nt : 0<(n:ℝ) := by linarith
  have tp : 0<(t:ℝ) := by linarith
  let b := normalizedCount mode
  let v := fun i : Fin (k+1) => b (n+i.val)
  let eps := fun i : Fin (k+1) => (p i).eval (n:ℝ)/(n:ℝ)^d-a i
  have heps (i) : |eps i| ≤ C/n :=
    (poly_error (p i) d (hd i) n hn).trans (div_le_div_of_nonneg_right (hmass i) nt.le)
  have val (i : Fin (k+1)) : v i ≤ b m*(t:ℝ)^k := by
    apply le_of_mul_le_mul_right (show v i*(t:ℝ)^(n+i.val) ≤ _ from ?_) (pow_pos tp _)
    calc
      _ ≤ b m*(t:ℝ)^m := hpeak _
      _ ≤ b m*(t:ℝ)^(k+(n+i.val)) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht (by omega)) (normalized_pos hm m).le
      _ = _ := by rw [pow_add]; ring
  have late {i : Fin (k+1)} (hi : s < i) : v i ≤ b m/t := by
    apply (le_div_iff₀ tp).mpr
    apply le_of_mul_le_mul_right (show (v i*(t:ℝ))*(t:ℝ)^m ≤ _ from ?_) (pow_pos tp _)
    have he : m+1≤n+i.val := by change s.val < i.val at hi; omega
    calc
      _ = v i*(t:ℝ)^(m+1) := by rw [pow_succ]; ring
      _ ≤ v i*(t:ℝ)^(n+i.val) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht he)
        (normalized_pos hm _).le
      _ ≤ _ := hpeak _
  have hcalc : (t:ℝ)^k/n ≤ 1/t := by
    rw [div_le_div_iff₀ nt tp,one_mul,← pow_succ]; exact_mod_cast hpower
  let E := C * (b m) / t
  have nonnegE : 0≤E := div_nonneg (mul_nonneg Cpos (normalized_pos hm m).le) tp.le
  have herr (i) : |eps i*v i| ≤ E := by
    rw [abs_mul,abs_of_pos (normalized_pos hm _)]
    calc
      _ ≤ (C/n)*(b m*(t:ℝ)^k) := mul_le_mul (heps i) (val i)
        (normalized_pos hm _).le (div_nonneg Cpos nt.le)
      _ = (C*b m)*((t:ℝ)^k/n) := by ring
      _ ≤ (C*b m)*(1/t) := mul_le_mul_of_nonneg_left hcalc
        (mul_nonneg Cpos (normalized_pos hm m).le)
      _ = E := by dsimp [E]; ring
  have hmain (i : Fin (k+1)) (hi : i ≠ s) : |a i*v i| ≤ E := by
    rcases lt_or_gt_of_ne hi with h | h
    · simpa [earlier h] using nonnegE
    · rw [abs_mul,abs_of_pos (normalized_pos hm _)]
      calc
        _ ≤ C*(b m/t) := mul_le_mul (hc i) (late h) (normalized_pos hm _).le Cpos
        _ = _ := by dsimp [E]; ring
  have hr : ∑ i, ((a i+eps i)*v i) = 0 := by
    calc
      _ = (∑ i, (p i).eval (n:ℝ)*b (n+i.val)) / (n:ℝ)^d := by
        rw [div_eq_mul_inv,sum_mul]
        apply sum_congr rfl; intro i _; dsimp [eps,v]; ring
      _ = 0 := by rw [hrec n hnN]; simp
  simp only [add_mul,sum_add_distrib] at hr
  rw [← sum_erase_add (s := univ) _ (mem_univ s)] at hr
  have isolated : a s*v s = -((∑ i∈univ.erase s, a i*v i) + ∑ i, eps i*v i) := by linarith
  have major : |a s| * b m ≤ 2*((k:ℝ)+1)*E := by
    have heq : v s=b m := congrArg b eqm
    calc
      _ = |a s*v s| := by rw [abs_mul,heq,abs_of_pos (show 0<b m from normalized_pos hm _)]
      _ ≤ (∑ i∈univ.erase s,|a i*v i|) + ∑ i,|eps i*v i| := by
        rw [isolated,abs_neg]
        exact (abs_add_le ..).trans (add_le_add (abs_sum_le_sum_abs ..) (abs_sum_le_sum_abs ..))
      _ ≤ (∑ _i∈univ.erase s,E) + ∑ _i : Fin (k+1), E := add_le_add
        (sum_le_sum (fun i hi => hmain i (mem_erase.mp hi).1)) (sum_le_sum (fun i _ => herr i))
      _ ≤ _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        have hh : (((univ : Finset (Fin (k+1))).erase s).card : ℝ) ≤ (k:ℝ)+1 := by
          exact_mod_cast (card_le_card (erase_subset s univ)).trans_eq (by simp)
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hh nonnegE]
  have hlead' := abs_pos.mpr hlead
  have contradiction := (div_lt_iff₀ hlead').mp hT
  have bpos := normalized_pos hm m
  change 0<b m at bpos
  dsimp only [E] at major
  have m' := mul_le_mul_of_nonneg_right major tp.le
  have cancel : 2*((k:ℝ)+1)*(C*b m/t)*t = 2*((k:ℝ)+1)*C*b m := by field_simp; ring
  rw [cancel] at m'
  nlinarith only [m', mul_lt_mul_of_pos_right contradiction bpos]

def factorPoly (i : ℕ) : Polynomial ℝ :=
  ∏ j∈range i, (Polynomial.X + Polynomial.C ((j+1:ℕ):ℝ))

theorem factor_eval (i n : ℕ) :
    (factorPoly i).eval (n:ℝ)*(n.factorial:ℝ) = (n+i).factorial := by
  induction i with
  | zero => simp [factorPoly]
  | succ i ih =>
    rw [factorPoly,prod_range_succ,Polynomial.eval_mul]
    change (factorPoly i).eval (n:ℝ)*_*(n.factorial:ℝ)=_
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Nat.cast_succ]
    rw [show n+(i+1)=(n+i)+1 by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_add]
    linear_combination ((n:ℝ)+i+1)*ih

theorem count_not_recursive {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both) :
    ¬ PRecursive (fun n => (count mode n:ℝ)) := by
  rintro ⟨k,p,⟨i,hp⟩,N,hrec⟩
  apply normalized_not_recursive hm
  refine ⟨k,(fun j => p j*factorPoly j.val),⟨i,mul_ne_zero hp ?_⟩,N,?_⟩
  · intro bad
    have h := factor_eval i.val 0
    rw [bad] at h
    simp at h
    exact (show (i.val.factorial:ℝ)≠0 by exact_mod_cast i.val.factorial_ne_zero) h.symm
  · intro n hn
    have fac : (n.factorial:ℝ)≠0 := by exact_mod_cast n.factorial_ne_zero
    have fac' (j : ℕ) : ((n+j).factorial:ℝ) ≠ 0 := by exact_mod_cast (n+j).factorial_ne_zero
    apply (mul_left_inj' fac).mp
    rw [zero_mul]
    rw [sum_mul]
    calc
      _ = ∑ j, (p j).eval (n:ℝ)*(count mode (n+j.val):ℝ) := by
        apply sum_congr rfl; intro j _
        rw [Polynomial.eval_mul,normalizedCount]
        have h := factor_eval j.val n
        field_simp [fac' j.val]
        linear_combination (p j).eval (n:ℝ)*(count mode (n+j.val):ℝ)*h
      _ = 0 := hrec n hn

end
end AscentAvoidance.Growth
