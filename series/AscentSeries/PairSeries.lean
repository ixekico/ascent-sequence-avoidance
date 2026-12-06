import AscentSeries.PairCut
import AscentSeries.SingleSeries

namespace AscentAvoidance.Records
open Finset Growth
noncomputable section

def zeroSection (F : BiSeries) : PowerSeries ℚ := PowerSeries.mk (fun p => atDegree p 0 F)
def binaryFactor (s : ℕ) : PowerSeries ℚ :=
  PowerSeries.X^(2*s)*(PowerSeries.invOneSubPow ℚ (2*s+1)).val
def pairColumn (s : ℕ) : PowerSeries ℚ :=
  binaryFactor s * ∑ b∈range s, zeroSection (entry s s b)

theorem pairColumn_coeff (s n : ℕ) :
    PowerSeries.coeff ℚ (n+1) (pairColumn s) =
      ∑ l∈range (n+1), ((l+1).choose (2*s):ℚ) *
          ∑ b∈range s, number s b (n-l) 0 := by
  by_cases hs : s=0
  · simp [hs,pairColumn]
  have hs' := Nat.pos_of_ne_zero hs
  rw [pairColumn,binaryFactor,← binary_prefix_series s hs',PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
  simp only [PowerSeries.coeff_mk,zero_mul,add_zero]
  apply sum_congr rfl; intro l _
  simp only [map_sum,zeroSection,PowerSeries.coeff_mk,(bits_exact l s).1,Nat.succ_sub_succ_eq_sub]
  congr 1
  apply sum_congr rfl; intro b hb
  exact entry_coeff (mem_range.mp hb) _ _ (by omega)

theorem bin_weight (l S : ℕ) (bound : l<S) (F : ℕ→ℚ) :
    ∑ u∈allWords 2 l, F (rises 0 u) =
      ∑ s∈range S, ((l+1).choose (2*s):ℚ)*F s := by
  let W := allWords 2 l
  have inside (u : List ℕ) (hu : u∈W) : rises 0 u<S := by
    have hl := ((mem_allWords ..).mp hu).1; have := rises_nonrises 0 u; omega
  calc
    _ = ∑ u∈W, ∑ s∈range S, if rises 0 u=s then F s else 0 := by
      apply sum_congr rfl; intro u hu; simp [inside u hu]
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro s _
      rw [← (bits_exact l s).1,bits,Nat.cast_sum,sum_mul]
      apply sum_congr rfl; intro u _
      by_cases h : rises 0 u=s <;> simp [h]

def binaryGF : PowerSeries ℚ := PowerSeries.mk (fun
  | 0 => 1
  | n+1 => (2:ℚ)^n)

/-- Closed form of the binary contribution 1+X/(1-2X). -/
theorem binary_identity :
    (1-PowerSeries.C ℚ 2*PowerSeries.X)*(binaryGF-1)=(PowerSeries.X : PowerSeries ℚ) := by
  rw [sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext; intro n
  rw [map_sub,PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [binaryGF,PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    cases n with
    | zero => simp [binaryGF,PowerSeries.coeff_one,PowerSeries.coeff_X]
    | succ n => simp [binaryGF,PowerSeries.coeff_one,PowerSeries.coeff_X,pow_succ]; ring

/-- Coefficientwise sum of (4). The outer bound n is valid in degree n.
The column for s=0 has an empty sum of endpoints. -/
def pairRHS : PowerSeries ℚ := PowerSeries.mk (fun n =>
  PowerSeries.coeff ℚ n binaryGF + ∑ s∈range (n+1), PowerSeries.coeff ℚ n (pairColumn s))

theorem pair_gf : ordinaryGF .both=pairRHS := by
  apply PowerSeries.ext; intro L
  cases L with
  | zero => simp [ordinaryGF,pairRHS,binaryGF,count,enumerate,pairColumn]
  | succ n =>
    simp only [ordinaryGF,pairRHS,binaryGF,PowerSeries.coeff_mk]
    rw [count_cut .both 1 n _ (pair_spec n)]
    simp only [pairTail_card,sum_add_distrib]
    have left : ∑ l∈range (n+1), ∑ u∈allWords 2 l, delta u.length n=(2:ℚ)^n := by
      calc
        _ = ∑ l∈range (n+1), (2:ℚ)^l*delta l n := by
          apply sum_congr rfl; intro l _
          calc
            _ = ∑ _u∈allWords 2 l, delta l n := sum_congr rfl
              (fun u hu => congrArg (fun L => delta L n) ((mem_allWords ..).mp hu).1)
            _ = _ := by simp [allWords_card,nsmul_eq_mul]
        _ = _ := by simp [delta,mul_ite]
    rw [left]
    congr 1
    simp_rw [pairColumn_coeff]
    rw [sum_comm]
    apply sum_congr rfl; intro l hl
    trans ∑ u∈allWords 2 l, ∑ b∈range (rises 0 u), number (rises 0 u) b (n-l) 0
    · apply sum_congr rfl; intro u hu; rw [((mem_allWords ..).mp hu).1]
    · exact bin_weight l (n+1+1) (by have := mem_range.mp hl; omega)
        (fun s => ∑ b∈range s, number s b (n-l) 0)

end
end AscentAvoidance.Records
