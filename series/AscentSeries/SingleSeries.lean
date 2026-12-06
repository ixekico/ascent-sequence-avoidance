import AscentSeries.PrefixCut
import AscentSeries.BinaryCounts

namespace AscentAvoidance.Records
open Finset
noncomputable section

/-- Extend a finite matrix column by zero outside its index set. -/
def entry (K s b : ℕ) : BiSeries :=
  if h : s≤K ∧ b<s then V K (index h.1 h.2) else 0

theorem entry_coeff {K s b : ℕ} (hb : b<s) (p z : ℕ) (h : s+z≤K) :
    atDegree p z (entry K s b)=number s b p z := by
  have hs : s≤K := by omega
  rw [entry,dif_pos ⟨hs,hb⟩]
  exact record_matrix _ _ _ h

def initialZeros : PowerSeries ℚ := PowerSeries.mk (fun e => if e=0 then 0 else 1)

theorem initial_zeros_identity : (1-PowerSeries.X)*initialZeros=(PowerSeries.X : PowerSeries ℚ) := by
  rw [sub_mul,one_mul]
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [initialZeros,PowerSeries.coeff_zero_X_mul]
  | succ n => cases n <;> simp [initialZeros,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_X]

theorem initial_coeff (F : BiSeries) (p k : ℕ) :
    atDegree p (k+1) (PowerSeries.C _ initialZeros * F) =
      ∑ l∈range (k+1), atDegree p (k-l) F := by
  unfold atDegree
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ']
  simp [initialZeros]

theorem recordWords_card {s b : ℕ} (hb : b<s) (L : ℕ) :
    ((recordWords true s b L).card:ℚ)=∑ e∈range (L+1), number s b (L-e) e := by
  calc
    _ = ∑ w∈recordWords true s b L, ∑ e∈range (L+1), delta (w.count 0) e := by
      rw [show ((recordWords true s b L).card:ℚ)=∑ _w∈recordWords true s b L,(1:ℚ) by simp]
      apply sum_congr rfl; intro w hw
      have len := ((mem_record hb w).mp hw).1
      have lim : w.count 0 < L+1 := by have := List.count_le_length (l := w) (a := 0); omega
      simp [delta,lim]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro e he
      rw [number,Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp he))]

theorem singleTail_card (n : ℕ) (u : List ℕ) :
    ((singleTail n u).card:ℚ)=delta u.length n +
      ∑ e∈range (n-u.length+1), number 1 0 (n-u.length-e) e := by
  have h : Disjoint (emptyTail u.length n) (recordWords true 1 0 (n-u.length)) := by
    apply disjoint_left.mpr; intro v he hw
    obtain ⟨_,rfl⟩ := (mem_emptyTail ..).mp he
    obtain ⟨_,v,hv,_⟩ := (mem_record (by decide : 0<1) _).mp hw
    simp at hv
  rw [singleTail,card_union_of_disjoint h,Nat.cast_add,recordWords_card (by decide : 0<1),emptyTail_card]
  simp [delta]

theorem triangle {D : Type*} [AddCommMonoid D] (f : ℕ→ℕ→D) (n : ℕ) :
    (∑ l∈range (n+1), ∑ e∈range (n-l+1), f l e) =
      ∑ k∈range (n+1), ∑ l∈range (k+1), f l (k-l) := by
  rw [sum_sigma' (range (n+1)) (fun l => range (n-l+1)) f,
      sum_sigma' (range (n+1)) (fun k => range (k+1)) (fun k l => f l (k-l))]
  apply sum_bij (fun i _ => (⟨i.1+i.2,i.1⟩ : (_ : ℕ) × ℕ))
  · intro i hi
    obtain ⟨a,b⟩ := mem_sigma.mp hi
    apply mem_sigma.mpr
    simp only [mem_range] at a b ⊢
    exact ⟨by omega,by omega⟩
  · rintro ⟨i,e⟩ _ ⟨j,z⟩ _ eq
    have h₁ := congrArg Sigma.fst eq
    have h₂ := congrArg (fun i : (_ : ℕ) × ℕ => i.2) eq
    dsimp at h₁ h₂; obtain rfl : i=j := h₂
    congr 1; omega
  · rintro ⟨k,l⟩ h
    obtain ⟨hk,hl⟩ := mem_sigma.mp h
    simp only [mem_range] at hk hl
    refine ⟨⟨l,k-l⟩,mem_sigma.mpr ⟨mem_range.mpr (show l<n+1 by omega),
      mem_range.mpr (show k-l<n-l+1 by omega)⟩,?_⟩
    simp [Nat.add_sub_of_le (by omega : l≤k)]
  · rintro ⟨l,e⟩ _
    simp

def ordinaryGF (mode : Mode) : PowerSeries ℚ := PowerSeries.mk (fun n => (count mode n:ℚ))

/-- The single-pattern sum in equation (5). Each outer index k+1 is the total
number of zeros. The remaining n-k letters carry the positive variable. -/
def singleRHS : PowerSeries ℚ := PowerSeries.mk (fun
  | 0 => 1
  | n+1 => 1+∑ k∈range (n+1), atDegree (n-k) (k+1)
      (PowerSeries.C _ initialZeros * entry (k+1) 1 0))

theorem single_gf : ordinaryGF .middle=singleRHS := by
  apply PowerSeries.ext; intro L
  cases L with
  | zero => simp [ordinaryGF,singleRHS,count,enumerate]
  | succ n =>
    simp only [ordinaryGF,singleRHS,PowerSeries.coeff_mk]
    rw [count_cut .middle 0 n _ (single_spec n)]
    simp only [Nat.zero_add,unary_words,sum_singleton,singleTail_card,List.length_replicate,sum_add_distrib]
    have stop : ∑ l∈range (n+1), delta l n = 1 := by simp [delta]
    rw [stop]
    congr 1
    rw [triangle (fun l e => number 1 0 (n-l-e) e)]
    apply sum_congr rfl; intro k hk
    rw [initial_coeff]
    apply sum_congr rfl; intro l hl
    have h₁ := mem_range.mp hk; have h₂ := mem_range.mp hl
    rw [entry_coeff (by decide : 0<1) _ _ (by omega),show n-l-(k-l)=n-k by omega]

end
end AscentAvoidance.Records
