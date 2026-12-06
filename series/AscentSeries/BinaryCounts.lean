import AscentSeries.RecordMatrix
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace AscentAvoidance.Records
open Finset Growth
noncomputable section

theorem allWords_sum {D : Type*} [AddCommMonoid D] (F : List ℕ→D) (k n : ℕ) :
    ∑ w∈allWords k (n+1), F w = ∑ a∈range k, ∑ v∈allWords k n,F (a::v) := by
  classical
  let fam := fun a => (allWords k n).image (a :: ·)
  have eq : allWords k (n+1)=(range k).biUnion fam := by
    ext w; rw [mem_allWords,mem_biUnion]
    constructor
    · rintro ⟨hl,hb⟩
      cases w with
      | nil => simp at hl
      | cons a v => exact ⟨a,mem_range.mpr (hb _ (by simp)),mem_image.mpr
          ⟨v,(mem_allWords ..).mpr ⟨by simpa using hl,fun b hm => hb b (List.mem_cons_of_mem _ hm)⟩,rfl⟩⟩
    · rintro ⟨a,ha,hm⟩; obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      obtain ⟨hl,hb⟩ := (mem_allWords ..).mp hv
      exact ⟨by simp [hl],fun b h => (List.mem_cons.mp h).elim (fun e => e ▸ mem_range.mp ha) (hb b)⟩
  have hd : (range k).toSet.PairwiseDisjoint fam := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro w ha hb
    obtain ⟨_,_,h⟩ := mem_image.mp ha; obtain ⟨_,_,h'⟩ := mem_image.mp hb
    exact ne (List.cons.inj (h.trans h'.symm)).1
  rw [eq,sum_biUnion hd]
  apply sum_congr rfl; intro a _; exact sum_image (fun _ _ _ _ e => (List.cons.inj e).2)

theorem allWords_zero (k : ℕ) : allWords k 0={[]} := by
  ext w; cases w <;> simp [mem_allWords]
theorem allWords_card (k n : ℕ) : (allWords k n).card=k^n := by
  induction n with
  | zero => simp [allWords_zero]
  | succ n ih =>
    have h := allWords_sum (fun _ => (1:ℕ)) k n
    simpa [ih,pow_succ,Nat.mul_comm] using h

theorem unary_words (n : ℕ) : allWords 1 n={List.replicate n 0} := by
  ext w; rw [mem_allWords,mem_singleton,List.eq_replicate_iff]
  constructor
  · rintro ⟨h,hb⟩; exact ⟨h,fun b hm => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hb b hm))⟩
  · rintro ⟨h,hb⟩; exact ⟨h,fun b hm => by rw [hb b hm]; decide⟩

def bits (a n s : ℕ) : ℕ := ∑ w∈allWords 2 n, if rises a w=s then 1 else 0

theorem bits_exact (n s : ℕ) : bits 0 n s=(n+1).choose (2*s) ∧
    bits 1 n s=(n+1).choose (2*s+1) := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => simp only [bits,allWords_zero,sum_singleton,rises]; decide
    | succ s =>
      have h : 1<2*(s+1) := by omega
      simp only [bits,allWords_zero,sum_singleton,rises]
      simp [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (by omega : 1<2*(s+1)+1)]
  | succ n ih =>
    have rec0 (s : ℕ) : bits 0 (n+1) s=bits 0 n s+
        (if s=0 then 0 else bits 1 n (s-1)) := by
      unfold bits; rw [allWords_sum,show 2=1+1 by rfl,sum_range_succ,sum_range_one]
      by_cases h : s=0
      · simp [rises,h]
      · simp only [rises,lt_self_iff_false,if_false,Nat.zero_add,zero_lt_one,if_true,h]
        simp_rw [show ∀ m : ℕ, 1+m=s ↔ m=s-1 by omega]
    have rec1 : bits 1 (n+1) s=bits 0 n s+bits 1 n s := by
      unfold bits; rw [allWords_sum,show 2=1+1 by rfl,sum_range_succ,sum_range_one]
      simp [rises]
    constructor
    · rw [rec0,(ih s).1]
      cases s with
      | zero => simp
      | succ s =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,(ih s).2]
        rw [show 2*(s+1)=(2*s+1)+1 by omega,Nat.choose_succ_succ (n+1) (2*s+1),Nat.add_comm]
    · rw [rec1,(ih s).1,(ih s).2,Nat.choose_succ_succ (n+1) (2*s)]

/-- The generating function of nonempty binary prefixes with s≥1 rises
is X^(2s)/(1-X)^(2s+1). Length L has coefficient choose L (2s). -/
theorem binary_prefix_series (s : ℕ) (hs : 0<s) :
    PowerSeries.mk (fun L => (match L with | 0 => 0 | n+1 => (bits 0 n s:ℚ))) =
    (PowerSeries.X : PowerSeries ℚ)^(2*s)*(PowerSeries.invOneSubPow ℚ (2*s+1)).val := by
  apply PowerSeries.ext
  intro L
  rw [PowerSeries.coeff_mk,PowerSeries.coeff_X_pow_mul']
  cases L with
  | zero => simp [Nat.ne_of_gt hs]
  | succ n =>
    change (bits 0 n s:ℚ)=_
    rw [(bits_exact n s).1]
    by_cases h : 2*s≤n+1
    · simp [h,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
        show 2*s+(n+1-2*s)=n+1 by omega]
    · simp [h,Nat.choose_eq_zero_of_lt (by omega : n+1<2*s)]

end
end AscentAvoidance.Records
