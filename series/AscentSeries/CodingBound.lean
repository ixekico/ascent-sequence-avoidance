import AscentSeries.Encoding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace AscentAvoidance.Growth
open Finset FirstRank
noncomputable section

def side (n : ℕ) := n.sqrt+1

theorem side_facts (n : ℕ) (hn : 0<n) :
    0<side n ∧ n≤side n*side n ∧ side n^2≤4*n ∧ (side n+1)^2≤9*n := by
  have hl := Nat.sqrt_le n
  have hu := Nat.lt_succ_sqrt n
  have hp : 1 ≤ n.sqrt := by simpa using (Nat.sqrt_pos.mpr hn)
  unfold side
  refine ⟨by omega,hu.le,?_,?_⟩ <;>
    nlinarith [Nat.mul_self_le_mul_self (show n.sqrt+1≤2*n.sqrt by omega),
      Nat.mul_self_le_mul_self (show n.sqrt+1+1≤3*n.sqrt by omega)]

theorem bucket_sum (mode : Mode) (hm : mode=.first ∨ mode=.middle ∨ mode=.both) (n : ℕ) :
    count mode (n+1) ≤ ∑ v ∈ range (n+2), ∑ k ∈ range (v+1),
      (menu (n+1) (side (n+1)) v k).card := by
  classical
  let N := n+1
  let B := side N
  let A := (enumerate mode N).toFinset
  let V := fun w : List ℕ => 1+oldSteps {0} w.tail
  let C := fun w : List ℕ => pack B (V w+2) w.tail
  let K := fun w : List ℕ => (C w).2.1.card
  have info (w) (hw : w∈A) :
      ∃ xs, w=0::xs ∧ xs.length=n ∧ LegalFrom 0 1 xs ∧ ¬Forbidden mode (0::xs) := by
    obtain ⟨hl,ha,hg⟩ := (enumerate_spec _ _ _).mp (List.mem_toFinset.mp hw)
    cases w with
    | nil => simp [N] at hl
    | cons a xs => obtain ⟨rfl,hleg⟩ := ha; exact ⟨xs,rfl,by simpa [N] using hl,hleg,hg⟩
  have hs := side_facts N (by dsimp [N]; omega)
  have owned (w) (hw : w∈A) : C w∈menu N B (V w) (K w) ∧ K w≤V w ∧ V w≤N := by
    obtain ⟨xs,rfl,hl,hleg,hg⟩ := info w hw
    simpa [C,V,K,N,hl] using pack_mem hm B xs
      (by rw [hl]; exact (Nat.le_succ n).trans hs.2.1) hleg hg
  have inj {v} (a b) (ha : a∈A) (hb : b∈A) (av : V a=v) (bv : V b=v) (eq : C a=C b) : a=b := by
    obtain ⟨x,rfl,hx,lx,gx⟩ := info a ha
    obtain ⟨y,rfl,hy,ly,gy⟩ := info b hb
    change pack B (V (0::x)+2) x=pack B (V (0::y)+2) y at eq
    rw [av,bv] at eq
    exact congrArg (0 :: ·) (pack_inj hm (by rw [hx]; exact (Nat.le_succ n).trans hs.2.1)
      (by rw [hy]; exact (Nat.le_succ n).trans hs.2.1) lx ly gx gy av bv eq)
  let bucket := fun v k => (A.filter (fun w => V w=v)).filter (fun w => K w=k)
  have size (v k : ℕ) : (bucket v k).card ≤ (menu N B v k).card := by
    apply Finset.card_le_card_of_injOn C
    · intro w hw
      obtain ⟨hw,hk⟩ := mem_filter.mp hw
      obtain ⟨ha,hv⟩ := mem_filter.mp hw
      simpa [← hv,← hk] using (owned w ha).1
    · intro a ha b hb h
      obtain ⟨ha',av⟩ := mem_filter.mp (mem_filter.mp ha).1
      obtain ⟨hb',bv⟩ := mem_filter.mp (mem_filter.mp hb).1
      exact inj a b ha' hb' av bv h
  have countEq : (∑ v ∈ range (N+1), ∑ k ∈ range (v+1), (bucket v k).card) = A.card := by
    calc
      _ = ∑ v ∈ range (N+1), (A.filter (fun w => V w=v)).card := by
        apply sum_congr rfl
        intro v _
        dsimp only [bucket]
        rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
        intro w hw
        obtain ⟨hw,hv⟩ := mem_filter.mp hw
        exact mem_range.mpr (by have := (owned w hw).2.1; omega)
      _ = _ := by
        rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
        intro w hw; exact mem_range.mpr (Nat.lt_succ_iff.mpr (owned w hw).2.2)
  have hs' := Finset.sum_le_sum (s := range (N+1)) (fun v _ =>
    Finset.sum_le_sum (s := range (v+1)) (fun k _ => size v k))
  rw [countEq] at hs'
  simpa [A,count,List.toFinset_card_of_nodup (enumerate_nodup _ _)] using hs'

private theorem choose_blocks (B N k : ℕ) (hn : 0<N) :
    (B*N).choose k ≤ B^k * 2^(N+k) := by
  have ha := Nat.descFactorial_le_pow (B*N) k
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_pow] at ha
  have hb : N^k ≤ (N+1).ascFactorial k :=
    (Nat.pow_le_pow_left (Nat.le_succ N) k).trans (Nat.pow_succ_le_ascFactorial (N+1) k)
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at hb
  have hc := Nat.choose_le_two_pow (N+k) k (by omega)
  apply Nat.le_of_mul_le_mul_left (show k.factorial * ((B*N).choose k) ≤
    k.factorial * (B^k*2^(N+k)) from ?_) (Nat.factorial_pos _)
  calc
    _ ≤ B^k*N^k := ha
    _ ≤ B^k*(k.factorial*(N+k).choose k) := Nat.mul_le_mul_left _ hb
    _ ≤ B^k*(k.factorial*2^(N+k)) := by gcongr
    _ = _ := by ring

private theorem bump_pow (a B : ℕ) (hB : 0<B) : a^B+1 ≤ (2*(a+1))^B := by
  have h₁ : a^B ≤ (a+1)^B := Nat.pow_le_pow_left (by omega) _
  have h₂ : 0 < (a+1)^B := pow_pos (by omega) _
  have h₃ : 2 ≤ 2^B := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤B by omega))
  rw [mul_pow]
  nlinarith only [h₁,h₂,Nat.mul_le_mul_right ((a+1)^B) h₃]

theorem menu_upper (N v k : ℕ) (hn : 0<N) (hv : v≤N) (hk : k≤v) :
    (menu N (side N) v k).card ≤ 2^(64*N)*(side N+1)^v*
      (N+(v+2)^2).choose (N-v) := by
  let B := side N
  obtain ⟨hB,_,area,_⟩ := side_facts N hn
  have tagBound : (shortLists (shortLists tagSet B) B).card ≤ 2^(4*B^2) := by
    calc
      _ ≤ ((shortLists tagSet B).card+1)^B := short_card ..
      _ ≤ ((4+1)^B+1)^B := Nat.pow_le_pow_left
        (Nat.add_le_add_right (by simpa only [tag_card] using short_card tagSet B) 1) _
      _ ≤ ((2*(5+1))^B)^B := Nat.pow_le_pow_left (bump_pow 5 B hB) _
      _ ≤ (((2^4)^B)^B) := Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
      _ = _ := by rw [← pow_mul,← pow_mul]; congr 1; ring
  have bitsBound : (shortLists (shortLists (univ : Finset Bool) (2*B+1)) B).card ≤ 2^(9*B^2) := by
    have cb : (univ : Finset Bool).card=2 := by decide
    calc
      _ ≤ ((shortLists (univ : Finset Bool) (2*B+1)).card+1)^B := short_card ..
      _ ≤ (3^(2*B+1)+1)^B := Nat.pow_le_pow_left
        (Nat.add_le_add_right (by simpa only [cb] using short_card (univ : Finset Bool) (2*B+1)) 1) _
      _ ≤ ((2*(3+1))^(2*B+1))^B := Nat.pow_le_pow_left (bump_pow 3 _ (by omega)) _
      _ = 2^(3*(2*B+1)*B) := by rw [show 2*(3+1)=2^3 by decide,← pow_mul,← pow_mul,Nat.mul_assoc]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left B (show 1≤B by omega)])
  have loc := short_card (range B) (v-k)
  rw [card_range] at loc
  have outer := choose_blocks B N k hn
  have hs : (B+1)^(v-k)*B^k ≤ (B+1)^v := by
    calc
      _ ≤ (B+1)^(v-k)*(B+1)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel hk]
  have hnew : ((v+2)^2+(N-v)).choose (N-v) ≤ (N+(v+2)^2).choose (N-v) :=
    Nat.choose_le_choose _ (by omega)
  have hA : 4*B^2 + 9*B^2 + (N+k) ≤ 64*N := by change B^2≤4*N at area; omega
  change (menu N B v k).card ≤ 2^(64*N)*(B+1)^v*(N+(v+2)^2).choose (N-v)
  simp only [menu,card_product,card_powersetCard,card_range]
  calc
    _ ≤ (2^(4*B^2)*(B+1)^(v-k)) * ((B^k*2^(N+k))*(2^(9*B^2)*(N+(v+2)^2).choose (N-v))) :=
      Nat.mul_le_mul (Nat.mul_le_mul tagBound loc) (Nat.mul_le_mul outer (Nat.mul_le_mul bitsBound hnew))
    _ = 2^(4*B^2+9*B^2+(N+k))*((B+1)^(v-k)*B^k)*(N+(v+2)^2).choose (N-v) := by
      simp only [pow_add]; ring
    _ ≤ 2^(64*N)*(B+1)^v*(N+(v+2)^2).choose (N-v) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hA) hs)
  all_goals exact le_rfl

end
end AscentAvoidance.Growth
