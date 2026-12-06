import AscentSeries.GrowthWords
import Mathlib.Data.List.Sort

/-! Rank the first occurrence of a digit among the still unused integers.
During any strictly increasing run these ranks are weakly increasing. -/
namespace AscentAvoidance.Growth
open Finset FirstRank
noncomputable section

def missing (S : Finset ℕ) (z : ℕ) := ((range z) \ S).card

theorem missing_mono (S : Finset ℕ) {u v : ℕ} (h : u≤v) : missing S u ≤ missing S v :=
  card_le_card (sdiff_subset_sdiff (range_mono h) (Subset.rfl))

theorem missing_inj {S : Finset ℕ} {a b : ℕ} (ha : a∉S) (hb : b∉S)
    (he : missing S a = missing S b) : a=b := by
  have strict {i j : ℕ} (hi : i∉S) (h : i<j) : missing S i < missing S j := by
    apply card_lt_card
    apply Finset.ssubset_iff_of_subset (sdiff_subset_sdiff (range_mono h.le) Subset.rfl) |>.mpr
    exact ⟨i,by simp [hi,h],by simp [hi,h]⟩
  rcases lt_trichotomy a b with hl | hl | hl
  · have := strict ha hl; omega
  · exact hl
  · have := strict hb hl; omega

theorem missing_insert (S : Finset ℕ) (z : ℕ) : missing (insert z S) z = missing S z := by
  unfold missing
  congr 1
  ext i
  simp only [mem_sdiff,mem_range,mem_insert,not_or]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · exact fun h => ⟨h.1,ne_of_lt h.1,h.2⟩

def oldSteps (S : Finset ℕ) : List ℕ → ℕ
  | [] => 0
  | z::zs => (if z∈S then 1 else 0) + oldSteps (insert z S) zs

def oldMask (S : Finset ℕ) : List ℕ → List (Option ℕ)
  | [] => []
  | z::zs => (if z∈S then some z else none) :: oldMask (insert z S) zs

def keys (W : ℕ) (S : Finset ℕ) (last e : ℕ) : List ℕ → List ℕ
  | [] => []
  | z::zs =>
    let e' := e+cost last z
    let rest := keys W (insert z S) z e' zs
    if z∈S then rest else (e'*W+missing S z)::rest

def boundedRanks (W : ℕ) (S : Finset ℕ) : List ℕ → Prop
  | [] => True
  | z::zs => missing S z < W ∧ boundedRanks W (insert z S) zs

theorem keys_length (W : ℕ) (S : Finset ℕ) (l e : ℕ) (xs : List ℕ) :
    (keys W S l e xs).length+oldSteps S xs = xs.length := by
  induction xs generalizing S l e with
  | nil => rfl
  | cons z xs ih =>
    have hh := ih (insert z S) z (e+cost l z)
    by_cases hz : z∈S <;> simp only [keys,oldSteps,hz,if_true,if_false,List.length_cons] <;> omega

theorem card_final (S : Finset ℕ) (xs : List ℕ) :
    (S∪xs.toFinset).card+oldSteps S xs = S.card+xs.length := by
  induction xs generalizing S with
  | nil => simp [oldSteps]
  | cons z xs ih =>
    have he : S∪(z::xs).toFinset = insert z S ∪ xs.toFinset := by ext; simp [or_assoc,or_left_comm]
    have hh := ih (insert z S)
    by_cases hz : z∈S
    · rw [he,oldSteps,if_pos hz]
      simp only [insert_eq_of_mem hz] at hh ⊢; simp only [List.length_cons]; omega
    · rw [he,oldSteps,if_neg hz,Nat.zero_add]
      rw [card_insert_of_not_mem hz] at hh
      simp only [List.length_cons]; omega

theorem strict_step {S : Finset ℕ} {l B z : ℕ} (sup : S ⊆ range B) (hl : l∈S)
    (hz : z≤B) : insert z S ⊆ range (nextBound l B z) := by
  intro a ha
  have hprev := mem_range.mp (sup hl)
  rcases mem_insert.mp ha with rfl | ha
  · apply mem_range.mpr
    dsimp [nextBound]; split <;> omega
  · have h := mem_range.mp (sup ha); apply mem_range.mpr; dsimp [nextBound]; omega

theorem final_support {S : Finset ℕ} {l B : ℕ} (sup : S⊆range B) (hl : l∈S)
    (xs : List ℕ) (legal : LegalFrom l B xs) :
    S∪xs.toFinset ⊆ range (B+rises l xs) := by
  induction xs generalizing S l B with
  | nil => simpa [rises] using sup
  | cons z xs ih =>
    have h := ih (strict_step sup hl legal.1) (mem_insert_self _ _) legal.2
    have he : S∪(z::xs).toFinset = insert z S ∪ xs.toFinset := by ext; simp [or_assoc,or_left_comm]
    rw [he]; simpa [rises,nextBound,Nat.add_assoc] using h

theorem ranks_sorted {W : ℕ} {S : Finset ℕ} {l B e : ℕ} (xs : List ℕ)
    (sup : S⊆range B) (hl : l∈S) (legal : LegalFrom l B xs)
    (spare : B+1-S.card+oldSteps S xs < W)
    (runBound : e+nonrises l xs < W) :
    boundedRanks W S xs ∧ (keys W S l e xs).Pairwise (· ≤ ·) ∧
    ∀ y∈keys W S l e xs, e*W+missing S l ≤ y ∧ y < W^2 := by
  induction xs generalizing S l B e with
  | nil => simp [boundedRanks,keys]
  | cons z xs ih =>
    have hz := legal.1
    have hb (a) (ha : a≤B+1) : missing S a ≤ B+1-S.card := by
      have h := missing_mono S ha
      simpa [missing,card_sdiff (sup.trans (range_mono (Nat.le_succ B)))] using h
    have hzRank := hb z (by omega)
    have hlRank := hb l (by have := mem_range.mp (sup hl); omega)
    let e' := e+cost l z
    have hr : e'+nonrises z xs<W := by
      change e+(cost l z+nonrises z xs)<W at runBound; dsimp [e']; omega
    have hn : nextBound l B z+1-(insert z S).card+oldSteps (insert z S) xs<W := by
      have hcard := card_le_card sup
      simp only [card_range] at hcard
      by_cases h : z∈S <;> by_cases ht : l<z <;>
        simp [oldSteps,nextBound,h,ht,card_insert_of_not_mem] at spare ⊢ <;> omega
    obtain ⟨hs,hp,hm⟩ := ih (strict_step sup hl hz) (mem_insert_self _ _) legal.2 hn hr
    rw [missing_insert] at hm
    have hsmall : missing S z < W := by omega
    have hlower : e*W+missing S l ≤ e'*W+missing S z := by
      dsimp [e',cost]
      by_cases h : l<z
      · simpa [h] using missing_mono S h.le
      · simp only [if_neg h,Nat.add_mul,one_mul]; omega
    have hupper : e'*W+missing S z < W^2 := by
      have hh := Nat.mul_le_mul_right W (show e'+1 ≤ W by omega)
      rw [Nat.add_mul,one_mul] at hh
      rw [pow_two]; omega
    refine ⟨⟨hsmall,hs⟩,?_,?_⟩
    · by_cases h : z∈S
      · simpa [keys,h] using hp
      · simp only [keys,if_neg h,List.pairwise_cons]
        exact ⟨fun a ha => (hm a ha).1,hp⟩
    · intro y hy
      by_cases h : z∈S
      · have hh := hm y (by simpa [keys,h] using hy)
        exact ⟨hlower.trans hh.1,hh.2⟩
      · simp only [keys,if_neg h,List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨hlower,hupper⟩
        · exact ⟨hlower.trans (hm _ hy).1,(hm _ hy).2⟩

theorem recover_labels {W : ℕ} {S : Finset ℕ} {l e : ℕ} {v w : List ℕ}
    (hv : boundedRanks W S v) (hw : boundedRanks W S w)
    (mask : oldMask S v = oldMask S w) (vals : keys W S l e v = keys W S l e w) : v=w := by
  induction v generalizing S l e w with
  | nil => cases w <;> simp_all [oldMask]
  | cons a v ih =>
    cases w with
    | nil => simp [oldMask] at mask
    | cons b w =>
      obtain ⟨ha,ht⟩ := hv
      obtain ⟨hb,ht'⟩ := hw
      simp only [oldMask,List.cons.injEq] at mask
      obtain ⟨head, tail⟩ := mask
      by_cases h : a∈S <;> by_cases h' : b∈S
      · have eq : a=b := by simpa [h,h'] using head
        subst b; rw [ih ht ht' tail (by simpa [keys,h] using vals)]
      · simp [h,h'] at head
      · simp [h,h'] at head
      · simp only [keys,if_neg h,if_neg h',List.cons.injEq] at vals
        have hr := congrArg (· % W) vals.1
        simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hr
        have eq := missing_inj h h' hr
        subst b; rw [ih ht ht' tail vals.2]

theorem word_keys (xs : List ℕ) (legal : LegalFrom 0 1 xs) :
    let S : Finset ℕ := {0}
    let v := 1+oldSteps S xs
    let ks := keys (v+2) S 0 0 xs
    boundedRanks (v+2) S xs ∧ ks.Pairwise (· ≤ ·) ∧ ∀ y∈ks, y < (v+2)^2 := by
  have hh := final_support (S := {0}) (B := 1) (l := 0) (by simp) (by simp) xs legal
  have hcard := card_le_card hh
  have hshape := card_final ({0}) xs
  simp only [card_range,card_singleton] at hcard hshape
  have hnr := rises_nonrises 0 xs
  have hx := ranks_sorted (e := 0) (W := 1+oldSteps {0} xs+2) xs
    (S := {0}) (B := 1) (l := 0) (by simp) (by simp) legal (by simp) (by omega)
  exact ⟨hx.1,hx.2.1,fun y hy => (hx.2.2 y hy).2⟩

end
end AscentAvoidance.Growth
