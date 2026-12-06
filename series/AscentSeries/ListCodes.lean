import AscentSeries.NewLabels
import AscentSeries.OldOrder
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace AscentAvoidance.Growth
open Finset
noncomputable section

/-- All lists over an alphabet with a prescribed upper bound on length. -/
def shortLists {α : Type*} [DecidableEq α] (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | k+1 => insert [] ((A ×ˢ shortLists A k).image (fun p => p.1 :: p.2))

theorem short_mem {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ) (xs : List α) :
    xs ∈ shortLists A k ↔ xs.length ≤ k ∧ ∀ a∈xs, a∈A := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [shortLists]
  | succ k ih =>
    cases xs with
    | nil => simp [shortLists]
    | cons a xs =>
      simp [shortLists,ih,List.forall_mem_cons,and_comm,and_left_comm]

theorem short_card {α : Type*} [DecidableEq α] (A : Finset α) (k : ℕ) :
    (shortLists A k).card ≤ (A.card+1)^k := by
  induction k with
  | zero => simp [shortLists]
  | succ k ih =>
    let V := A ×ˢ shortLists A k
    have h := card_insert_le ([] : List α) (V.image (fun p => p.1::p.2))
    have hi := card_image_le (s := V) (f := fun p => p.1::p.2)
    have hv : V.card = A.card*(shortLists A k).card := card_product ..
    have hh := Nat.mul_le_mul_left A.card ih
    have hpos : 0<(A.card+1)^k := pow_pos (by omega) _
    change (insert [] (V.image _)).card ≤ _
    rw [pow_succ,Nat.mul_add,Nat.mul_one,Nat.mul_comm _ A.card]
    omega

def stair (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => (x+k)::stair (k+1) xs

theorem stair_mem {k : ℕ} {xs : List ℕ} {z : ℕ} (h : z∈stair k xs) :
    ∃ a∈xs, a+k≤z ∧ z<a+k+xs.length := by
  induction xs generalizing k with
  | nil => simp [stair] at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a,by simp,le_rfl,by simp⟩
    · obtain ⟨b,hb,lo,hi⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,by omega,by simp only [List.length_cons]; omega⟩

theorem stair_sorted {xs : List ℕ} (h : xs.Pairwise (·≤·)) (k : ℕ) :
    (stair k xs).Pairwise (·<·) := by
  induction xs generalizing k with
  | nil => simp [stair]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih ht _⟩
    intro b hb
    obtain ⟨z,hz,lo,_⟩ := stair_mem hb
    have := ha z hz; omega

theorem stair_inj (k : ℕ) : Function.Injective (stair k) := by
  intro xs
  induction xs generalizing k with
  | nil => intro ys h; cases ys <;> simp_all [stair]
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil => simp [stair] at h
    | cons b ys =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj h
      have hb : a=b := by omega
      exact hb ▸ congrArg (b :: ·) (ih (k+1) h₂)

def shapeSet (xs : List ℕ) := (stair 0 xs).toFinset

theorem shape_recover {xs ys : List ℕ} (hx : xs.Pairwise (·≤·)) (hy : ys.Pairwise (·≤·))
    (h : shapeSet xs=shapeSet ys) : xs=ys := by
  have s₁ := stair_sorted hx 0
  have s₂ := stair_sorted hy 0
  have perm := (List.perm_ext_iff_of_nodup (s₁.imp (fun hl => Nat.ne_of_lt hl))
    (s₂.imp (fun hl => Nat.ne_of_lt hl))).mpr (fun a => by
      rw [← List.mem_toFinset,← List.mem_toFinset (a := a) (l := stair 0 ys)]
      change a ∈ shapeSet xs ↔ a ∈ shapeSet ys
      rw [h])
  exact stair_inj 0 (List.eq_of_perm_of_sorted perm (s₁.imp (fun hl => Nat.le_of_lt hl))
    (s₂.imp (fun hl => Nat.le_of_lt hl)))

@[simp] theorem stair_length (k : ℕ) (xs : List ℕ) : (stair k xs).length=xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih => simp [stair,ih]

theorem shape_mem {xs : List ℕ} (h : xs.Pairwise (·≤·)) {B : ℕ} (hb : ∀ x∈xs, x<B) :
    shapeSet xs ∈ (range (B+xs.length)).powersetCard xs.length := by
  rw [mem_powersetCard]
  constructor
  · intro x hx
    obtain ⟨a,ha,_,hi⟩ := stair_mem (List.mem_toFinset.mp hx)
    have := hb _ ha
    exact mem_range.mpr (by omega)
  · exact (List.toFinset_card_of_nodup ((stair_sorted h 0).imp (fun hl => Nat.ne_of_lt hl))).trans
      (stair_length 0 xs)

def divide (B : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | k+1, w => w.take B :: divide B k (w.drop B)

theorem divide_spec (B k : ℕ) (w : List ℕ) (h : w.length≤k*B) :
    (divide B k w).length=k ∧ (divide B k w).flatten=w ∧ ∀ r∈divide B k w, r.length≤B := by
  induction k generalizing w with
  | zero =>
    have hw : w=[] := by simpa using h
    simp [divide,hw]
  | succ k ih =>
    obtain ⟨len,he,hr⟩ := ih (w.drop B) (by simp only [List.length_drop]; rw [Nat.add_mul,one_mul] at h; omega)
    refine ⟨by simp [divide,len],by simp [divide,he],?_⟩
    intro r hm
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · exact hr _ hm

def numbered : List (Finset ℕ) → Finset (ℕ × ℕ)
  | [] => ∅
  | a::as => (a.image fun z => (0,z)) ∪ ((numbered as).image fun p => (p.1+1,p.2))

@[simp] theorem numbered_zero (a : Finset ℕ) (as : List (Finset ℕ)) (z : ℕ) :
    (0,z)∈numbered (a::as) ↔ z∈a := by simp [numbered]

@[simp] theorem numbered_succ (a : Finset ℕ) (as : List (Finset ℕ)) (i z : ℕ) :
    (i+1,z)∈numbered (a::as) ↔ (i,z)∈numbered as := by simp [numbered]

theorem numbered_inj {xs ys : List (Finset ℕ)} (hl : xs.length=ys.length)
    (he : numbered xs=numbered ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have ab : a=b := by ext z; rw [← numbered_zero a xs,he,numbered_zero]
      have ts : numbered xs=numbered ys := by
        ext ⟨i,z⟩; rw [← numbered_succ a xs,he,numbered_succ]
      rw [ab,ih (by simpa using hl) ts]

theorem numbered_card (xs : List (Finset ℕ)) : (numbered xs).card = (xs.map Finset.card).sum := by
  induction xs with
  | nil => simp [numbered]
  | cons a xs ih =>
    rw [numbered,card_union_of_disjoint]
    · rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_image_of_injective _ (fun ⟨i,j⟩ ⟨k,l⟩ h => by simpa using h),ih]; rfl
    · apply Finset.disjoint_left.mpr
      rintro z hz h'
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp h'
      simp at he

theorem numbered_bound (xs : List (Finset ℕ)) (N : ℕ) (h : ∀ s∈xs, s⊆range N) :
    numbered xs ⊆ (range xs.length) ×ˢ range N := by
  induction xs with
  | nil => simp [numbered]
  | cons a xs ih =>
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨by simp,h a (by simp) hz⟩
    · obtain ⟨⟨i,z⟩,hz,rfl⟩ := mem_image.mp hp
      obtain ⟨hi,hz'⟩ := mem_product.mp (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) hz)
      exact mem_product.mpr ⟨mem_range.mpr (by have hy : i<xs.length := mem_range.mp hi; simp; omega),hz'⟩

end
end AscentAvoidance.Growth
