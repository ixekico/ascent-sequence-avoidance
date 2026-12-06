import AscentAvoidance.Structure
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card

/-! Standardized positive record blocks of the 0121 manuscript. Internally
their alphabet is 0,...,j. Here 0 denotes the minimum of the block, not
an optional zero in the original ascent sequence. -/
namespace AscentAvoidance.Blocks

def Obstruction (w : List ℕ) := ∃ a b, a < b ∧ [a,b,a].Sublist w
def Bare (j : ℕ) (w : List ℕ) := w.head? = some j ∧ (∀ a ∈ w, a ≤ j) ∧
    (∀ a, a ≤ j → a ∈ w) ∧ ¬ Obstruction w

def raiseWord (w : List ℕ) := w.map Nat.succ
def strip : List ℕ → List ℕ
  | [] => []
  | 0::w => strip w
  | (a+1)::w => a::strip w

@[simp] theorem strip_append (u v : List ℕ) : strip (u++v) = strip u ++ strip v := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [strip,ih]

@[simp] theorem strip_raise (u : List ℕ) : strip (raiseWord u) = u := by
  induction u <;> simp_all [raiseWord,strip]

@[simp] theorem strip_zeros (n : ℕ) : strip (List.replicate n 0) = [] := by
  induction n <;> simp_all [strip,List.replicate_succ]

@[simp] theorem raise_strip {u : List ℕ} (hu : 0 ∉ u) : raiseWord (strip u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | zero => simp at hu
    | succ a =>
      have h : 0 ∉ u := fun hm => hu (List.mem_cons_of_mem _ hm)
      simpa [strip,raiseWord] using congrArg ((a+1) :: ·) (ih h)

theorem raise_sublist (p w : List ℕ) :
    (raiseWord p).Sublist w ↔ p.Sublist (strip w) := by
  induction w generalizing p with
  | nil => cases p <;> simp [raiseWord,strip]
  | cons b w ih =>
    cases p with
    | nil => simp [raiseWord]
    | cons a p =>
      change ((a+1) :: raiseWord p).Sublist (b::w) ↔ _
      rw [sublist_cons_cases]
      cases b with
      | zero => simpa [strip] using ih (a::p)
      | succ b =>
        change ((raiseWord (a::p)).Sublist w ∨ a+1=b+1 ∧ (raiseWord p).Sublist w) ↔ _
        rw [ih,ih, Nat.succ.injEq]
        exact (sublist_cons_cases (a := a) (b := b)).symm

@[simp] theorem mem_strip (a : ℕ) (w : List ℕ) : a ∈ strip w ↔ a+1 ∈ w := by
  simpa [raiseWord] using (raise_sublist [a] w).symm

theorem obstruction_strip {w : List ℕ} (h : Obstruction (strip w)) : Obstruction w := by
  obtain ⟨a,b,hab,hs⟩ := h
  exact ⟨a+1,b+1,by omega,(raise_sublist _ _).mpr hs⟩

theorem zero_run (w : List ℕ) (hw : 0 ∈ w) (good : ¬ Obstruction w) :
    ∃ pre post k, 0 ∉ pre ∧ 0 ∉ post ∧ 0 < k ∧ w = pre ++ List.replicate k 0 ++ post := by
  induction w with
  | nil => simp at hw
  | cons a w ih =>
    have htail : ¬ Obstruction w := by
      rintro ⟨u,b,hub,h⟩
      exact good ⟨u,b,hub,h.cons a⟩
    by_cases hm : 0 ∈ w
    · obtain ⟨pre,post,k,hp,hq,hk,he⟩ := ih hm htail
      by_cases ha : a=0
      · subst a
        have hempty : pre=[] := by
          cases pre with
          | nil => rfl
          | cons b pre =>
            exfalso
            have hb : 0 < b := Nat.pos_of_ne_zero (fun he => hp (by simp [he]))
            obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
            have hs : [b,0].Sublist w := by
              rw [he]
              apply List.Sublist.cons₂
              have hm' : 0 ∈ (pre++List.replicate (k'+1) 0)++post := by simp [List.replicate_succ]
              exact List.singleton_sublist.mpr hm'
            exact good ⟨0,b,hb,hs.cons₂ 0⟩
        subst pre
        exact ⟨[],post,k+1,by simp,hq,by omega,by simp [he,List.replicate_succ]⟩
      · exact ⟨a::pre,post,k,by simp [Ne.symm ha,hp],hq,hk,by simp [he]⟩
    · have ha : a=0 := by simpa [hm,eq_comm] using hw
      exact ⟨[],w,1,by simp,hm,by decide,by simp [ha]⟩

def insertRun (w : List ℕ) (slot k : ℕ) :=
  raiseWord (w.take slot) ++ List.replicate k 0 ++ raiseWord (w.drop slot)

@[simp] theorem strip_insert (w : List ℕ) (s k : ℕ) : strip (insertRun w s k) = w := by
  simp [insertRun]

@[simp] theorem insert_length (w : List ℕ) (s k : ℕ) :
    (insertRun w s k).length = w.length+k := by
  simp [insertRun,raiseWord]; omega

theorem insert_avoids {w : List ℕ} (good : ¬ Obstruction w) (s k : ℕ) :
    ¬ Obstruction (insertRun w s k) := by
  rintro ⟨a,b,hab,h⟩
  cases a with
  | succ a =>
    obtain ⟨b',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    have hs := (raise_sublist [a,b',a] (insertRun w s k)).mp h
    exact good ⟨a,b',by omega,by simpa using hs⟩
  | zero =>
    have hn (u : List ℕ) : 0 ∉ raiseWord u := by
      intro hm
      obtain ⟨a,_,he⟩ := List.mem_map.mp hm
      omega
    have hpre := hn (w.take s)
    have hpost := hn (w.drop s)
    rw [insertRun,List.append_assoc,skip_prefix _ hpre] at h
    have hz := (skip_suffix (p := [0,b]) _ hpost).mp h
    have hm := List.eq_of_mem_replicate (hz.subset (by simp : b ∈ [0,b,0]))
    omega

theorem bare_insert {j : ℕ} {w : List ℕ} (h : Bare j w)
    (s k : ℕ) (hs : 0<s) (hs' : s≤w.length) (hk : 0<k) :
    Bare (j+1) (insertRun w s k) := by
  obtain ⟨head,bound,surj,good⟩ := h
  refine ⟨?_,?_,?_,insert_avoids good _ _⟩
  · cases w with
    | nil => simp at head
    | cons a w =>
      simp only [List.head?_cons,Option.some.injEq] at head
      subst a
      cases s with
      | zero => omega
      | succ s => simp [insertRun,raiseWord]
  · intro a ha
    cases a with
    | zero => omega
    | succ a =>
      have hh := (mem_strip a _).mpr ha
      rw [strip_insert] at hh
      exact Nat.succ_le_succ (bound _ hh)
  · intro a ha
    cases a with
    | zero =>
      obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp [insertRun,List.replicate_succ]
    | succ a =>
      apply (mem_strip a _).mp
      rw [strip_insert]
      exact surj _ (by omega)

theorem bare_strip {j : ℕ} {w : List ℕ} (h : Bare (j+1) w) : Bare j (strip w) := by
  obtain ⟨head,bound,surj,good⟩ := h
  refine ⟨?_,?_,?_,fun hs => good (obstruction_strip hs)⟩
  · cases w with
    | nil => simp at head
    | cons a w =>
      have he : a=j+1 := by simpa using head
      simp [he,strip]
  · intro a ha
    have := bound _ ((mem_strip a _).mp ha); omega
  · intro a ha
    exact (mem_strip a _).mpr (surj _ (by omega))

def firstZero : List ℕ → ℕ
  | [] => 0
  | a::xs => if a=0 then 0 else 1+firstZero xs

theorem firstZero_raise_append (u v : List ℕ) :
    firstZero (raiseWord u++v) = u.length+firstZero v := by
  induction u with
  | nil => simp [raiseWord]
  | cons a u ih =>
    change 1+firstZero (raiseWord u++v) = _
    rw [ih]; simp; omega

theorem firstZero_insert (w : List ℕ) (s k : ℕ) (hs : s≤w.length) (hk : 0<k) :
    firstZero (insertRun w s k) = s := by
  obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [insertRun,List.append_assoc,firstZero_raise_append,List.replicate_succ,firstZero,hs]

theorem bare_factor {j : ℕ} {w : List ℕ} (h : Bare (j+1) w) :
    ∃ s k, 0<s ∧ s≤(strip w).length ∧ 0<k ∧ w = insertRun (strip w) s k := by
  obtain ⟨pre,post,k,hp,hq,hk,he⟩ := zero_run w (h.2.2.1 _ (Nat.zero_le _)) h.2.2.2
  have hpre : pre ≠ [] := by
    intro e
    obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have := h.1
    simp [he,e,List.replicate_succ] at this
  have hh : strip w = strip pre ++ strip post := by simp [he]
  have len : (strip pre).length = pre.length := by
    have he' := congrArg List.length (raise_strip hp)
    simpa [raiseWord] using he'
  refine ⟨pre.length,k,by cases pre <;> simp_all,by rw [hh,List.length_append,len]; omega,hk,?_⟩
  rw [insertRun,hh,← len,List.take_left,List.drop_left,raise_strip hp,raise_strip hq,he]

end AscentAvoidance.Blocks
