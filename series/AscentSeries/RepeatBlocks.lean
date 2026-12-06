import AscentSeries.ListCodes
namespace AscentAvoidance.Growth
open Finset FirstRank
noncomputable section

inductive Tag where | zero | fresh | back | old
  deriving DecidableEq
inductive Token where | zero | fresh | back (offset : ℕ) | old (value : ℕ)
  deriving DecidableEq

def Token.tag : Token → Tag
  | .zero => .zero | .fresh => .fresh | .back _ => .back | .old _ => .old
def Token.offset? : Token → Option ℕ
  | .back i => some i | _ => none
def Token.value? : Token → Option ℕ
  | .old z => some z | _ => none

def symbol (past : Finset ℕ) (earlier : List ℕ) (z : ℕ) : Token :=
  if z=0 then .zero else if z ∈ earlier then .back (earlier.idxOf z)
  else if z ∈ past then .old z else .fresh

def readRow (past : Finset ℕ) (earlier : List ℕ) : List ℕ → List Token
  | [] => []
  | z::xs => symbol past earlier z :: readRow past (z::earlier) xs

def tags (r : List Token) := r.map Token.tag
def refs (r : List Token) := r.filterMap Token.offset?
def external (r : List Token) := r.filterMap Token.value?

theorem streams_recover (r s : List Token) (ht : tags r=tags s)
    (hb : refs r=refs s) (he : external r=external s) : r=s := by
  induction r generalizing s with
  | nil => cases s <;> simp_all [tags]
  | cons a r ih =>
    cases s with
    | nil => simp [tags] at ht
    | cons b s =>
      cases a <;> cases b <;>
        simp_all [tags,refs,external,Token.tag,Token.offset?,Token.value?]
      all_goals exact ih _ rfl rfl rfl

private theorem token_stats (r : List Token) :
    (refs r).length = (tags r).count .back ∧ (external r).length = (tags r).count .old ∧
    (refs r).length+(external r).length+(tags r).count .fresh ≤ r.length := by
  induction r with
  | nil => simp [tags,refs,external]
  | cons a r ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    cases a <;> simp [tags,refs,external,Token.tag,Token.offset?,Token.value?,List.count_cons] at * <;> omega

theorem row_stats (past : Finset ℕ) (earlier xs : List ℕ) (hz : 0∈past) :
    let r := readRow past earlier xs
    (tags r).length=xs.length ∧
    (refs r).length = (tags r).count .back ∧
    (external r).length = (tags r).count .old ∧
    (tags r).count .fresh + oldSteps (past∪earlier.toFinset) xs = xs.length ∧
    (refs r).length+(external r).length ≤ oldSteps (past∪earlier.toFinset) xs ∧
    ∀ i∈refs r, i < earlier.length+xs.length := by
  have hlen : (readRow past earlier xs).length = xs.length := by
    induction xs generalizing earlier with
    | nil => rfl
    | cons z xs ih => simp [readRow,ih]
  have hfresh : (tags (readRow past earlier xs)).count .fresh +
      oldSteps (past∪earlier.toFinset) xs = xs.length := by
    clear hlen
    induction xs generalizing earlier with
    | nil => simp [tags,readRow,oldSteps]
    | cons z xs ih =>
      have ht := ih (z::earlier)
      have eq : past∪(z::earlier).toFinset = insert z (past∪earlier.toFinset) := by
        ext; simp [or_assoc,or_left_comm]
      rw [eq] at ht
      have fresh : (symbol past earlier z).tag = .fresh ↔ z∉past∪earlier.toFinset := by
        by_cases h₁ : z=0
        · subst z; simp [symbol,Token.tag,hz]
        · by_cases h₂ : z∈earlier <;> by_cases h₃ : z∈past <;> simp [symbol,Token.tag,h₁,h₂,h₃]
      change ((symbol past earlier z).tag :: tags (readRow past (z::earlier) xs)).count .fresh +
        ((if z∈past∪earlier.toFinset then 1 else 0)+_) = xs.length+1
      by_cases hm : z∈past∪earlier.toFinset
      · have hn : (symbol past earlier z).tag ≠ .fresh := fun e => fresh.mp e hm
        have hh : insert z (past∪earlier.toFinset)=past∪earlier.toFinset := insert_eq_of_mem hm
        rw [hh] at ht
        simp [List.count_cons,hm,hn]; omega
      · simp only [fresh.mpr hm,List.count_cons_self,if_neg hm,zero_add]; omega
  have bounds : ∀ i∈refs (readRow past earlier xs), i<earlier.length+xs.length := by
    clear hlen hfresh
    induction xs generalizing earlier with
    | nil => simp [refs,readRow]
    | cons z xs ih =>
      have ht := ih (z::earlier)
      intro i hi
      have hi' : i ∈ refs (readRow past (z::earlier) xs) →
          i<earlier.length+(z::xs).length := by
        intro hm; have := ht i hm; simp only [List.length_cons] at *; omega
      by_cases h₁ : z=0
      · exact hi' (by simpa [refs,readRow,symbol,h₁,Token.offset?] using hi)
      · by_cases h₂ : z∈earlier
        · simp [refs,readRow,symbol,h₁,h₂,Token.offset?] at hi
          rcases hi with rfl | hi
          · have hh := List.idxOf_lt_length_iff.mpr h₂; simp only [List.length_cons]; omega
          · exact hi' (by simpa [refs,Token.offset?] using hi)
        · by_cases h₃ : z∈past <;>
            exact hi' (by simpa [refs,readRow,symbol,h₁,h₂,h₃,Token.offset?] using hi)
  obtain ⟨hb,he,hu⟩ := token_stats (readRow past earlier xs)
  exact ⟨by simpa [tags] using hlen,hb,he,hfresh,by omega,bounds⟩

theorem external_info (past : Finset ℕ) (earlier xs : List ℕ) :
    let v := external (readRow past earlier xs)
    v.Sublist xs ∧ v.Nodup ∧ ∀ a∈v, 0<a ∧ a∈past ∧ a∉earlier := by
  induction xs generalizing earlier with
  | nil => simp [external,readRow]
  | cons z xs ih =>
    obtain ⟨hs,hn,hm⟩ := ih (z::earlier)
    let v := external (readRow past (z::earlier) xs)
    have no : z∉v := fun h => (hm z h).2.2 (List.mem_cons_self ..)
    have keep {a} (h : a∈v) : 0<a ∧ a∈past ∧ a∉earlier :=
      ⟨(hm a h).1,(hm a h).2.1,fun he => (hm a h).2.2 (List.mem_cons_of_mem _ he)⟩
    by_cases out : z≠0 ∧ z∉earlier ∧ z∈past
    · change _ ∧ _ ∧ _
      have ev : external (readRow past earlier (z::xs)) = z::v := by simp [v,external,readRow,symbol,out.1,out.2.1,out.2.2,Token.value?]
      rw [ev]
      refine ⟨hs.cons₂ z,List.nodup_cons.mpr ⟨no,hn⟩,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨Nat.pos_of_ne_zero out.1,out.2.2,out.2.1⟩
      · exact keep h
    · have ev : external (readRow past earlier (z::xs)) = v := by
        by_cases h₁ : z=0 <;> by_cases h₂ : z∈earlier <;> by_cases h₃ : z∈past <;>
          simp_all [readRow,symbol,external,Token.value?,v]
      rw [ev]; exact ⟨hs.cons z,hn,fun _ h => keep h⟩

theorem symbol_fresh (past : Finset ℕ) (earlier : List ℕ) (z : ℕ) (hz : 0∈past) :
    symbol past earlier z = .fresh ↔ z∉past∪earlier.toFinset := by
  by_cases h₁ : z=0 <;> by_cases h₂ : z∈earlier <;> by_cases h₃ : z∈past <;>
    simp_all [symbol]

theorem symbol_determines_old {past : Finset ℕ} {earlier : List ℕ} {a b : ℕ}
    (same : symbol past earlier a=symbol past earlier b)
    (old : symbol past earlier a ≠ .fresh) : a=b := by
  by_cases a0 : a=0 <;> by_cases b0 : b=0 <;> by_cases ha : a∈earlier <;>
    by_cases hb : b∈earlier <;> by_cases h₁ : a∈past <;> by_cases h₂ : b∈past <;>
    simp_all [symbol]
  all_goals exact (List.idxOf_inj (by assumption) (by assumption)).mp (by assumption)

theorem recover_row {p : Finset ℕ} (hz : 0∈p) {u v w : List ℕ} {W l e}
    (h₁ : boundedRanks W (p ∪ u.toFinset) v) (h₂ : boundedRanks W (p∪u.toFinset) w)
    (ht : readRow p u v=readRow p u w)
    (hk : keys W (p∪u.toFinset) l e v=keys W (p∪u.toFinset) l e w) : v=w := by
  induction v generalizing u w l e with
  | nil => cases w <;> simp_all [readRow]
  | cons a v ih =>
    cases w with
    | nil => simp [readRow] at ht
    | cons b w =>
      obtain ⟨he,ht⟩ := List.cons.inj ht
      obtain ⟨ha,h₁⟩ := h₁
      obtain ⟨hb,h₂⟩ := h₂
      have hab : a=b := by
        by_cases e' : symbol p u a = .fresh
        · have hma := (symbol_fresh p u a hz).mp e'
          have hmb := (symbol_fresh p u b hz).mp (he ▸ e')
          simp only [keys,if_neg hma,if_neg hmb,List.cons.injEq] at hk
          have hh := congrArg (· % W) hk.1
          simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hh
          exact missing_inj hma hmb hh
        · exact symbol_determines_old he e'
      subst b
      have hu : p∪(a::u).toFinset=insert a (p∪u.toFinset) := by ext; simp [or_assoc,or_left_comm]
      congr 1
      apply ih (u := a::u) (l := a) (e := e+cost l a)
      · rwa [hu]
      · rwa [hu]
      · exact ht
      · rw [hu]
        by_cases h : a∈p∪u.toFinset
        · simpa [keys,h] using hk
        · simpa [keys,h] using hk

def rows (p : List ℕ) : List (List ℕ) → List (List Token)
  | [] => []
  | r::rs => readRow (insert 0 p.toFinset) [] r :: rows (p++r) rs

theorem ext_drop_free {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (p r t : List ℕ) (good : ¬ Forbidden mode (0::(p++r++t))) :
    ¬ DropTriple (external (readRow (insert 0 p.toFinset) [] r)) := by
  obtain ⟨sub,_,hmem⟩ := external_info (insert 0 p.toFinset) [] r
  rintro ⟨a,b,c,hab,hbc,htr⟩
  have ha := hmem a (htr.subset (by simp))
  have old : a∈p := by simpa [ne_of_gt ha.1] using ha.2.1
  have hs : [b,c,a].Sublist r := htr.trans sub
  have all := ((List.singleton_sublist.mpr old).append hs).trans (List.sublist_append_left _ t)
  have first : Forbidden .first (0::(p++r++t)) :=
    ⟨a,b,c,a,hab,hbc,by simp [endings],all.cons 0⟩
  have hs' := ((List.Sublist.refl [c,a]).cons b).trans hs
  have middle : Forbidden .middle (0::(p++r++t)) :=
    ⟨0,a,c,a,ha.1,lt_trans hab hbc,by simp [endings],
      (((List.singleton_sublist.mpr old).append hs').trans (List.sublist_append_left _ t)).cons₂ 0⟩
  rcases hm with rfl | rfl | rfl
  · exact good first
  · exact good middle
  · exact good ((both_iff _).mpr (.inl first))

end
end AscentAvoidance.Growth
