import AscentAvoidance.Counting

/-! Structural results used by the 0120 and joint 0120/0121 manuscripts. -/
namespace AscentAvoidance

theorem forbidden_mono {mode : Mode} {u v : List Nat} (h : u.Sublist v) :
    Forbidden mode u → Forbidden mode v := by
  rintro ⟨a,b,c,z,hab,hbc,he,hs⟩
  exact ⟨a,b,c,z,hab,hbc,he,hs.trans h⟩

private theorem skip_prefix {a : Nat} {p v : List Nat} (u : List Nat) (ha : a ∉ u) :
    (a :: p).Sublist (u ++ v) ↔ (a :: p).Sublist v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.mem_cons,not_or] at ha
    rw [List.cons_append,sublist_cons_cases,ih ha.2]
    simp [ha.1]

private theorem skip_suffix {a : Nat} {p u : List Nat} (v : List Nat) (ha : a ∉ v) :
    (p ++ [a]).Sublist (u ++ v) ↔ (p ++ [a]).Sublist u := by
  rw [← List.reverse_sublist]
  simp only [List.reverse_append]
  change (a :: p.reverse).Sublist (v.reverse ++ u.reverse) ↔ _
  rw [skip_prefix v.reverse (by simpa using ha)]
  have he : a :: p.reverse = (p ++ [a]).reverse := by rw [List.reverse_append]; rfl
  rw [he,List.reverse_sublist]

/-- Alternating occurrences of two distinct positive labels violate 0121. -/
theorem crossing_forces_middle {a b : Nat} {u : List Nat}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (crossing : [a,b,a,b].Sublist u) :
    Forbidden .middle (0::u) := by
  apply (middle_iff_positive_triple _).mpr
  by_cases hab : a < b
  · exact ⟨a,b,ha,hab,(List.sublist_append_left [a,b,a] [b]).trans crossing⟩
  · exact ⟨b,a,hb,by omega,((List.Sublist.refl [b,a,b]).cons a).trans crossing⟩

/-- In the positive word, every entry between two copies of a is at most a.
In particular all copies of its minimum form one contiguous run. -/
theorem between_equal {a : Nat} (ha : 0 < a) (u mid v : List Nat)
    (good : ¬ Forbidden .middle (0 :: (u ++ (a :: (mid ++ (a::v)))))) :
    ∀ b ∈ mid, b ≤ a := by
  intro b hb
  by_cases hba : b ≤ a
  · exact hba
  · have last : [a].Sublist (a :: v) := List.singleton_sublist.mpr (by simp)
    have both := (List.singleton_sublist.mpr hb).append last
    have trip := (both.cons₂ a).trans (List.sublist_append_right u _)
    exact (good ((middle_iff_positive_triple _).mpr ⟨a,b,ha,by omega,trip⟩)).elim

/-- The exact converse at the binary cut. All words here start at zero. -/
theorem binary_cut (u v : List Nat) (low : ∀ a ∈ u, a ≤ 1) (high : ∀ a ∈ v, 2 ≤ a) :
    Forbidden .both ((0 :: u) ++ v) ↔ ∃ a b, a < b ∧ [a,b,a].Sublist v := by
  have low' : ∀ a ∈ 0 :: u, a ≤ 1 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · decide
    · exact low _ h
  constructor
  · rintro ⟨a,b,c,z,hab,hbc,he,hs⟩
    by_cases hlow : z ≤ 1
    · have habs : z ∉ v := by intro hm; have := high _ hm; omega
      have hpre := (skip_suffix (p := [a,b,c]) v habs).mp hs
      have hc := low' c (hpre.subset (by simp))
      omega
    · have hpre : z ∉ 0 :: u := by intro hm; exact hlow (low' _ hm)
      simp [endings] at he
      rcases he with he | he
      · subst z
        have hin := (skip_prefix (0::u) hpre).mp hs
        have removeThird : [a,b,a].Sublist [a,b,c,a] :=
          (((List.Sublist.refl [a]).cons c).cons₂ b).cons₂ a
        exact ⟨a,b,hab,removeThird.trans hin⟩
      · subst z
        have tail := ((List.Sublist.refl [b,c,b]).cons a).trans hs
        exact ⟨b,c,hbc,(skip_prefix (0::u) hpre).mp tail⟩
  · rintro ⟨a,b,hab,hs⟩
    have ha := high a (hs.subset (by simp))
    have hfull : [a,b,a].Sublist (u++v) := hs.trans (List.sublist_append_right _ _)
    exact ⟨0,a,b,a,by omega,hab,by simp [endings],hfull.cons₂ 0⟩

def repeats : List Nat → Nat
  | [] => 0
  | a :: w => (if a ∈ w then 1 else 0) + repeats w

def IncRun (r : List Nat) := r.Pairwise (· < ·)

private theorem repeat_cons_bound (a : Nat) (v : List Nat) :
    repeats (a::v) ≤ 1 + repeats v := by
  simp only [repeats]; split <;> omega

private theorem no_repeats_of_inc {r : List Nat} (hr : IncRun r) : repeats r = 0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨h,ht⟩ := List.pairwise_cons.mp hr
    have ha : a ∉ r := fun hm => (Nat.lt_irrefl _) (h _ hm)
    simp [repeats,ha,ih ht]

private theorem repeats_before_tail (r v : List Nat) (hr : IncRun r)
    (avoid : ¬ Forbidden .first (r++v)) : repeats (r++v) ≤ 2+repeats v := by
  induction r with
  | nil => simp
  | cons a r ih =>
    cases r with
    | nil => have := repeat_cons_bound a v; simpa using (show repeats (a::v) ≤ 2+repeats v by omega)
    | cons b r =>
      cases r with
      | nil => have := repeat_cons_bound a (b::v); have := repeat_cons_bound b v
               change repeats (a::b::v) ≤ _; omega
      | cons c r =>
        obtain ⟨hfirst,hrest⟩ := List.pairwise_cons.mp hr
        have hab := hfirst b (by simp)
        have hbc := (List.pairwise_cons.mp hrest).1 c (by simp)
        have hnot : a ∉ (b::c::r)++v := by
          intro hm
          rcases List.mem_append.mp hm with hrun | hv
          · exact (Nat.lt_irrefl _) (hfirst _ hrun)
          · have hlast := List.singleton_sublist.mpr (List.mem_append_right r hv)
            exact avoid ⟨a,b,c,a,hab,hbc,by simp [endings],((hlast.cons₂ c).cons₂ b).cons₂ a⟩
        have ht : ¬ Forbidden .first ((b::c::r)++v) :=
          fun h => avoid (forbidden_mono ((List.Sublist.refl _).cons a) h)
        change (if a ∈ (b::c::r)++v then 1 else 0) + repeats ((b::c::r)++v) ≤ _
        rw [if_neg hnot,Nat.zero_add]
        exact ih hrest ht

theorem repeats_of_runs (rs : List (List Nat)) (inc : ∀ r ∈ rs, IncRun r)
    (avoid : ¬ Forbidden .first rs.flatten) :
    repeats rs.flatten ≤ 2*(rs.length-1) := by
  induction rs with
  | nil => simp [repeats]
  | cons r rs ih =>
    have hr := inc r (by simp)
    have htail : ∀ s ∈ rs, IncRun s := fun s hs => inc s (List.mem_cons_of_mem _ hs)
    have ha : ¬ Forbidden .first rs.flatten :=
      fun h => avoid (forbidden_mono (List.sublist_append_right r _) h)
    have h₁ := repeats_before_tail r rs.flatten hr avoid
    have h₂ := ih htail ha
    cases rs with
    | nil => simp [no_repeats_of_inc hr]
    | cons t ts =>
      change repeats (r++(t::ts).flatten) ≤ _
      simp only [List.length_cons] at h₂ ⊢
      omega

def nonrises (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: xs => (if a < b then 0 else 1) + nonrises b xs

/-- The first component follows the initial head a in its increasing run. -/
def splitRuns (a : Nat) : List Nat → List Nat × List (List Nat)
  | [] => ([],[])
  | b :: xs =>
    let (t,rs) := splitRuns b xs
    if a < b then (b::t,rs) else ([],(b::t)::rs)

private theorem splitRuns_spec (a : Nat) (xs : List Nat) :
    let (t,rs) := splitRuns a xs
    (a::t)++rs.flatten = a::xs ∧ IncRun (a::t) ∧ (∀ r ∈ rs, IncRun r) ∧
      rs.length = nonrises a xs := by
  induction xs generalizing a with
  | nil => simp [splitRuns,IncRun,nonrises,List.pairwise_cons]
  | cons b xs ih =>
    obtain ⟨t,rs,e⟩ : ∃ t rs, splitRuns b xs = (t,rs) := ⟨_,_,rfl⟩
    have hi := ih b
    rw [e] at hi
    obtain ⟨flat,inc,others,len⟩ := hi
    by_cases h : a < b
    · simp only [splitRuns,e,h,if_true,nonrises,Nat.zero_add]
      refine ⟨congrArg (a :: ·) flat,List.pairwise_cons.mpr ⟨?_,inc⟩,others,len⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact h
      · exact Nat.lt_trans h ((List.pairwise_cons.mp inc).1 _ hm)
    · simp only [splitRuns,e,h,if_false,nonrises,List.flatten_cons,
        List.length_cons,List.cons_append,List.nil_append]
      refine ⟨congrArg (a :: ·) flat,by simp [IncRun,List.pairwise_cons],?_,by omega⟩
      intro r hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact inc
      · exact others _ hm

/-- Each adjacent nonrise pays for at most two repeated occurrences, uniformly
in length. This is the repeat bound in Lemma 2 of the 0120 manuscript. -/
theorem repeats_le_twice_nonrises (a : Nat) (xs : List Nat)
    (h : ¬ Forbidden .first (a::xs)) :
    repeats (a::xs) ≤ 2*nonrises a xs := by
  obtain ⟨t,rs,e⟩ : ∃ t rs, splitRuns a xs = (t,rs) := ⟨_,_,rfl⟩
  have hi := splitRuns_spec a xs
  rw [e] at hi
  obtain ⟨flat,inc,others,len⟩ := hi
  have hf : ((a::t)::rs).flatten = a::xs := flat
  have hall : ∀ r ∈ (a::t)::rs, IncRun r := by
    intro r hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact inc
    · exact others _ hm
  have hb := repeats_of_runs ((a::t)::rs) hall (by simpa only [hf] using h)
  simpa only [hf,List.length_cons,Nat.add_sub_cancel,len] using hb

def lastTwo : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | [a,b] => [a,b]
  | _ :: b :: c :: xs => lastTwo (b::c::xs)

theorem lastTwo_short (r : List Nat) : (lastTwo r).length ≤ 2 := by
  induction r with
  | nil => decide
  | cons b r ih =>
    cases r with
    | nil => simp [lastTwo]
    | cons c r => cases r with
      | nil => simp [lastTwo]
      | cons d r => exact ih

private theorem live_in_lastTwo {w : List Nat} (r : List Nat) {z : Nat} (hr : IncRun r)
    (hsub : r.Sublist w) (hm : z ∈ r) (live : ¬ Pending .first w z) : z ∈ lastTwo r := by
  induction r with
  | nil => simp at hm
  | cons a r ih =>
    cases r with
    | nil => exact hm
    | cons b r => cases r with
      | nil => exact hm
      | cons c r =>
        rcases List.mem_cons.mp hm with he | hm
        · subst z
          have hthree := (((List.nil_sublist r).cons₂ c).cons₂ b).cons₂ a
          have hab := (List.pairwise_cons.mp hr).1 b (by simp)
          have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hr).2).1 c (by simp)
          exact (live ⟨a,b,c,hab,hbc,by simp [endings],hthree.trans hsub⟩).elim
        · exact ih (List.pairwise_cons.mp hr).2 (((List.Sublist.refl _).cons a).trans hsub) hm

private theorem run_sublist_flatten {r : List Nat} {rs : List (List Nat)}
    (h : r ∈ rs) : r.Sublist rs.flatten := by
  induction rs with
  | nil => simp at h
  | cons t ts ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact List.sublist_append_left _ _
    · exact (ih hm).trans (List.sublist_append_right _ _)

private theorem cover_length (rs : List (List Nat)) :
    (rs.flatMap lastTwo).length ≤ 2*rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have := lastTwo_short r
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- Every used digit still available under 0120 occurs in a list of size
at most twice the number of increasing runs. -/
theorem available_used_cover (a : Nat) (xs : List Nat) :
    ∃ cover : List Nat, cover.length ≤ 2*(nonrises a xs+1) ∧
      ∀ z ∈ a::xs, ¬ Pending .first (a::xs) z → z ∈ cover := by
  obtain ⟨t,rs,e⟩ : ∃ t rs, splitRuns a xs = (t,rs) := ⟨_,_,rfl⟩
  have hi := splitRuns_spec a xs
  rw [e] at hi
  obtain ⟨flat,inc,others,len⟩ := hi
  let runs := (a::t)::rs
  have hf : runs.flatten = a::xs := flat
  refine ⟨runs.flatMap lastTwo,by simpa [runs,len] using cover_length runs,?_⟩
  intro z hz live
  have hm : z ∈ runs.flatten := hf.symm ▸ hz
  obtain ⟨r,hr,hz'⟩ := List.mem_flatten.mp hm
  have hi' : IncRun r := (List.mem_cons.mp hr).elim (fun he => he ▸ inc) (others r)
  have hs : r.Sublist (a::xs) := hf ▸ run_sublist_flatten hr
  exact List.mem_flatMap.mpr ⟨r,hr,live_in_lastTwo r hi' hs hz' live⟩

end AscentAvoidance
