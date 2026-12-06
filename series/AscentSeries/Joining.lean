import AscentSeries.Saturation
namespace AscentAvoidance.FirstRank
open Finset Growth
noncomputable section

theorem inc_trace {w l B s f} (rep : Realizes w l B s f) (v : List ℕ) (hi : IncRun v)
    (pool : ∀ z∈v, z≤B ∧ ¬Pending .first w z) :
    ∃ cs, legalTrace s cs ∧ decode s f cs=v := by
  induction v generalizing w l B s f with
  | nil => exact ⟨[],trivial,rfl⟩
  | cons z v ih =>
    have hz := pool z (by simp)
    obtain ⟨c,hc⟩ := (rep.image z).mpr hz.2
    subst z
    have hC := (rep.atMost _).mp hz.1
    obtain ⟨hr,ht⟩ := List.pairwise_cons.mp hi
    have sub (a : ℕ) (ha : a∈v) : a≤nextBound l B (f c) ∧ ¬Pending .first (w++[f c]) a := by
      obtain ⟨hB,hp⟩ := pool a (List.mem_cons_of_mem _ ha)
      refine ⟨by unfold nextBound; omega,?_⟩
      rw [pending_update]
      rintro (h | ⟨b,hab,hbc,_⟩)
      · exact hp h
      · have := hr a ha; omega
    obtain ⟨cs,hl,h⟩ := ih (advance rep c hC) ht sub
    exact ⟨c::cs,⟨hC,hl⟩,by simp [decode,h]⟩

theorem range_inc (n : ℕ) : IncRun (List.range n) := List.pairwise_lt_range
theorem last_range (b l : ℕ) : finalLetter l (List.range (b+1))=b := by
  rw [List.range_succ,final_append]; rfl
theorem range_nonrise (b : ℕ) (last : ℕ) : nonrises last (List.range (b+1))=1 := by
  have le := inc_nonrises (List.range (b+1)) (range_inc (b+1)) last
  rw [List.range_succ_eq_map] at le ⊢
  simp only [nonrises,Nat.not_lt_zero,if_false] at le ⊢
  omega

theorem join_rep (b : ℕ) : Realizes ([b,b+1]++List.range (b+2)) (b+1) (2*b+3)
    (peak 0 0 (b+2)) (fun i => b+i) := by
  let w := [b,b+1]++List.range (b+2)
  have bound (a : ℕ) (hm : a∈w) : a≤b+1 := by
    simp [w,List.mem_range] at hm; omega
  have eqR : List.range (b+2)=List.range b ++ [b,b+1] := by
    rw [List.range_succ,List.range_succ]; simp [List.append_assoc]
  have banned (z : ℕ) : Pending .first w z ↔ z<b := by
    constructor
    · rintro ⟨a,y,t,hay,hyt,he,hs⟩
      have hza : z=a := by simpa [endings] using he
      have := bound t (hs.subset (by simp)); omega
    · intro hz
      have hl : [z].Sublist (List.range b) := List.singleton_sublist.mpr (List.mem_range.mpr hz)
      have ht : [z,b,b+1].Sublist (List.range (b+2)) := by
        rw [eqR]; exact hl.append (.refl [b,b+1])
      exact ⟨z,b,b+1,hz,by omega,by simp [endings],ht.trans (List.sublist_append_right ..)⟩
  refine ⟨fun i j h => Nat.add_lt_add_left h b,?_,?_,?_,rfl,?_,?_,?_⟩
  · intro z; rw [banned]; constructor
    · rintro ⟨i,rfl⟩; omega
    · intro h; exact ⟨z-b,by omega⟩
  · intro k; dsimp [peak]; omega
  · dsimp [peak]; omega
  · intro a ha; have := bound a ha; omega
  · intro i
    simp [peak,List.mem_range]
    omega
  · intro i j
    have eq : belowPair w (b+i) (b+j) ↔ i=0 ∧ 1<j := by
      constructor
      · rintro ⟨a,ha,hj,hsub⟩
        have := bound a (hsub.subset (by simp)); omega
      · rintro ⟨rfl,hj⟩
        exact ⟨b+1,by omega,by omega,by simp [w]⟩
    change _ ↔ belowPair w (b+i) (b+j)
    rw [eq]; simp [peak]; omega

theorem prior_zero_iff (s : State) (cs : List ℕ) :
    priorVisits s cs=0 ↔ ∀ u c v, cs=u++c::v → ¬canonical (finish s u) := by
  induction cs generalizing s with
  | nil => simp [priorVisits]
  | cons a cs ih =>
    constructor
    · intro hz u c v he
      simp only [priorVisits,Nat.add_eq_zero] at hz
      cases u with
      | nil =>
        intro h; have h' : canonical s := h
        simp [h'] at hz
      | cons b u =>
        obtain ⟨rfl,eq⟩ := List.cons.inj he
        exact (ih _).mp hz.2 u c v eq
    · intro h
      have hn : ¬canonical s := h [] a cs rfl
      simp only [priorVisits,if_neg hn,zero_add]
      apply (ih _).mpr
      intro u c v he
      exact h (a::u) c v (by simp [he])

theorem reduced_of_prior_zero {s cs} (h : priorVisits s cs=0) : reduced s cs := by
  induction cs generalizing s with
  | nil => trivial
  | cons c cs ih =>
    simp only [priorVisits,Nat.add_eq_zero] at h
    exact ⟨fun he => by have := h.1; simp [he.1] at this,ih h.2⟩

theorem peak_is_max {w l B s f} (h : Realizes w l B s f) (hc : canonical s) :
    ∀ a∈w, a≤l := by
  obtain ⟨_,eq⟩ := hc
  let b := s.last-1
  let H := upper s
  have hr : Realizes w l B (peak b 0 H) f := eq ▸ h
  have hl := hr.prev
  have hlast : f (b+0+1)=l := hl
  intro z hz
  rw [← hlast]
  exact peak_top (b := b) (g := 0) (h := H) (hlast.symm ▸ hr) z hz

def Join (b : ℕ) (c : ℕ) (cs : List ℕ) :=
  let s := peak b 0 1
  legalTrace s (c::cs) ∧ ¬s.last<c ∧ onlyRises (step s c) cs ∧
    priorVisits (step s c) cs=0 ∧ finish s (c::cs)=peak 0 0 (b+2)

theorem join_exists (b : ℕ) : ∃ c cs, Join b c cs ∧
    decode (peak b 0 1) id (c::cs)=List.range (b+2) := by
  let s := peak b 0 1
  let word := List.range (b+2)
  have rep := art_rep b
  obtain ⟨trace,leg,dec⟩ := inc_trace rep word (range_inc _) (by
    intro z hz
    have h : z<b+2 := List.mem_range.mp hz
    exact ⟨by omega,(rep.image z).mp ⟨z,rfl⟩⟩)
  cases trace with
  | nil => have := congrArg List.length dec; simp [decode,word] at this
  | cons c cs =>
    have hc : c=0 := by
      have := congrArg List.head? dec
      simpa [decode,word,List.range_succ_eq_map] using this
    subst c
    have hr := trace_realizes rep leg
    rw [dec] at hr
    have hn : nonrises (b+1) word = 1 := range_nonrise (b+1) _
    have hs := rises_nonrises (b+1) word
    rw [hn, List.length_range] at hs
    have hfin := hr.1
    change Realizes _ (finalLetter (b+1) word) (b+2+rises (b+1) word) _ _ at hfin
    rw [show finalLetter (b+1) word=b+1 from last_range ..,
      show b+2+rises (b+1) word = 2*b+3 by omega] at hfin
    have hnorm : normalized s := by
      rintro ⟨i,j⟩ hp; simp [s,peak] at hp ⊢; omega
    have hp : normalized (peak 0 0 (b+2)) := by
      rintro ⟨i,j⟩ h; simp [peak] at h ⊢; omega
    have endEq := (realizes_unique hfin (join_rep b) (normalized_finish hnorm _) hp).1
    have no : priorVisits (step s 0) cs=0 := by
      rw [prior_zero_iff]
      intro u a v hsplit can
      have legU : legalTrace s (0::u) := (legalTrace_append s (0::u) (a::v)).mp
        (by simpa [hsplit] using leg) |>.1
      have old := (trace_realizes rep legU).1
      have hmax := peak_is_max old can (b+1) (by simp)
      have decU : decode s id (0::u) = List.range (u.length+1) := by
        have eq := dec
        rw [hsplit] at eq
        change decode s id ((0::u)++(a::v)) = word at eq
        rw [decode_append] at eq
        have cut := congrArg (List.take (u.length+1)) eq
        have hl := congrArg List.length dec
        simp [hsplit,word] at hl
        have hcL : (decode s id (0::u)).length=u.length+1 := by simp
        have takeL := List.take_left (l₁ := decode s id (0::u))
          (l₂ := decode (finish s (0::u)) (finalBook s id (0::u)) (a::v))
        rw [hcL] at takeL
        rw [takeL] at cut
        simpa [List.take_range,word,Nat.min_eq_left (show u.length+1≤b+2 by omega)] using cut
      rw [decU,last_range] at hmax
      have len := congrArg List.length dec
      simp [hsplit,word] at len
      omega
    have ris : onlyRises (step s 0) cs := by
      apply (expense_zero ..).mp
      have h := hr.2
      rw [hn] at h
      change cost s.last 0 + expense (step s 0) cs = 1 at h
      simpa [cost] using h
    exact ⟨0,cs,⟨leg,by omega,ris,no,endEq⟩,dec⟩

end
end AscentAvoidance.FirstRank
