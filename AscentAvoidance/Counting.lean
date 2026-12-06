import AscentAvoidance.Monitor

namespace AscentAvoidance

/-- B is one plus the number of ascents before the proposed next letter. -/
def nextBound (last B z : Nat) := B + (if last < z then 1 else 0)

def LegalFrom : Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | last, B, z :: xs => z ≤ B ∧ LegalFrom z (nextBound last B z) xs

def Ascent : List Nat → Prop
  | [] => True
  | z :: xs => z = 0 ∧ LegalFrom 0 1 xs

def choices (s : Monitor) (B : Nat) :=
  (List.range (B + 1)).filter (fun z => !s.blocked.contains z)

theorem mem_choices {s : Monitor} {B z : Nat} :
    z ∈ choices s B ↔ z ≤ B ∧ z ∉ s.blocked := by
  simp [choices, List.mem_range, Nat.lt_succ_iff]

def extensions (mode : Mode) : Nat → Nat → Nat → Monitor → List (List Nat)
  | 0, _, _, _ => [[]]
  | k+1, last, B, s =>
    (choices s B).flatMap (fun z =>
      (extensions mode k z (nextBound last B z) (s.advance mode z)).map (z :: ·))

theorem mem_extensions_cons {mode : Mode} {k last B z : Nat} {s : Monitor} {v : List Nat} :
    z :: v ∈ extensions mode (k+1) last B s ↔
    z ∈ choices s B ∧ v ∈ extensions mode k z (nextBound last B z) (s.advance mode z) := by
  simp only [extensions, List.mem_flatMap, List.mem_map, List.cons.injEq]
  constructor
  · rintro ⟨_, hz, _, hv, rfl, rfl⟩
    exact ⟨hz,hv⟩
  · rintro ⟨hz,hv⟩
    exact ⟨z,hz,v,hv,rfl,rfl⟩

theorem extensions_spec (mode : Mode) (k : Nat) :
    ∀ (p v : List Nat) (last B : Nat) (s : Monitor),
    Represents mode p s → ¬ Forbidden mode p →
    (v ∈ extensions mode k last B s ↔
      v.length = k ∧ LegalFrom last B v ∧ ¬ Forbidden mode (p ++ v)) := by
  induction k with
  | zero =>
    intro p v last B s hs good
    cases v <;> simp [extensions, LegalFrom, good]
  | succ k ih =>
    intro p v last B s hs good
    cases v with
    | nil => simp [extensions, LegalFrom]
    | cons z v =>
      rw [mem_extensions_cons, mem_choices]
      constructor
      · rintro ⟨⟨hb,hfree⟩,ht⟩
        have hp : ¬ Forbidden mode (p ++ [z]) := by
          rw [forbidden_snoc]
          exact fun h => h.elim good (fun h' => hfree ((hs.blocked z).mpr h'))
        obtain ⟨len,legal,avoid⟩ := (ih _ v z _ _ (hs.advance z) hp).mp ht
        exact ⟨by simp [len],⟨hb,legal⟩,by simpa using avoid⟩
      · rintro ⟨len,⟨hb,legal⟩,avoid⟩
        have hp : ¬ Forbidden mode (p ++ [z]) := by
          intro h
          exact avoid (by simpa using forbidden_append h v)
        have hfree : z ∉ s.blocked :=
          fun h => hp (forbidden_snoc.mpr (.inr ((hs.blocked z).mp h)))
        exact ⟨⟨hb,hfree⟩,(ih _ v z _ _ (hs.advance z) hp).mpr
          ⟨by simpa using len,legal,by simpa using avoid⟩⟩

theorem extensions_nodup (mode : Mode) (k : Nat) :
    ∀ last B s, (extensions mode k last B s).Nodup := by
  induction k with
  | zero => simp [extensions]
  | succ k ih =>
    intro last B s
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact (ih a (nextBound last B a) (s.advance mode a)).map
        (a :: ·) (fun _ _ h eq => h (List.cons.inj eq).2)
    · have distinct : (choices s B).Nodup := List.nodup_range.filter _
      apply distinct.imp
      intro a b h x hx y hy eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact h (List.cons.inj eq).1

def enumerate (mode : Mode) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (extensions mode n 0 1 (Monitor.empty.advance mode 0)).map (0 :: ·)

theorem singleton_good (mode : Mode) : ¬ Forbidden mode [0] := by
  intro ⟨a,b,c,z,_,_,_,h⟩
  have := h.length_le
  simp at this

/-- Soundness and completeness against the literal four-position definition,
for every length and each of the four choices of forbidden patterns. -/
theorem enumerate_spec (mode : Mode) (n : Nat) (w : List Nat) :
    w ∈ enumerate mode n ↔ w.length = n ∧ Ascent w ∧ ¬ Forbidden mode w := by
  cases n with
  | zero => cases w <;> simp [enumerate, Ascent, Forbidden]
  | succ n =>
    cases w with
    | nil => simp [enumerate]
    | cons z v =>
      have rep : Represents mode [0] (Monitor.empty.advance mode 0) :=
        (represents_empty mode).advance 0
      simp only [enumerate, List.mem_map, List.cons.injEq, List.length_cons,
        Nat.succ.injEq, Ascent]
      constructor
      · rintro ⟨_,ht,rfl,rfl⟩
        obtain ⟨len,legal,h⟩ := (extensions_spec mode n _ _ 0 1 _ rep (singleton_good mode)).mp ht
        exact ⟨len,⟨rfl,legal⟩,h⟩
      · rintro ⟨len,⟨rfl,legal⟩,avoid⟩
        exact ⟨v,(extensions_spec mode n _ _ 0 1 _ rep (singleton_good mode)).mpr
          ⟨len,legal,avoid⟩,rfl,rfl⟩

theorem enumerate_nodup (mode : Mode) (n : Nat) : (enumerate mode n).Nodup := by
  cases n with
  | zero => simp [enumerate]
  | succ n =>
    exact (extensions_nodup mode n 0 1 (Monitor.empty.advance mode 0)).map
      (0 :: ·) (fun _ _ h eq => h (List.cons.inj eq).2)

def count (mode : Mode) (n : Nat) : Nat := (enumerate mode n).length

theorem high_pair_has_one {c : Nat} (hc : 2 ≤ c) (v : List Nat)
    (legal : LegalFrom 0 1 v) (h : [c,c].Sublist v) : [1,c,c].Sublist v := by
  induction v with
  | nil => simp at h
  | cons z v ih =>
    have hz := legal.1
    have hcc : [c,c].Sublist v := (sublist_cons_cases.mp h).elim id (fun e => by omega)
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · exact (ih (by simpa [nextBound] using legal.2) hcc).cons 0
    · exact hcc.cons₂ 1

/-- Every value at least two can occur at most once in a 0122-avoider. -/
theorem high_iff_repeat (w : List Nat) (h : Ascent w) :
    Forbidden .high w ↔ ∃ c, 2 ≤ c ∧ [c,c].Sublist w := by
  constructor
  · rintro ⟨a,b,c,z,hab,hbc,he,hs⟩
    have he' : z = c := by simpa [endings] using he
    subst z
    exact ⟨c,by omega,((List.Sublist.refl [c,c]).cons b |>.cons a).trans hs⟩
  · rintro ⟨c,hc,hs⟩
    cases w with
    | nil => simp at hs
    | cons z v =>
      obtain ⟨rfl,legal⟩ := h
      have hr : [c,c].Sublist v := (sublist_cons_cases.mp hs).elim id (fun e => by omega)
      exact ⟨0,1,c,c,by decide,by omega,by simp [endings],(high_pair_has_one hc v legal hr).cons₂ 0⟩

end AscentAvoidance
