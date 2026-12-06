import AscentAvoidance.Patterns

namespace AscentAvoidance

/-- A prefix monitor. Multiplicity in these lists does not affect membership. -/
structure Monitor where
  seen : List Nat
  pairs : List (Nat × Nat)
  blocked : List Nat
  deriving Repr

def Monitor.empty : Monitor := ⟨[], [], []⟩

def Monitor.advance (s : Monitor) (mode : Mode) (x : Nat) : Monitor where
  seen := x :: s.seen
  pairs := s.pairs ++ (s.seen.filter (· < x)).map (fun a => (a,x))
  blocked := s.blocked ++ (s.pairs.filter (fun p => p.2 < x)).flatMap
    (fun p => endings mode p.1 p.2 x)

structure Represents (mode : Mode) (w : List Nat) (s : Monitor) : Prop where
  seen : ∀ a, a ∈ s.seen ↔ a ∈ w
  pairs : ∀ a b, (a,b) ∈ s.pairs ↔ a < b ∧ [a,b].Sublist w
  blocked : ∀ a, a ∈ s.blocked ↔ Pending mode w a

theorem represents_empty (mode : Mode) : Represents mode [] Monitor.empty := by
  constructor <;> simp [Monitor.empty, Pending]

theorem pending_snoc {mode : Mode} {w : List Nat} {x z : Nat} :
    Pending mode (w ++ [x]) z ↔ Pending mode w z ∨
      ∃ a b, a < b ∧ [a,b].Sublist w ∧ b < x ∧ z ∈ endings mode a b x := by
  constructor
  · rintro ⟨a,b,c,hab,hbc,he,h⟩
    rcases triple_snoc.mp h with old | ⟨rfl,h'⟩
    · exact Or.inl ⟨a,b,c,hab,hbc,he,old⟩
    · exact Or.inr ⟨a,b,hab,h',hbc,he⟩
  · rintro (⟨a,b,c,hab,hbc,he,h⟩ | ⟨a,b,hab,h,hbc,he⟩)
    · exact ⟨a,b,c,hab,hbc,he,triple_snoc.mpr (.inl h)⟩
    · exact ⟨a,b,x,hab,hbc,he,triple_snoc.mpr (.inr ⟨rfl,h⟩)⟩

theorem Represents.advance {mode : Mode} {w : List Nat} {s : Monitor}
    (hs : Represents mode w s) (x : Nat) :
    Represents mode (w ++ [x]) (s.advance mode x) := by
  constructor
  · intro a
    simp [Monitor.advance, hs.seen, or_comm]
  · intro a b
    simp only [Monitor.advance, List.mem_append, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Prod.mk.injEq, hs.seen, hs.pairs, pair_snoc]
    constructor
    · rintro (⟨hab,old⟩ | ⟨_,⟨hm,hab⟩,rfl,rfl⟩)
      · exact ⟨hab,.inl old⟩
      · exact ⟨hab,.inr ⟨rfl,hm⟩⟩
    · rintro ⟨hab,old | ⟨rfl,hm⟩⟩
      · exact .inl ⟨hab,old⟩
      · exact .inr ⟨a,⟨hm,hab⟩,rfl,rfl⟩
  · intro z
    simp only [Monitor.advance, List.mem_append, List.mem_flatMap, List.mem_filter,
      decide_eq_true_eq, hs.blocked, pending_snoc]
    apply or_congr_right
    constructor
    · rintro ⟨⟨a,b⟩,⟨hp,hb⟩,he⟩
      obtain ⟨hab,h⟩ := (hs.pairs a b).mp hp
      exact ⟨a,b,hab,h,hb,he⟩
    · rintro ⟨a,b,hab,h,hb,he⟩
      exact ⟨(a,b),⟨(hs.pairs a b).mpr ⟨hab,h⟩,hb⟩,he⟩

def monitor (mode : Mode) (w : List Nat) : Monitor :=
  w.foldl (fun s x => s.advance mode x) Monitor.empty

theorem monitor_correct (mode : Mode) (w : List Nat) : Represents mode w (monitor mode w) := by
  let go := fun (s : Monitor) (x : Nat) => s.advance mode x
  have aux : ∀ (xs p : List Nat) (s : Monitor), Represents mode p s →
      Represents mode (p ++ xs) (xs.foldl go s) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro p s hs
      simpa [go] using ih (p ++ [x]) (s.advance mode x) (hs.advance x)
  simpa [monitor, go] using aux w [] Monitor.empty (represents_empty mode)

/-- The minimum greater letter following a copy of a. This is the witness
in the 0120 manuscript. A threshold comparison suffices to retire a. -/
def insertMin (x : Nat) : Option Nat → Option Nat
  | none => some x
  | some t => some (min x t)

def minimum? (xs : List Nat) : Option Nat := xs.foldr insertMin none

private theorem exists_lt_cons (x z : Nat) (xs : List Nat) :
    (∃ b ∈ x :: xs, b < z) ↔ x < z ∨ ∃ b ∈ xs, b < z := by
  constructor
  · rintro ⟨b,hb,hl⟩
    rcases List.mem_cons.mp hb with rfl | hm
    · exact .inl hl
    · exact .inr ⟨b,hm,hl⟩
  · rintro (h | ⟨b,hb,hl⟩)
    · exact ⟨x,by simp,h⟩
    · exact ⟨b,List.mem_cons_of_mem _ hb,hl⟩

theorem minimum_lt {xs : List Nat} {z : Nat} :
    (∃ t, minimum? xs = some t ∧ t < z) ↔ ∃ b ∈ xs, b < z := by
  induction xs with
  | nil => simp [minimum?]
  | cons x xs ih =>
    change (∃ t, insertMin x (minimum? xs) = some t ∧ t < z) ↔ _
    cases h : minimum? xs with
    | none =>
      have hn : ¬ ∃ b ∈ xs, b < z := by simpa [h] using ih
      simp [insertMin,exists_lt_cons,hn]
    | some t =>
      have ht : t < z ↔ ∃ b ∈ xs, b < z := by simpa [h] using ih
      have hm : min x t < z ↔ x < z ∨ t < z := by omega
      simp [insertMin,exists_lt_cons,hm,ht]

def witness (s : Monitor) (a : Nat) : Option Nat :=
  minimum? ((s.pairs.filter (fun p => p.1 == a)).map Prod.snd)

theorem first_threshold_update {w : List Nat} {s : Monitor} (hs : Represents .first w s)
    (a x : Nat) : Pending .first (w ++ [x]) a ↔
      Pending .first w a ∨ ∃ t, witness s a = some t ∧ t < x := by
  rw [pending_snoc]
  apply or_congr_right
  rw [witness, minimum_lt]
  simp only [endings, List.mem_singleton, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨u,b,hub,h,hbx,rfl⟩
    exact ⟨b,⟨(a,b),⟨(hs.pairs a b).mpr ⟨hub,h⟩,rfl⟩,rfl⟩,hbx⟩
  · rintro ⟨b,⟨⟨u,v⟩,⟨hp,hu⟩,hv⟩,hbx⟩
    change u = a at hu
    change v = b at hv
    subst u
    subst v
    obtain ⟨hab,h⟩ := (hs.pairs a b).mp hp
    exact ⟨a,b,hab,h,hbx,rfl⟩

end AscentAvoidance
