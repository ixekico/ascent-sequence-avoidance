import Std

/-! Literal subsequences, in chronological order. The last letter of the
four-term pattern determines which increasing triples forbid an extension. -/
namespace AscentAvoidance

inductive Mode where
  | first   -- 0120
  | middle  -- 0121
  | both    -- 0120 and 0121
  | high    -- 0122
  deriving DecidableEq, Repr

def endings : Mode → Nat → Nat → Nat → List Nat
  | .first, a, _, _ => [a]
  | .middle, _, b, _ => [b]
  | .both, a, b, _ => [a, b]
  | .high, _, _, c => [c]

def Forbidden (mode : Mode) (w : List Nat) : Prop :=
  ∃ a b c z, a < b ∧ b < c ∧ z ∈ endings mode a b c ∧ [a,b,c,z].Sublist w

def Pending (mode : Mode) (w : List Nat) (z : Nat) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧ z ∈ endings mode a b c ∧ [a,b,c].Sublist w

theorem sublist_cons_cases {α : Type} {a b : α} {p w : List α} :
    (a :: p).Sublist (b :: w) ↔ (a :: p).Sublist w ∨ a = b ∧ p.Sublist w := by
  constructor
  · intro h
    cases h with
    | cons _ h => exact Or.inl h
    | cons₂ _ h => exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact h.cons _
    · exact h.cons₂ _

theorem sublist_snoc {α : Type} {a z : α} {p w : List α} :
    (p ++ [a]).Sublist (w ++ [z]) ↔ (p ++ [a]).Sublist w ∨ a = z ∧ p.Sublist w := by
  rw [← List.reverse_sublist]
  simp only [List.reverse_append]
  change (a :: p.reverse).Sublist (z :: w.reverse) ↔ _
  rw [sublist_cons_cases]
  have h : a :: p.reverse = (p ++ [a]).reverse := by rw [List.reverse_append]; rfl
  rw [h, List.reverse_sublist, List.reverse_sublist]

theorem pair_snoc {a b z : Nat} {w : List Nat} :
    [a,b].Sublist (w ++ [z]) ↔ [a,b].Sublist w ∨ b = z ∧ a ∈ w := by
  simpa using (sublist_snoc (p := [a]) (a := b) (w := w) (z := z))

theorem triple_snoc {a b c z : Nat} {w : List Nat} :
    [a,b,c].Sublist (w ++ [z]) ↔ [a,b,c].Sublist w ∨ c = z ∧ [a,b].Sublist w := by
  simpa using (sublist_snoc (p := [a,b]) (a := c) (w := w) (z := z))

theorem forbidden_snoc {mode : Mode} {w : List Nat} {z : Nat} :
    Forbidden mode (w ++ [z]) ↔ Forbidden mode w ∨ Pending mode w z := by
  constructor
  · rintro ⟨a,b,c,t,hab,hbc,he,h⟩
    rcases (sublist_snoc (p := [a,b,c]) (a := t)).mp h with old | ⟨rfl, h'⟩
    · exact Or.inl ⟨a,b,c,t,hab,hbc,he,old⟩
    · exact Or.inr ⟨a,b,c,hab,hbc,he,h'⟩
  · rintro (⟨a,b,c,t,hab,hbc,he,h⟩ | ⟨a,b,c,hab,hbc,he,h⟩)
    · exact ⟨a,b,c,t,hab,hbc,he,(sublist_snoc (p := [a,b,c])).mpr (Or.inl h)⟩
    · exact ⟨a,b,c,z,hab,hbc,he,(sublist_snoc (p := [a,b,c])).mpr (Or.inr ⟨rfl,h⟩)⟩

theorem forbidden_append {mode : Mode} {w : List Nat} (h : Forbidden mode w) (v : List Nat) :
    Forbidden mode (w ++ v) := by
  obtain ⟨a,b,c,z,hab,hbc,he,hs⟩ := h
  exact ⟨a,b,c,z,hab,hbc,he,hs.trans (List.sublist_append_left _ _)⟩

theorem middle_iff_positive_triple (w : List Nat) :
    Forbidden .middle (0 :: w) ↔ ∃ b c, 0 < b ∧ b < c ∧ [b,c,b].Sublist w := by
  constructor
  · rintro ⟨a,b,c,z,hab,hbc,hz,h⟩
    have hzb : z = b := by simpa [endings] using hz
    subst z
    have h' : [b,c,b].Sublist (0 :: w) := (List.Sublist.cons _ (List.Sublist.refl _)).trans h
    rcases sublist_cons_cases.mp h' with h'' | ⟨he,_⟩
    · exact ⟨b,c,by omega,hbc,h''⟩
    · omega
  · rintro ⟨b,c,hb,hbc,h⟩
    exact ⟨0,b,c,b,hb,hbc,by simp [endings],h.cons₂ 0⟩

theorem both_iff (w : List Nat) :
    Forbidden .both w ↔ Forbidden .first w ∨ Forbidden .middle w := by
  constructor
  · rintro ⟨a,b,c,z,hab,hbc,hz,h⟩
    simp only [endings, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl ⟨_,_,_,_,hab,hbc,by simp [endings],h⟩
    · exact Or.inr ⟨_,_,_,_,hab,hbc,by simp [endings],h⟩
  · rintro (⟨a,b,c,z,hab,hbc,hz,h⟩ | ⟨a,b,c,z,hab,hbc,hz,h⟩)
    · have he : z = a := by simpa [endings] using hz
      exact ⟨a,b,c,z,hab,hbc,by simp [endings, he],h⟩
    · have he : z = b := by simpa [endings] using hz
      exact ⟨a,b,c,z,hab,hbc,by simp [endings, he],h⟩

theorem both_block_after_record {w : List Nat} {r : Nat}
    (hr : 1 < r) (h : [0,1,r].Sublist w) :
    Forbidden .both (w ++ [0]) ∧ Forbidden .both (w ++ [1]) := by
  constructor
  · exact forbidden_snoc.mpr (.inr ⟨0,1,r,by decide,hr,by simp [endings],h⟩)
  · exact forbidden_snoc.mpr (.inr ⟨0,1,r,by decide,hr,by simp [endings],h⟩)

end AscentAvoidance
