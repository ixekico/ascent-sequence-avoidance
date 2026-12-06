import AscentAvoidance.Counting

/-! The compact 0122 recurrence. Codes 0 and 1 denote the two reusable
letters; r+2 denotes the r-th unused high letter, in increasing order. -/
namespace AscentAvoidance.HighRank

structure State where
  stock : Nat
  position : Option Nat
  deriving DecidableEq, Repr

def cut (s : State) := s.position.getD 0

def step (s : State) : Nat → State
  | 0 => ⟨s.stock, none⟩
  | 1 => ⟨if s.position = none then s.stock + 1 else s.stock, some 0⟩
  | r+2 => ⟨if r < cut s then s.stock - 1 else s.stock, some r⟩

def letter (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | r+2 => f r

def skip (r i : Nat) := if i < r then i else i + 1
def book (f : Nat → Nat) : Nat → Nat → Nat
  | 0 | 1 => f
  | r+2 => fun i => f (skip r i)

def Increasing (f : Nat → Nat) := ∀ ⦃i j : Nat⦄, i < j → f i < f j

theorem lt_iff {f : Nat → Nat} (h : Increasing f) {i j : Nat} : f i < f j ↔ i < j := by
  constructor
  · intro h'
    by_cases he : i = j
    · subst j; omega
    · by_cases hij : i < j
      · exact hij
      · have := h (show j < i by omega)
        omega
  · exact fun hij => h hij

theorem skip_increasing (r : Nat) : Increasing (skip r) := by
  intro i j h
  simp only [skip]
  split <;> split <;> omega

theorem skip_image {f : Nat → Nat} (h : Increasing f) (r z : Nat) :
    (∃ i, f (skip r i) = z) ↔ (∃ i, f i = z) ∧ z ≠ f r := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨⟨_,rfl⟩,?_⟩
    by_cases hi : i < r
    · exact Nat.ne_of_lt (h (show skip r i < r by simp [skip, hi]))
    · exact Nat.ne_of_gt (h (show r < skip r i by simp [skip, hi]; omega))
  · rintro ⟨⟨j,rfl⟩,hne⟩
    by_cases hlt : j < r
    · exact ⟨j,by simp [skip,hlt]⟩
    · have hj : r < j := by
        have hjn : j ≠ r := fun e => hne (congrArg f e)
        omega
      refine ⟨j-1,congrArg f ?_⟩
      simp only [skip]
      split <;> omega

/-- f enumerates all unused high letters, even above the current bound. -/
structure Realizes (w : List Nat) (last B : Nat) (s : State) (f : Nat → Nat) : Prop where
  inc : Increasing f
  image : ∀ z, (∃ i, f i = z) ↔ 2 ≤ z ∧ z ∉ w
  tail : ∀ k, f (s.stock+k) = B+1+k
  zero : s.position = none ↔ last = 0
  compare : ∀ i, last < f i ↔ cut s ≤ i
  one_le : 1 ≤ B

theorem Realizes.high {w last B s f} (h : Realizes w last B s f) (r : Nat) :
    2 ≤ f r := ((h.image _).mp ⟨r,rfl⟩).1

theorem Realizes.bound {w last B s f} (h : Realizes w last B s f) (r : Nat) :
    f r ≤ B ↔ r < s.stock := by
  have e : f s.stock = B+1 := by simpa using h.tail 0
  have eq := lt_iff h.inc (i := r) (j := s.stock)
  omega

private theorem Realizes.image_append_low {w last B s f} (h : Realizes w last B s f)
    (x : Nat) (hx : x < 2) (z : Nat) :
    (∃ i, f i = z) ↔ 2 ≤ z ∧ z ∉ w ++ [x] := by
  rw [h.image]
  simp only [List.mem_append,List.mem_singleton,not_or]
  constructor
  · rintro ⟨hz,hn⟩
    exact ⟨hz,hn,by omega⟩
  · rintro ⟨hz,hn,_⟩
    exact ⟨hz,hn⟩

theorem Realizes.legal_choice {w last B s f} (h : Realizes w last B s f) (z : Nat) :
    (∃ c, c < s.stock+2 ∧ letter f c = z) ↔ z ≤ B ∧ (2 ≤ z → z ∉ w) := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    cases c with
    | zero => simp [letter]
    | succ c =>
      cases c with
      | zero => simpa [letter] using h.one_le
      | succ r =>
        exact ⟨(h.bound r).mpr (by omega),fun _ => ((h.image _).mp ⟨r,rfl⟩).2⟩
  · rintro ⟨hb,hfresh⟩
    cases z with
    | zero => exact ⟨0,by omega,rfl⟩
    | succ z =>
      cases z with
      | zero => exact ⟨1,by omega,rfl⟩
      | succ z =>
        obtain ⟨i,he⟩ := (h.image _).mpr ⟨by omega,hfresh (by omega)⟩
        have := (h.bound i).mp (by omega)
        exact ⟨i+2,by omega,he⟩

theorem Realizes.advance {w last B s f} (h : Realizes w last B s f) (c : Nat)
    (hc : c < s.stock+2) :
    Realizes (w ++ [letter f c]) (letter f c) (nextBound last B (letter f c))
      (step s c) (book f c) := by
  cases c with
  | zero =>
    refine ⟨h.inc,?_,?_,by simp [step,letter],?_,?_⟩
    · exact h.image_append_low 0 (by decide)
    · intro k; simpa [book,step,letter,nextBound] using h.tail k
    · intro i; have := h.high i; simp [step,cut,book,letter]; omega
    · simpa [letter,nextBound] using h.one_le
  | succ c =>
    cases c with
    | zero =>
      refine ⟨h.inc,?_,?_,by simp [step,letter],?_,?_⟩
      · exact h.image_append_low 1 (by decide)
      · intro k
        by_cases hz : s.position = none
        · have hl := h.zero.mp hz
          simpa [step,book,letter,nextBound,hz,hl,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
            using h.tail (k+1)
        · have hl : ¬ last < 1 := by
            intro hp
            exact hz (h.zero.mpr (by omega))
          simpa [step,book,letter,nextBound,hz,hl] using h.tail k
      · intro i; have := h.high i; simp [step,cut,book,letter]; omega
      · have := h.one_le; simp only [nextBound]; omega
    | succ r =>
      have hr : r < s.stock := by omega
      have hhi := h.high r
      refine ⟨(fun {_ _} hij => h.inc (skip_increasing r hij)),?_,?_,?_,?_,?_⟩
      · intro z
        change (∃ i, f (skip r i) = z) ↔ 2 ≤ z ∧ z ∉ w ++ [f r]
        rw [skip_image h.inc, h.image]
        simp [and_assoc]
      · intro k
        by_cases hlo : r < cut s
        · have hnr : ¬ last < f r := fun ha => by have := (h.compare r).mp ha; omega
          have hind : skip r (s.stock-1+k) = s.stock+k := by
            simp only [skip]; split <;> omega
          simpa [step,book,letter,nextBound,hlo,hnr,hind] using h.tail k
        · have hris : last < f r := (h.compare r).mpr (by omega)
          have hind : skip r (s.stock+k) = s.stock+(k+1) := by
            simp only [skip]; split <;> omega
          simp only [step,book,letter,nextBound,if_neg hlo,if_pos hris,hind,h.tail]
          omega
      · simp [step,letter]; omega
      · intro i
        simp only [step,cut,Option.getD_some,book,letter,lt_iff h.inc,skip]
        split <;> omega
      · have := h.one_le; simp only [nextBound]; omega

def fresh (w : List Nat) : Prop := ∀ c, 2 ≤ c → ¬ [c,c].Sublist w

theorem fresh_append {w : List Nat} (h : fresh w) (z : Nat) :
    fresh (w ++ [z]) ↔ (2 ≤ z → z ∉ w) := by
  constructor
  · intro h' hz hm
    exact h' z hz (pair_snoc.mpr (.inr ⟨rfl,hm⟩))
  · intro free c hc hs
    rcases pair_snoc.mp hs with old | ⟨rfl,hm⟩
    · exact h c hc old
    · exact free hc hm

def words : Nat → State → (Nat → Nat) → List (List Nat)
  | 0, _, _ => [[]]
  | k+1, s, f => (List.range (s.stock+2)).flatMap fun c =>
      (words k (step s c) (book f c)).map (letter f c :: ·)

def continuations : Nat → State → Nat
  | 0, _ => 1
  | k+1, s => ((List.range (s.stock+2)).map (fun c => continuations k (step s c))).sum

theorem words_length (k : Nat) (s : State) (f : Nat → Nat) :
    (words k s f).length = continuations k s := by
  induction k generalizing s f with
  | zero => rfl
  | succ k ih => simp [words,continuations,List.length_flatMap,Function.comp_def,ih]

theorem words_spec (k : Nat) :
    ∀ (s : State) (f : Nat → Nat) (w v : List Nat) (last B : Nat),
    Realizes w last B s f → fresh w →
    (v ∈ words k s f ↔ v.length = k ∧ LegalFrom last B v ∧ fresh (w ++ v)) := by
  induction k with
  | zero =>
    intro s f w v last B hs hf
    cases v <;> simp [words,LegalFrom,hf]
  | succ k ih =>
    intro s f w v last B hs hf
    cases v with
    | nil => simp [words]
    | cons z v =>
      simp only [words,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq]
      constructor
      · rintro ⟨c,hc,_,ht,rfl,rfl⟩
        have legal := (hs.legal_choice (letter f c)).mp ⟨c,hc,rfl⟩
        obtain ⟨len,hr,hgood⟩ := (ih _ _ _ _ _ _ (hs.advance c hc)
          ((fresh_append hf _).mpr legal.2)).mp ht
        exact ⟨by simp [len],⟨legal.1,hr⟩,by simpa using hgood⟩
      · rintro ⟨len,⟨hb,leg⟩,hgood⟩
        have hsmall : fresh (w ++ [z]) := by
          intro a ha bad
          exact hgood a ha (by simpa using bad.trans (List.sublist_append_left _ v))
        obtain ⟨c,hc,he⟩ := (hs.legal_choice z).mpr ⟨hb,(fresh_append hf z).mp hsmall⟩
        subst z
        exact ⟨c,hc,v,(ih _ _ _ _ _ _ (hs.advance c hc) hsmall).mpr
          ⟨by simpa using len,leg,by simpa using hgood⟩,rfl,rfl⟩

theorem letter_injective {w last B s f} (h : Realizes w last B s f) {a b : Nat}
    (he : letter f a = letter f b) : a = b := by
  have hinj {i j} (e : f i = f j) : i = j := by
    by_cases hn : i = j
    · exact hn
    · rcases (show i < j ∨ j < i by omega) with hlt | hgt
      · have := h.inc hlt; omega
      · have := h.inc hgt; omega
  cases a with
  | zero => cases b with
    | zero => rfl
    | succ b => cases b with
      | zero => contradiction
      | succ b => have := h.high b; change 0 = f b at he; omega
  | succ a => cases a with
    | zero => cases b with
      | zero => contradiction
      | succ b => cases b with
        | zero => rfl
        | succ b => have := h.high b; change 1 = f b at he; omega
    | succ a => cases b with
      | zero => have := h.high a; change f a = 0 at he; omega
      | succ b => cases b with
        | zero => have := h.high a; change f a = 1 at he; omega
        | succ b => exact congrArg (·+2) (hinj he)

theorem words_nodup (k : Nat) : ∀ {w last B s f}, Realizes w last B s f →
    (words k s f).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    intro w last B s f hs
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c hc
      exact (ih (hs.advance c (List.mem_range.mp hc))).map (letter f c :: ·)
        (fun _ _ h eq => h (List.cons.inj eq).2)
    · apply List.nodup_range.imp
      intro a b h x hx y hy eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact h (letter_injective hs (List.cons.inj eq).1)

def initial : State := ⟨0,none⟩

theorem initial_realizes : Realizes [0] 0 1 initial (fun r => r+2) := by
  constructor
  · intro i j h; change i+2 < j+2; omega
  · intro z
    constructor
    · rintro ⟨i,rfl⟩
      simp
    · rintro ⟨hz,_⟩
      exact ⟨z-2,by change z-2+2 = z; omega⟩
  · intro k; simp [initial]; omega
  · simp [initial]
  · intro i; simp [initial,cut]
  · decide

def rankedWords (n : Nat) : List (List Nat) := match n with
  | 0 => [[]]
  | k+1 => (words k initial (fun r => r+2)).map (0 :: ·)

theorem rankedWords_spec (n : Nat) (w : List Nat) :
    w ∈ rankedWords n ↔ w ∈ enumerate .high n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [enumerate_spec]
    cases w with
    | nil => simp [rankedWords]
    | cons z v =>
      have h0 : fresh [0] := by intro c hc h; have := h.length_le; simp at this
      simp only [rankedWords,List.mem_map,List.cons.injEq,List.length_cons,Nat.succ.injEq,Ascent]
      constructor
      · rintro ⟨v',ht,rfl,rfl⟩
        obtain ⟨hl,leg,hf⟩ := (words_spec k _ _ _ _ _ _ initial_realizes h0).mp ht
        refine ⟨hl,⟨rfl,leg⟩,?_⟩
        intro bad
        obtain ⟨c,hc,h⟩ := (high_iff_repeat (0 :: v') ⟨rfl,leg⟩).mp bad
        exact hf c hc h
      · rintro ⟨hl,⟨rfl,leg⟩,hf⟩
        refine ⟨v,(words_spec k _ _ _ _ _ _ initial_realizes h0).mpr ⟨hl,leg,?_⟩,rfl,rfl⟩
        intro c hc bad
        exact hf ((high_iff_repeat (0 :: v) ⟨rfl,leg⟩).mpr ⟨c,hc,bad⟩)

private theorem count_of_nodup {α : Type} [DecidableEq α] (a : α) (xs : List α)
    (hn : xs.Nodup) : xs.count a = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨hb,hn'⟩ := List.nodup_cons.mp hn
    by_cases he : a = b
    · subst b; simp [List.count_eq_zero.mpr hb]
    · simp [List.count_cons, he, Ne.symm he, ih hn']

theorem rankedWords_perm (n : Nat) : (rankedWords n).Perm (enumerate .high n) := by
  have nd : (rankedWords n).Nodup := by
    cases n with
    | zero => simp [rankedWords]
    | succ k =>
      exact (words_nodup k initial_realizes).map (0 :: ·)
        (fun _ _ h eq => h (List.cons.inj eq).2)
  apply List.perm_iff_count.mpr
  intro w
  rw [count_of_nodup w _ nd, count_of_nodup w _ (enumerate_nodup _ _)]
  by_cases h : w ∈ enumerate .high n
  · simp [h,(rankedWords_spec n w).mpr h]
  · have hn : w ∉ rankedWords n := fun hw => h ((rankedWords_spec n w).mp hw)
    simp only [if_neg h,if_neg hn]

/-- The compact rank recurrence counts exactly the literal 0122-avoiders. -/
theorem rank_count (k : Nat) : count .high (k+1) = continuations k initial := by
  have h := (rankedWords_perm (k+1)).length_eq.symm
  simpa [count, rankedWords, words_length] using h

end AscentAvoidance.HighRank
