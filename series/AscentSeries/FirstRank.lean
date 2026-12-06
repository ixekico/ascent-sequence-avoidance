import AscentAvoidance.Structure
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-! Rank states for the 0120 transfer matrix. The extra (rightmost) column
of the pair table records thresholds for values above the current bound. -/
namespace AscentAvoidance.FirstRank
open Finset
noncomputable section

def cost (a z : ℕ) := if a < z then 0 else 1
def statistic : List ℕ → ℕ
  | [] => 0
  | a :: xs => nonrises a xs

def finalLetter (a : ℕ) : List ℕ → ℕ
  | [] => a
  | b :: xs => finalLetter b xs

theorem nonrises_append (a : ℕ) (u v : List ℕ) :
    nonrises a (u++v) = nonrises a u + nonrises (finalLetter a u) v := by
  induction u generalizing a with
  | nil => simp [nonrises,finalLetter]
  | cons b u ih => simp [nonrises,finalLetter,ih,Nat.add_assoc]

theorem final_append (a : ℕ) (u v : List ℕ) :
    finalLetter a (u++v) = finalLetter (finalLetter a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih => exact ih b

inductive History : List ℕ → ℕ → ℕ → ℕ → Prop
  | start : History [0] 0 1 0
  | snoc {w l B e} (h : History w l B e) (z : ℕ) (hz : z ≤ B) :
      History (w++[z]) z (nextBound l B z) (e+cost l z)

theorem History.facts {w l B e} (h : History w l B e) :
    B+e = w.length ∧ (∀ a ∈ w, a ≤ B) ∧
    ∃ xs, w = 0::xs ∧ nonrises 0 xs = e ∧ finalLetter 0 xs = l := by
  induction h with
  | start => simp [nonrises,finalLetter]
  | @snoc w l B e h z hz ih =>
    obtain ⟨hlen,hbound,xs,rfl,he,hl⟩ := ih
    refine ⟨?_,?_,xs++[z],rfl,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil,nextBound,cost] at *
      split <;> omega
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · have := hbound a ha; unfold nextBound; omega
      · have := List.mem_singleton.mp ha; unfold nextBound; omega
    · rw [nonrises_append,he,hl]; simp [nonrises,cost]
    · rw [final_append]; rfl

theorem distinct_add_repeats (w : List ℕ) : w.toFinset.card + repeats w = w.length := by
  induction w with
  | nil => simp [repeats]
  | cons a w ih =>
    by_cases h : a ∈ w
    · simp [repeats,h,Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)]; omega
    · simp [repeats,h,Finset.card_insert_of_not_mem]; omega

def available (w : List ℕ) (B : ℕ) : Finset ℕ := by
  classical
  exact (range (B+1)).filter (fun z => ¬ Pending .first w z)

@[simp] theorem mem_available (w : List ℕ) (B z : ℕ) :
    z ∈ available w B ↔ z ≤ B ∧ ¬ Pending .first w z := by
  classical
  simp [available,Nat.lt_succ_iff]

theorem available_budget {w l B e} (hh : History w l B e) (good : ¬ Forbidden .first w) :
    (available w B).card ≤ 3*(e+1) := by
  classical
  obtain ⟨hl,hb,xs,rfl,he,_⟩ := hh.facts
  let used := (0::xs).toFinset
  let unused := range (B+1) \ used
  have sub : used ⊆ range (B+1) := by
    intro z hz
    exact mem_range.mpr (by have := hb z (List.mem_toFinset.mp hz); omega)
  have hunused : unused.card ≤ e+1 := by
    have hcard := distinct_add_repeats (0::xs)
    have hrep := repeats_le_twice_nonrises 0 xs good
    dsimp [unused,used]
    rw [card_sdiff sub,card_range]
    change B+1-(0::xs).toFinset.card ≤ e+1
    omega
  obtain ⟨cover,hcov,mem⟩ := available_used_cover 0 xs
  have hu : available (0::xs) B ⊆ unused ∪ cover.toFinset := by
    intro z hz
    obtain ⟨hB,live⟩ := (mem_available _ _ _).mp hz
    by_cases h : z ∈ 0::xs
    · exact mem_union_right _ (List.mem_toFinset.mpr (mem z h live))
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega),by simpa [used] using h⟩)
  have h₁ := card_le_card hu
  have h₂ := card_union_le unused cover.toFinset
  have h₃ := cover.toFinset_card_le
  omega

def belowPair (w : List ℕ) (a y : ℕ) : Prop :=
  ∃ b, a < b ∧ b < y ∧ [a,b].Sublist w

theorem belowPair_snoc (w : List ℕ) (a y z : ℕ) :
    belowPair (w++[z]) a y ↔ belowPair w a y ∨ a ∈ w ∧ a < z ∧ z < y := by
  constructor
  · rintro ⟨b,hab,hby,h⟩
    rcases pair_snoc.mp h with old | ⟨rfl,ha⟩
    · exact .inl ⟨_,hab,hby,old⟩
    · exact .inr ⟨ha,hab,hby⟩
  · rintro (⟨b,hab,hby,h⟩ | ⟨ha,haz,hzy⟩)
    · exact ⟨b,hab,hby,pair_snoc.mpr (.inl h)⟩
    · exact ⟨z,haz,hzy,pair_snoc.mpr (.inr ⟨rfl,ha⟩)⟩

theorem pending_update (w : List ℕ) (a z : ℕ) :
    Pending .first (w++[z]) a ↔ Pending .first w a ∨ belowPair w a z := by
  rw [pending_snoc]
  apply or_congr_right
  constructor
  · rintro ⟨u,b,hub,h,hbz,he⟩
    have ha : a = u := by simpa [endings] using he
    exact ha.symm ▸ (show belowPair w u z from ⟨b,hub,hbz,h⟩)
  · rintro ⟨b,hab,hbz,h⟩
    exact ⟨a,b,hab,h,hbz,by simp [endings]⟩

structure State where
  width : ℕ
  last : ℕ
  used : Finset ℕ
  pairs : Finset (ℕ × ℕ)
  deriving DecidableEq

def initial : State := ⟨2,0,{0},∅⟩

def keep (s : State) (c : ℕ) := (range s.width).filter (fun i => (i,c) ∉ s.pairs)
def rankOf (u : Finset ℕ) (c : ℕ) := (u.sort (· ≤ ·)).idxOf c

/-- Embed the surviving ranks in the old infinite alphabet. -/
def embed (u : Finset ℕ) (m i : ℕ) : ℕ :=
  if h : i < u.card then u.orderEmbOfFin rfl ⟨i,h⟩ else m + (i-u.card)

theorem embed_tail (u : Finset ℕ) (m k : ℕ) : embed u m (u.card+k) = m+k := by
  simp [embed]

theorem embed_lt {u : Finset ℕ} {m i : ℕ} (hu : u ⊆ range m) (hi : i < u.card) :
    embed u m i < m := by
  simp only [embed,dif_pos hi]
  exact mem_range.mp (hu (orderEmbOfFin_mem _ _ _))

theorem embed_inc {u : Finset ℕ} {m : ℕ} (hu : u ⊆ range m) : StrictMono (embed u m) := by
  intro i j hij
  by_cases hj : j < u.card
  · have hi : i < u.card := by omega
    simp only [embed,dif_pos hi,dif_pos hj]
    exact (u.orderEmbOfFin rfl).strictMono (show (⟨i,hi⟩ : Fin u.card) < ⟨j,hj⟩ from hij)
  · by_cases hi : i < u.card
    · have hlt := embed_lt hu hi
      rw [show embed u m j = m+(j-u.card) by simp [embed,hj]]
      omega
    · simp only [embed,dif_neg hi,dif_neg hj]; omega

theorem rank_spec {u : Finset ℕ} {c : ℕ} (hc : c ∈ u) (m : ℕ) :
    rankOf u c < u.card ∧ embed u m (rankOf u c) = c := by
  let i := (u.orderIsoOfFin rfl).symm ⟨c,hc⟩
  have he : i.val = rankOf u c := Finset.orderIsoOfFin_symm_apply _ _ _
  rw [← he]
  refine ⟨i.isLt,?_⟩
  simp only [embed,dif_pos i.isLt]
  exact congrArg Subtype.val ((u.orderIsoOfFin rfl).apply_symm_apply ⟨c,hc⟩)

theorem embed_range {u : Finset ℕ} {m : ℕ} (j : ℕ) :
    (∃ i, embed u m i = j) ↔ j ∈ u ∨ m ≤ j := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i < u.card
    · exact .inl (by simp [embed,hi])
    · exact .inr (by simp [embed,hi])
  · rintro (hj | hj)
    · exact ⟨_,(rank_spec hj m).2⟩
    · exact ⟨u.card+(j-m),by rw [embed_tail]; omega⟩

def newWidth (s : State) (c : ℕ) := (keep s c).card + (if s.last < c then 1 else 0)

def step (s : State) (c : ℕ) : State :=
  let u := keep s c
  let t := embed u s.width
  let m := newWidth s c
  ⟨m,rankOf u c,(range m).filter (fun i => t i ∈ s.used ∨ t i = c),
   ((range m) ×ˢ (range (m+1))).filter (fun ij =>
     (t ij.1,min (t ij.2) s.width) ∈ s.pairs ∨
     t ij.1 ∈ s.used ∧ t ij.1 < c ∧ c < t ij.2)⟩

structure Realizes (w : List ℕ) (last B : ℕ) (s : State) (f : ℕ → ℕ) : Prop where
  inc : StrictMono f
  image : ∀ z, (∃ i, f i = z) ↔ ¬ Pending .first w z
  tail : ∀ k, f (s.width+k) = B+1+k
  last_lt : s.last < s.width
  prev : f s.last = last
  bounded : ∀ a ∈ w, a ≤ B
  used : ∀ i, i ∈ s.used ↔ f i ∈ w
  pairs : ∀ i j, (i,min j s.width) ∈ s.pairs ↔ belowPair w (f i) (f j)

theorem initial_realizes : Realizes [0] 0 1 initial id := by
  refine ⟨strictMono_id,?_,fun _ => rfl,by decide,rfl,?_,?_,?_⟩
  · intro z
    simp [Pending]
  · simp
  · simp [initial]
  · intro i j
    simp only [initial,Finset.not_mem_empty,false_iff,belowPair,not_exists]
    rintro b ⟨_,_,h⟩
    have := h.length_le
    simp at this

theorem Realizes.atMost {w l B s f} (h : Realizes w l B s f) (i : ℕ) :
    f i ≤ B ↔ i < s.width := by
  have he : f s.width = B+1 := by simpa using h.tail 0
  have hi := h.inc.lt_iff_lt (a := i) (b := s.width)
  omega

theorem Realizes.width_eq {w l B s f} (h : Realizes w l B s f) :
    s.width = (available w B).card := by
  classical
  have he : (range s.width).image f = available w B := by
    ext a
    rw [mem_image,mem_available]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(h.atMost _).mpr (mem_range.mp hi),(h.image _).mp ⟨_,rfl⟩⟩
    · rintro ⟨hab,hl⟩
      obtain ⟨i,rfl⟩ := (h.image _).mpr hl
      exact ⟨_,mem_range.mpr ((h.atMost _).mp hab),rfl⟩
  rw [← he,Finset.card_image_of_injective _ h.inc.injective,card_range]

def nextBook (s : State) (c : ℕ) (f : ℕ → ℕ) := f ∘ embed (keep s c) s.width

theorem advance {w l B s f} (h : Realizes w l B s f) (c : ℕ) (hc : c < s.width) :
    Realizes (w++[f c]) (f c) (nextBound l B (f c)) (step s c) (nextBook s c f) := by
  classical
  let u := keep s c
  let t := embed u s.width
  let g := nextBook s c f
  let m := newWidth s c
  let B' := nextBound l B (f c)
  have hu : u ⊆ range s.width := filter_subset _ _
  have hmono : StrictMono g := h.inc.comp (embed_inc hu)
  have hlt : l < f c ↔ s.last < c := h.prev ▸ h.inc.lt_iff_lt
  have hBound : ∀ a ∈ w++[f c], a ≤ B' := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have := h.bounded a ha; dsimp [B',nextBound]; omega
    · have hz := (h.atMost c).mpr hc
      have := List.mem_singleton.mp ha; dsimp [B',nextBound]; omega
  have htail (k : ℕ) : g (m+k) = B'+1+k := by
    by_cases hr : s.last < c
    · have hr' := hlt.mpr hr
      change f (embed u s.width ((u.card+(if s.last < c then 1 else 0))+k)) = _
      rw [if_pos hr, Nat.add_assoc,embed_tail,h.tail]
      simp [B',nextBound,hr']; omega
    · have hr' : ¬ l < f c := fun he => hr (hlt.mp he)
      change f (embed u s.width ((u.card+(if s.last < c then 1 else 0))+k)) = _
      rw [if_neg hr,Nat.add_zero,embed_tail,h.tail]
      simp [B',nextBound,hr']
  have hab (i : ℕ) : g i ≤ B' ↔ i < m := by
    have eq : g m = B'+1 := by simpa using htail 0
    have hi := hmono.lt_iff_lt (a := i) (b := m)
    omega
  have passed (i : ℕ) : i ∈ u ↔ i < s.width ∧ ¬ belowPair w (f i) (f c) := by
    simp only [u,keep,mem_filter,mem_range]
    rw [← h.pairs i c,min_eq_left hc.le]
  have cc : c ∈ u := (passed c).mpr ⟨hc,by rintro ⟨b,h₁,h₂,_⟩; omega⟩
  have rank := rank_spec cc s.width
  refine ⟨hmono,?_,htail,?_,?_,hBound,?_,?_⟩
  · intro z
    rw [pending_update,not_or]
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨(h.image _).mp ⟨t i,rfl⟩,?_⟩
      rcases (embed_range (u := u) (m := s.width) (t i)).mp ⟨i,rfl⟩ with hm | hm
      · exact ((passed _).mp hm).2
      · rintro ⟨b,h₁,h₂,_⟩
        have hi : t i < c := h.inc.lt_iff_lt.mp (lt_trans h₁ h₂)
        omega
    · rintro ⟨hz,free⟩
      obtain ⟨j,rfl⟩ := (h.image _).mpr hz
      have hj : j ∈ u ∨ s.width ≤ j := by
        by_cases hj : j < s.width
        · exact .inl ((passed _).mpr ⟨hj,free⟩)
        · exact .inr (by omega)
      obtain ⟨i,hi⟩ := (embed_range (u := u) (m := s.width) j).mpr hj
      exact ⟨i,congrArg f hi⟩
  · change rankOf u c < u.card + _
    omega
  · exact congrArg f rank.2
  · intro i
    change i ∈ (range m).filter (fun j => t j ∈ s.used ∨ t j = c) ↔ _
    simp only [mem_filter,mem_range,h.used,List.mem_append,List.mem_singleton]
    constructor
    · rintro ⟨_,hm | eq⟩
      · exact .inl hm
      · exact .inr (congrArg f eq)
    · intro hm
      have ha := hBound (g i) (List.mem_append.mpr (by simpa using hm))
      refine ⟨(hab i).mp ha,?_⟩
      rcases hm with hm | eq
      · exact .inl hm
      · exact .inr (h.inc.injective eq)
  · intro i j
    have tests (v : ℕ) :
        ((t i,min (t v) s.width) ∈ s.pairs ∨ t i ∈ s.used ∧ t i < c ∧ c < t v) ↔
        belowPair (w++[f c]) (g i) (g v) := by
      rw [h.pairs,h.used,belowPair_snoc]
      change (_ ∨ _ ∧ _ ∧ _) ↔ (_ ∨ _ ∧ f (t i) < f c ∧ f c < f (t v))
      rw [h.inc.lt_iff_lt,h.inc.lt_iff_lt]
      rfl
    have clip : belowPair (w++[f c]) (g i) (g (min j m)) ↔
        belowPair (w++[f c]) (g i) (g j) := by
      by_cases hj : j ≤ m
      · rw [min_eq_left hj]
      · rw [min_eq_right (by omega)]
        have htop : B' < g m := by have := hab m; omega
        have htop' : B' < g j := by have := hab j; omega
        constructor <;> rintro ⟨b,hl,_,hp⟩
        · have := hBound b (hp.subset (by simp)); exact ⟨b,hl,by omega,hp⟩
        · have := hBound b (hp.subset (by simp)); exact ⟨b,hl,by omega,hp⟩
    change (i,min j m) ∈ (((range m) ×ˢ (range (m+1))).filter _) ↔ _
    simp only [mem_filter,mem_product,mem_range]
    change ((i < m ∧ min j m < m+1) ∧
      ((t i,min (t (min j m)) s.width) ∈ s.pairs ∨
        t i ∈ s.used ∧ t i < c ∧ c < t (min j m))) ↔ _
    rw [tests,clip]
    constructor
    · exact And.right
    · intro hh
      refine ⟨⟨(hab _).mp (hBound _ ?_),by omega⟩,hh⟩
      obtain ⟨b,_,_,hp⟩ := hh
      exact hp.subset (List.mem_cons_self ..)

end
end AscentAvoidance.FirstRank
