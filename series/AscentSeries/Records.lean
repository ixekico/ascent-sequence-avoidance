import AscentSeries.ZeroGaps
import AscentSeries.FirstRank
import Mathlib.Data.Fintype.Pi
namespace AscentAvoidance.Records
open Finset FirstRank Growth Blocks
noncomputable section

def Bad (w : List ℕ) : Prop := ∃ a b, 0<a ∧ a<b ∧ [a,b,a].Sublist w
def allowed (zeros : Bool) (w : List ℕ) : Prop := zeros=true ∨ 0∉w
def positives (w : List ℕ) := w.toFinset.erase 0

theorem bad_mono {u v : List ℕ} (h : u.Sublist v) : Bad u → Bad v := by
  rintro ⟨a,b,ha,hab,hp⟩; exact ⟨a,b,ha,hab,hp.trans h⟩

theorem good_record_cut (u v : List ℕ) (R : ℕ) (below : ∀ a∈u, a<R) :
    ¬Bad (u++R::v) ↔ ¬Bad u ∧ ¬Bad (R::v) ∧ Disjoint (positives u) (positives (R::v)) := by
  constructor
  · intro hg
    refine ⟨fun h => hg (bad_mono (List.sublist_append_left ..) h),
      fun h => hg (bad_mono (List.sublist_append_right ..) h),Finset.disjoint_left.mpr ?_⟩
    intro a hu hv
    obtain ⟨hn,hu⟩ := mem_erase.mp hu
    have hm := List.mem_toFinset.mp hu
    have hlt := below a hm
    have hv' : a∈v := (List.mem_cons.mp (List.mem_toFinset.mp (mem_erase.mp hv).2)).elim
      (fun he => by omega) id
    exact hg ⟨a,R,Nat.pos_of_ne_zero hn,hlt,
      (List.singleton_sublist.mpr hm).append ((List.singleton_sublist.mpr hv').cons₂ R)⟩
  · rintro ⟨hu,hv,hd⟩ ⟨a,b,ha,hab,h⟩
    by_cases hm : a∈u
    · have hn : a∉R::v := fun h' => disjoint_left.mp hd
        (mem_erase.mpr ⟨ha.ne',List.mem_toFinset.mpr hm⟩)
        (mem_erase.mpr ⟨ha.ne',List.mem_toFinset.mpr h'⟩)
      exact hu ⟨a,b,ha,hab,(skip_suffix (p := [a,b]) _ hn).mp h⟩
    · exact hv ⟨a,b,ha,hab,(skip_prefix u hm).mp h⟩

def lift (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n

theorem lift_inc {f : ℕ→ℕ} (inc : StrictMono f) (hp : 0<f 0) : StrictMono (lift f) := by
  intro a b h
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b => exact lt_of_lt_of_le hp (inc.monotone (Nat.zero_le b))
  | succ a =>
    cases b with
    | zero => omega
    | succ b => exact inc (Nat.lt_of_succ_lt_succ h)

theorem map_sublist_iff {α β : Type} (f : α→β) (hf : Function.Injective f) (p w : List α) :
    (p.map f).Sublist (w.map f) ↔ p.Sublist w := by
  induction w generalizing p with
  | nil => cases p <;> simp
  | cons a w ih =>
    cases p with
    | nil => simp
    | cons b p =>
      simp only [List.map_cons]
      rw [AscentAvoidance.sublist_cons_cases (a := f b) (b := f a),
        AscentAvoidance.sublist_cons_cases (a := b) (b := a),hf.eq_iff]
      change ((List.map f (b::p)).Sublist (List.map f w) ∨ b=a ∧ _) ↔ _
      rw [ih,ih]

theorem bad_map {f : ℕ→ℕ} (inc : StrictMono f) (f0 : f 0=0) (w : List ℕ) :
    Bad (w.map f) ↔ Bad w := by
  constructor
  · rintro ⟨a,b,ha,hab,h⟩
    obtain ⟨a',_,rfl⟩ := List.mem_map.mp (h.subset (by simp : a∈[a,b,a]))
    obtain ⟨b',_,rfl⟩ := List.mem_map.mp (h.subset (by simp : b∈[f a',b,f a']))
    exact ⟨a',b',inc.lt_iff_lt.mp (show f 0 < f a' by rwa [f0]),inc.lt_iff_lt.mp hab,
      (map_sublist_iff f inc.injective [a',b',a'] w).mp h⟩
  · rintro ⟨a,b,ha,hab,h⟩
    exact ⟨f a,f b,f0 ▸ inc ha,inc hab,h.map f⟩

theorem allowed_map {f : ℕ→ℕ} (inc : StrictMono f) (f0 : f 0=0) (z : Bool) (w : List ℕ) :
    allowed z (w.map f) ↔ allowed z w := by
  unfold allowed
  have hm : 0∈w.map f ↔ 0∈w := by
    conv_lhs => rw [← f0]
    simp [inc.injective.eq_iff]
  rw [hm]

theorem legal_map {f : ℕ→ℕ} (inc : StrictMono f) (l B C : ℕ) (w : List ℕ)
    (tail : ∀ k, f (B+k) = C+k) :
    LegalFrom (f l) C (w.map f) ↔ LegalFrom l B w := by
  induction w generalizing l B C with
  | nil => rfl
  | cons a w ih =>
    have hB : f B = C := by simpa using tail 0
    simp only [List.map_cons,LegalFrom]
    have hb : f a≤C ↔ a≤B := hB ▸ inc.le_iff_le
    rw [hb,ih]
    intro k
    by_cases h : l<a
    · simpa [nextBound,h,inc h,Nat.add_assoc] using tail (1+k)
    · simpa [nextBound,h,show ¬ f l<f a from fun e => h (inc.lt_iff_lt.mp e)] using tail k

theorem rises_map {f : ℕ→ℕ} (inc : StrictMono f) (a : ℕ) (xs : List ℕ) :
    rises (f a) (xs.map f) = rises a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => simp [rises,ih,inc.lt_iff_lt]

def allWords (bound n : ℕ) : Finset (List ℕ) :=
  (univ : Finset (Fin n → Fin bound)).image fun f => List.ofFn (fun i => (f i).val)

theorem mem_allWords (bound n : ℕ) (w : List ℕ) :
    w∈allWords bound n ↔ w.length=n ∧ ∀ a∈w, a<bound := by
  constructor
  · rintro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    refine ⟨by simp,?_⟩
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (f i).isLt
  · rintro ⟨hl,hb⟩
    let f : Fin n → Fin bound := fun i => ⟨w[i.val]'(hl ▸ i.isLt),hb _ (List.getElem_mem _)⟩
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    apply List.ext_getElem
    · simpa using hl.symm
    · intro i hi h'; simp [f]

def recordWords (z : Bool) (s b n : ℕ) : Finset (List ℕ) := by
  classical
  exact (allWords (s+n+2) n).filter (fun w => ∃ v, w=(b+1)::v ∧
    LegalFrom (b+1) (s+1) v ∧ allowed z w ∧ ¬ Bad w)

theorem mem_record {z : Bool} {s b n : ℕ} (hb : b<s) (w : List ℕ) :
    w∈recordWords z s b n ↔ w.length=n ∧ ∃ v, w=(b+1)::v ∧
        LegalFrom (b+1) (s+1) v ∧ allowed z w ∧ ¬Bad w := by
  classical
  rw [recordWords,mem_filter,mem_allWords]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨len,v,rfl,leg,ha,hg⟩
    refine ⟨⟨len,?_⟩,v,rfl,leg,ha,hg⟩
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have aux (l B : ℕ) (xs : List ℕ) (h : LegalFrom l B xs) : ∀ a∈xs,a<B+xs.length := by
        induction xs generalizing l B with
        | nil => simp
        | cons x xs ih =>
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · have := h.1; simp; omega
          · have := ih _ _ h.2 a ha
            simp only [List.length_cons,nextBound] at *; split at this <;> omega
      have := aux _ _ _ leg _ hm
      simp only [List.length_cons] at len; omega

def positiveBook (low : Finset ℕ) (R : ℕ) := lift (embed low R)

theorem positiveBook_inc {low : Finset ℕ} {R : ℕ} (hp : 0<R)
    (h : ∀ a∈low, 0<a ∧ a<R) : StrictMono (positiveBook low R) := by
  have sub : low⊆range R := fun a ha => mem_range.mpr (h a ha).2
  apply lift_inc (embed_inc sub)
  by_cases e : 0<low.card
  · simp [embed,e,h _ (Finset.orderEmbOfFin_mem ..)]
  · simp [embed,e,hp]

theorem positiveBook_range {low : Finset ℕ} {R z : ℕ} :
    (∃ i, positiveBook low R i=z) ↔ z=0 ∨ z∈low ∨ R≤z := by
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr ((embed_range ..).mp ⟨i,rfl⟩)
  · rintro (rfl | h)
    · exact ⟨0,rfl⟩
    · obtain ⟨i,hi⟩ := (embed_range z).mpr h
      exact ⟨i+1,hi⟩

theorem book_tail (low : Finset ℕ) (R k : ℕ) :
    positiveBook low R (low.card+1+k) = R+k := by
  rw [show low.card+1+k=(low.card+k)+1 by omega]
  exact embed_tail ..

theorem inverse_word {α β : Type*} (f : α → β) (w : List β)
    (h : ∀ a∈w, ∃ i, f i=a) : ∃ v : List α, v.map f=w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
    obtain ⟨i,rfl⟩ := h a (by simp)
    obtain ⟨v,rfl⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact ⟨i::v,rfl⟩

theorem initial_map (low : Finset ℕ) (R h n : ℕ) (z : Bool) (hR : 0<R) (hh : 0<h)
    (hp : ∀ a∈low, 0<a ∧ a<R) (word : List ℕ) :
    word ∈ (recordWords z (low.card+h) low.card n).image (List.map (positiveBook low R)) ↔
      word.length=n ∧ ∃ v, word=R::v ∧ LegalFrom R (R+h) v ∧ allowed z word ∧ ¬Bad word ∧
        ∀ a∈word, a=0 ∨ a∈low ∨ R≤a := by
  let F := positiveBook low R
  have inc : StrictMono F := positiveBook_inc hR hp
  have head : F (low.card+1)=R := by simpa using book_tail low R 0
  have tail (k : ℕ) : F (low.card+h+1+k)=R+h+k := by
    rw [show low.card+h+1+k=low.card+1+(h+k) by omega]
    simpa [Nat.add_assoc] using book_tail low R (h+k)
  constructor
  · rintro hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨hlen,t,rfl,leg,ha,hg⟩ := (mem_record (by omega) u).mp hu
    refine ⟨by simpa using hlen,t.map F,by simp [F] at head ⊢; exact head,?_,?_,?_,?_⟩
    · simpa only [head] using (legal_map inc _ _ _ _ tail).mpr leg
    · exact (allowed_map inc rfl _ _).mpr ha
    · exact fun h => hg ((bad_map inc rfl _).mp h)
    · intro a hm
      obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
      exact positiveBook_range.mp ⟨i,hi⟩
  · rintro ⟨hlen,v,rfl,leg,ok,hgood,hv⟩
    obtain ⟨w,hw⟩ := inverse_word F v (fun a ha =>
      positiveBook_range.mpr (hv a (List.mem_cons_of_mem _ ha)))
    have hfull : ((low.card+1)::w).map F=R::v := by simp [head,hw]
    apply mem_image.mpr
    refine ⟨(low.card+1)::w,(mem_record (by omega) _).mpr ⟨?_,w,rfl,?_,?_,?_⟩,hfull⟩
    · simpa [← hfull] using hlen
    · apply (legal_map inc _ _ _ _ tail).mp
      simpa [head,hw] using leg
    · exact (allowed_map inc rfl _ _).mp (hfull.symm ▸ ok)
    · exact fun h => hgood (hfull ▸ (bad_map inc rfl _).mpr h)

def heads (z : Bool) (b n : ℕ) : Finset (List ℕ) := by
  classical
  exact (allWords (b+2) n).filter (fun w => w.head?=some (b+1) ∧ allowed z w ∧ ¬Bad w)

theorem mem_heads (z : Bool) (b n : ℕ) (w : List ℕ) :
    w ∈ heads z b n ↔ (w.length=n ∧ ∀ a∈w, a≤b+1) ∧
      w.head?=some (b+1) ∧ allowed z w ∧ ¬Bad w := by
  classical
  simp only [heads,mem_filter,mem_allWords]
  simp only [Nat.lt_succ_iff]

def lowerSet (w : List ℕ) (R : ℕ) := Ico 1 R \ positives w

theorem lower_size {w : List ℕ} {r R : ℕ} (hw : ∀ a∈w, a≤r) (hR : r<R) :
    (lowerSet w R).card = R-1-(positives w).card := by
  have sub : positives w ⊆ Ico 1 R := by
    intro a ha
    obtain ⟨ha₀,hm⟩ := mem_erase.mp ha
    exact mem_Ico.mpr ⟨by omega,lt_of_le_of_lt (hw _ (List.mem_toFinset.mp hm)) hR⟩
  rw [lowerSet,card_sdiff sub,Nat.card_Ico]

def physical (z : Bool) (s R n : ℕ) (head : List ℕ) :=
  let low := lowerSet head R
  let h := s+2+asc head-R
  (recordWords z (low.card+h) low.card n).image (List.map (positiveBook low R))

theorem mem_physical (z : Bool) {s b R n : ℕ} {h w : List ℕ}
    (mx : ∀ a∈h, a≤b+1) (hr : b+1<R) (cap : R≤s+1+asc h) :
    w ∈ physical z s R n h ↔ w.length=n ∧ ∃ v, w=R::v ∧
      LegalFrom R (s+2+asc h) v ∧ allowed z w ∧ ¬Bad w ∧ Disjoint (positives h) (positives w) := by
  unfold physical
  rw [initial_map _ _ _ _ _ (by omega) (by omega) (by
    intro a ha
    exact (mem_Ico.mp (mem_sdiff.mp ha).1))]
  rw [show R+(s+2+asc h-R)=s+2+asc h by omega]
  have eq : (∀ a∈w, a=0 ∨ a∈lowerSet h R ∨ R≤a) ↔ Disjoint (positives h) (positives w) := by
    constructor
    · intro hh
      apply disjoint_left.mpr
      intro a ha hw
      have hm := List.mem_toFinset.mp (mem_erase.mp hw).2
      rcases hh a hm with rfl | hl | hl
      · exact (mem_erase.mp ha).1 rfl
      · exact (mem_sdiff.mp hl).2 ha
      · have hlt := mx a (List.mem_toFinset.mp (mem_erase.mp ha).2); omega
    · intro hd a ha
      by_cases hz : a=0
      · exact .inl hz
      by_cases hlt : a<R
      · exact .inr (.inl (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,hlt⟩,
          fun hm => disjoint_left.mp hd hm (mem_erase.mpr ⟨hz,List.mem_toFinset.mpr ha⟩)⟩))
      · exact .inr (.inr (by omega))
  rw [eq]

def tails (z : Bool) (s b n : ℕ) (h : List ℕ) : Finset (List ℕ) :=
  if h.length=n then {[]} else
    (Icc (b+2) (s+1+asc h)).biUnion (fun R => physical z s R (n-h.length) h)

theorem tail_spec (z : Bool) {s b n : ℕ} {h w : List ℕ} (hlen : h.length≤n)
    (mx : ∀ a∈h,a≤b+1) :
    w ∈ tails z s b n h ↔ (h.length=n ∧ w=[]) ∨
      (h.length+w.length=n ∧ ∃ R v, w=R::v ∧ b+1<R ∧ R≤s+1+asc h ∧
        LegalFrom R (s+2+asc h) v ∧ allowed z w ∧ ¬Bad w ∧
          Disjoint (positives h) (positives w)) := by
  by_cases hn : h.length=n
  · rw [tails,if_pos hn,mem_singleton,hn]
    simp only [true_and,Nat.add_eq_left,List.length_eq_zero_iff]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h,_⟩) <;> exact h
  · rw [tails,if_neg hn,mem_biUnion]
    simp only [mem_Icc,hn,false_and,false_or]
    constructor
    · rintro ⟨R,⟨hr,hc⟩,hw⟩
      obtain ⟨hw,v,rfl,leg,ha,hg,hd⟩ := (mem_physical z mx hr hc).mp hw
      exact ⟨by omega,R,v,rfl,hr,hc,leg,ha,hg,hd⟩
    · rintro ⟨hw,R,v,rfl,hr,hc,leg,ha,hg,hd⟩
      exact ⟨R,⟨hr,hc⟩,(mem_physical z mx hr hc).mpr ⟨by omega,v,rfl,leg,ha,hg,hd⟩⟩

def initialPart (b : ℕ) (w : List ℕ) := w.takeWhile (· ≤ b+1)

theorem initialPart_eq (b : ℕ) (h t : List ℕ) (mx : ∀ a∈h, a≤b+1)
    (ht : t=[] ∨ ∃ R v, t=R::v ∧ b+1<R) : initialPart b (h++t)=h := by
  induction h with
  | nil =>
    rcases ht with rfl | ⟨R,v,rfl,hr⟩ <;> simp_all [initialPart]
  | cons a h ih =>
    have ha := mx a (by simp)
    have he := ih (fun x hx => mx x (List.mem_cons_of_mem _ hx))
    simpa [initialPart,ha] using congrArg (a :: ·) he

theorem tail_first {z s b n h v} (hlen : h.length≤n) (mx : ∀ a∈h,a≤b+1)
    (hv : v∈tails z s b n h) : v=[] ∨ ∃ R w, v=R::w ∧ b+1<R := by
  rcases (tail_spec _ hlen mx).mp hv with ⟨_,rfl⟩ | ⟨_,R,w,rfl,hr,_⟩
  · exact .inl rfl
  · exact .inr ⟨R,w,rfl,hr⟩

end
end AscentAvoidance.Records
