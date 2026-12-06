import AscentSeries.PrefixCut
namespace AscentAvoidance.Records
open Finset Blocks Growth FirstRank
noncomputable section

def bump : ℕ → ℕ | 0 => 0 | a+1 => a+2
theorem bump_inc : StrictMono bump := by
  intro a b h; cases a <;> cases b <;> simp_all [bump]

def highWords (s b L : ℕ) :=
  ((recordWords true s b L).filter (fun w => 0∉w)).image (List.map bump)

theorem mem_highWords {s b L} (hb : b<s) (w : List ℕ) :
    w∈highWords s b L ↔ w.length=L ∧ ∃ t, w=(b+2)::t ∧ LegalFrom (b+2) (s+2) t ∧
       (∀ a∈w,2≤a) ∧ ¬Bad w := by
  have leg (t : List ℕ) : LegalFrom (b+2) (s+2) (t.map bump) ↔ LegalFrom (b+1) (s+1) t := by
    apply legal_map bump_inc (b+1) (s+1) (s+2) t
    intro k
    rw [show s+1+k=(s+k)+1 by omega]; simp [bump]; omega
  have large (v : List ℕ) : (∀ a∈v.map bump,2≤a) ↔ 0∉v := by
    constructor
    · intro hl hm
      exact (by have h := hl (bump 0) (List.mem_map_of_mem hm); simp [bump] at h)
    · intro hn a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      cases x with
      | zero => exact (hn hx).elim
      | succ x => simp [bump]
  constructor
  · intro hw; obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hv,hz⟩ := mem_filter.mp hv
    obtain ⟨hl,t,rfl,legal,_,good⟩ := (mem_record hb _).mp hv
    exact ⟨by simpa using hl,t.map bump,rfl,(leg _).mpr legal,(large _).mpr hz,
      fun h => good ((bad_map bump_inc rfl _).mp h)⟩
  · rintro ⟨hl,t,rfl,legal,high,good⟩
    obtain ⟨v,ev⟩ := inverse_word bump t (fun a ha => by
      have h := high a (List.mem_cons_of_mem _ ha)
      exact ⟨a-1,by obtain ⟨q,rfl⟩ : ∃ q, a=q+2 := ⟨a-2,by omega⟩; simp [bump]⟩)
    have eq : ((b+1)::v).map bump=(b+2)::t := by simp [bump,ev]
    refine mem_image.mpr ⟨(b+1)::v,mem_filter.mpr ⟨(mem_record hb _).mpr
      ⟨by simpa only [← eq,List.length_map] using hl,v,rfl,(leg _).mp (ev ▸ legal),Or.inl rfl,
       fun h => good (eq ▸ (bad_map bump_inc rfl _).mpr h)⟩,(large _).mp (eq ▸ high)⟩,eq⟩

theorem highWords_card (s b L : ℕ) : ((highWords s b L).card:ℚ)=number s b L 0 := by
  rw [highWords,card_image_of_injective _ (List.map_injective_iff.mpr bump_inc.injective)]
  unfold number
  simp only [Nat.add_zero,delta,List.count_eq_zero]
  rw [← sum_filter]
  simp

private theorem last_binary (u : List ℕ) (low : ∀ a∈u,a≤1) : finalLetter 0 u≤1 := by
  have aux (a : ℕ) (u : List ℕ) (h : a≤1) (low : ∀ x∈u,x≤1) : finalLetter a u≤1 := by
    induction u generalizing a with
    | nil => exact h
    | cons z u ih => exact ih z (low _ (by simp)) (fun x hx => low x (List.mem_cons_of_mem _ hx))
  exact aux _ _ (by decide) low

theorem positive_rise_one (u : List ℕ) (low : ∀ a∈u, a≤1) (rise : 0<rises 0 u) : 1∈u := by
  by_contra no
  have aux (v : List ℕ) (zero : ∀ a∈v,a=0) : rises 0 v=0 := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      simp [rises,zero a (by simp),ih (fun b hb => zero b (List.mem_cons_of_mem _ hb))]
  have hz := aux u (fun a ha => by have := low a ha; by_contra hn; exact no ((by omega : a=1) ▸ ha))
  omega

private theorem both_good {u v : List ℕ} (small : ∀ a∈u,a≤1) (hi : ∀ a∈v,2≤a) :
    Forbidden .both (0::(u++v)) ↔ Bad v := by
  rw [show 0::(u++v)=(0::u)++v from rfl,binary_cut _ _ small hi]
  constructor
  · rintro ⟨a,b,hab,hs⟩
    exact ⟨a,b,by have := hi _ (hs.subset (by simp : a∈[a,b,a])); omega,hab,hs⟩
  · rintro ⟨a,b,_,hab,hs⟩; exact ⟨a,b,hab,hs⟩

theorem after_high {u v : List ℕ} {R n : ℕ} (hr : 1<R) (small : ∀ a∈u,a≤1) :
    (0::(u++R::v))∈enumerate .both (n+1) ↔
      u.length+(R::v).length=n ∧ R≤rises 0 u+1 ∧ LegalFrom R (rises 0 u+2) v ∧
      (∀ a∈R::v,2≤a) ∧ ¬Bad (R::v) := by
  have hlast : finalLetter 0 u<R := (last_binary u small).trans_lt hr
  have bounded := binary_bounded 0 1 u le_rfl small
  have legal : LegalFrom 0 1 (u++R::v) ↔ R≤rises 0 u+1 ∧ LegalFrom R (rises 0 u+2) v := by
    rw [legal_append]
    simp [bounded,LegalFrom,nextBound,hlast,Nat.add_comm,Nat.add_left_comm,
      show 1+(1+rises 0 u)=2+rises 0 u by omega]
  rw [enumerate_spec]
  simp only [List.length_cons,List.length_append,Nat.add_left_inj,Ascent,true_and,legal]
  constructor
  · rintro ⟨hl,⟨cap,next⟩,good⟩
    have one := positive_rise_one u small (by omega)
    have high (a : ℕ) (ha : a∈R::v) : 2≤a := by
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · by_cases ok : 2≤a
        · exact ok
        exfalso
        have ends : a=0 ∨ a=1 := by omega
        have seq : [0,1,R,a].Sublist (0::(u++R::v)) :=
          ((List.singleton_sublist.mpr one).append ((List.singleton_sublist.mpr ha).cons₂ R)).cons₂ 0
        exact good ⟨0,1,R,a,by decide,hr,by simpa only [endings,List.mem_cons,List.not_mem_nil,or_false] using ends,seq⟩
    exact ⟨hl,cap,next,high,fun h => good ((both_good small high).mpr h)⟩
  · rintro ⟨hl,cap,next,high,good⟩
    exact ⟨hl,⟨cap,next⟩,fun h => good ((both_good small high).mp h)⟩

def pairTail (n : ℕ) (u : List ℕ) :=
  emptyTail u.length n ∪ (range (rises 0 u)).biUnion (fun b => highWords (rises 0 u) b (n-u.length))

theorem pair_spec (n : ℕ) (u : List ℕ) (hu : u∈smallWords 1 n) (v : List ℕ) :
    v∈pairTail n u ↔ boundary 1 v ∧ (0::(u++v))∈enumerate .both (n+1) := by
  obtain ⟨hlen,small⟩ := (mem_smallWords ..).mp hu
  have stop : (0::(u++[]))∈enumerate .both (n+1) ↔ u.length=n := by
    rw [enumerate_spec]
    have he := both_good (v := []) small (by simp)
    simp only [List.append_nil] at he
    simp [he,Ascent,binary_bounded 0 1 u le_rfl small,Bad]
  rw [pairTail,mem_union,mem_emptyTail,mem_biUnion]
  constructor
  · rintro (⟨len,rfl⟩ | ⟨b,hb,hw⟩)
    · exact ⟨.inl rfl,stop.mpr len⟩
    · obtain ⟨len,t,rfl,legal,high,good⟩ := (mem_highWords (mem_range.mp hb) _).mp hw
      exact ⟨.inr ⟨_,_,rfl,by omega⟩,(after_high (by omega) small).mpr
        ⟨by omega,by have := mem_range.mp hb; omega,legal,high,good⟩⟩
  · rintro ⟨hv,hw⟩
    rcases hv with rfl | ⟨R,t,rfl,hr⟩
    · exact .inl ⟨stop.mp hw,rfl⟩
    · obtain ⟨len,cap,legal,high,good⟩ := (after_high hr small).mp hw
      have hb : R-2<rises 0 u := by omega
      refine .inr ⟨R-2,mem_range.mpr hb,(mem_highWords hb _).mpr
        ⟨by omega,t,by rw [show R-2+2=R by omega],?_,high,good⟩⟩
      rwa [show R-2+2=R by omega]

theorem pairTail_card (n : ℕ) (u : List ℕ) :
    ((pairTail n u).card:ℚ) = delta u.length n +
      ∑ b∈range (rises 0 u), number (rises 0 u) b (n-u.length) 0 := by
  classical
  let fam := fun b => highWords (rises 0 u) b (n-u.length)
  have root {b v} (hb : b∈range (rises 0 u)) (hw : v∈fam b) : v.head?=some (b+2) := by
    obtain ⟨_,t,rfl,_⟩ := (mem_highWords (mem_range.mp hb) _).mp hw; rfl
  have dis : (range (rises 0 u)).toSet.PairwiseDisjoint fam := by
    intro i hi j hj ne
    exact disjoint_left.mpr (fun _ h₁ h₂ => ne (by simpa using (root hi h₁).symm.trans (root hj h₂)))
  have ds : Disjoint (emptyTail u.length n) ((range (rises 0 u)).biUnion fam) := by
    apply disjoint_left.mpr; intro v he hm
    obtain ⟨_,rfl⟩ := (mem_emptyTail ..).mp he
    obtain ⟨b,hb,hh⟩ := mem_biUnion.mp hm
    have := root hb hh; simp at this
  rw [pairTail,card_union_of_disjoint ds,card_biUnion dis,emptyTail_card,Nat.cast_add,Nat.cast_sum]
  simp only [fam,highWords_card,delta,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

end
end AscentAvoidance.Records
