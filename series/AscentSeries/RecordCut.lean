import AscentSeries.Records
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace AscentAvoidance.Records
open Finset Growth Blocks FirstRank
open scoped BigOperators
noncomputable section

theorem allowed_append (z : Bool) (a b : List ℕ) :
    allowed z (a++b) ↔ allowed z a ∧ allowed z b := by cases z <;> simp [allowed]

private theorem split_at (r : ℕ) (w : List ℕ) :
    ∃ h t, w=h++t ∧ (∀ a∈h,a≤r) ∧ (t=[] ∨ ∃ R v, t=R::v ∧ r<R) := by
  induction w with
  | nil => exact ⟨[],[],rfl,by simp,Or.inl rfl⟩
  | cons a w ih =>
    by_cases ha : a≤r
    · obtain ⟨h,t,he,hb,hr⟩ := ih
      exact ⟨a::h,t,by simp [he],fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ ha) (hb z),hr⟩
    · exact ⟨[],a::w,rfl,by simp,.inr ⟨a,w,rfl,by omega⟩⟩

private theorem final_le (l r : ℕ) (u : List ℕ) (hl : l≤r) (h : ∀ a∈u,a≤r) :
    finalLetter l u ≤ r := by
  induction u generalizing l with
  | nil => exact hl
  | cons a u ih => exact ih a (h _ (by simp)) (fun z hz => h z (List.mem_cons_of_mem _ hz))

def prefixes (z : Bool) (b n : ℕ) : Finset (List ℕ) := (range (n+1)).biUnion (heads z b)

theorem mem_prefixes {z b n h} : h∈prefixes z b n ↔
    h.length≤n ∧ (∀a∈h, a≤b+1) ∧ h.head?=some (b+1) ∧ allowed z h ∧ ¬Bad h := by
  simp only [prefixes,mem_biUnion,mem_range,mem_heads]
  constructor
  · rintro ⟨i,hi,⟨rfl,hb⟩,he,ha,hg⟩; exact ⟨by omega,hb,he,ha,hg⟩
  · rintro ⟨hl,hb,he,ha,hg⟩; exact ⟨_,by omega,⟨rfl,hb⟩,he,ha,hg⟩

theorem cut_iff (z : Bool) {s b n} (hb : b<s) (w : List ℕ) :
    w∈recordWords z s b n ↔ ∃ h∈prefixes z b n, ∃ t∈tails z s b n h, w=h++t := by
  rw [mem_record hb]
  constructor
  · rintro ⟨ln,v,rfl,legal,allowed',good⟩
    obtain ⟨u,t,rfl,small,high⟩ := split_at (b+1) v
    let h := (b+1)::u
    have eqw : (b+1)::(u++t)=h++t := rfl
    rw [eqw] at ln good allowed'
    have mx : ∀a∈h,a≤b+1 := fun a ha => (List.mem_cons.mp ha).elim (fun e => e.le) (small a)
    have len : h.length≤n := by rw [List.length_append] at ln; omega
    have al := (allowed_append ..).mp allowed'
    have hg : ¬Bad h := fun bad => good (bad_mono (List.sublist_append_left ..) bad)
    refine ⟨h,mem_prefixes.mpr ⟨len,mx,rfl,al.1,hg⟩,t,(tail_spec z len mx).mpr ?_,rfl⟩
    rcases high with rfl | ⟨R,rest,rfl,hR⟩
    · exact .inl ⟨by simpa using ln,rfl⟩
    · have hleg := ((legal_append _ _ _ _).mp legal).2
      obtain ⟨cap,next⟩ := hleg
      have prev := final_le (b+1) (b+1) u le_rfl small
      have rise : finalLetter (b+1) u < R := by omega
      have sep := (good_record_cut h rest R (fun a ha => lt_of_le_of_lt (mx a ha) hR)).mp good
      refine .inr ⟨by simpa using ln,R,rest,rfl,hR,cap,?_,al.2,sep.2.1,sep.2.2⟩
      change LegalFrom R (s+2+rises (b+1) u) rest
      have cap' : nextBound (finalLetter (b+1) u) (s+1+rises (b+1) u) R=s+2+rises (b+1) u :=
        by simp [nextBound,rise]; omega
      rwa [cap'] at next
  · rintro ⟨h,hh,t,ht,rfl⟩
    obtain ⟨len,mx,head,ha,hg⟩ := mem_prefixes.mp hh
    cases h with
    | nil => simp at head
    | cons a u =>
      have eq : a=b+1 := by simpa using head
      subst a
      have small := fun a (hm : a∈u) => mx _ (List.mem_cons_of_mem _ hm)
      have hleg := legal_of_bounded (b+1) (s+1) u (fun a hm => by have := small a hm; omega)
      rcases (tail_spec z len mx).mp ht with ⟨hl,rfl⟩ | ⟨hl,R,v,rfl,hR,cap,next,al,sub,disj⟩
      · simpa using (show ((b+1)::u).length=n ∧ ∃ t, (b+1)::u=(b+1)::t ∧
          LegalFrom (b+1) (s+1) t ∧ allowed z ((b+1)::u) ∧ ¬Bad ((b+1)::u) from
          ⟨hl,u,rfl,hleg,ha,hg⟩)
      · have rise : finalLetter (b+1) u<R := lt_of_le_of_lt (final_le _ _ _ le_rfl small) hR
        refine ⟨by simp only [List.length_cons,List.length_append] at hl ⊢; omega,u++R::v,rfl,(legal_append _ _ _ _).mpr ⟨hleg,cap,?_⟩,
          (allowed_append ..).mpr ⟨ha,al⟩,(good_record_cut _ _ _ (fun a hm => (mx _ hm).trans_lt hR)).mpr
          ⟨hg,sub,disj⟩⟩
        change LegalFrom R (s+2+rises (b+1) u) v at next
        have cap' : nextBound (finalLetter (b+1) u) (s+1+rises (b+1) u) R=s+2+rises (b+1) u :=
          by simp [nextBound,rise]; omega
        rwa [cap']

theorem record_sum {A : Type*} [AddCommMonoid A] (F : List ℕ→A) (z : Bool)
    {s b n} (hb : b<s) :
    ∑ w∈recordWords z s b n, F w =
      ∑ h∈prefixes z b n, ∑ t∈tails z s b n h, F (h++t) := by
  classical
  let bundle := fun h => (tails z s b n h).image (fun t => h++t)
  have eq : recordWords z s b n=(prefixes z b n).biUnion bundle := by
    ext w; rw [cut_iff z hb]
    simp [bundle,eq_comm]
  have hd : (prefixes z b n).toSet.PairwiseDisjoint bundle := by
    intro a ha b' hb' hn
    apply disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨u,hu,eu⟩ := mem_image.mp h₁
    obtain ⟨v,hv,ev⟩ := mem_image.mp h₂
    have sa := mem_prefixes.mp ha
    have sb := mem_prefixes.mp hb'
    apply hn
    have e := congrArg (initialPart b) (eu.trans ev.symm)
    simpa only [initialPart_eq b a u sa.2.1 (tail_first sa.1 sa.2.1 hu),
      initialPart_eq b b' v sb.2.1 (tail_first sb.1 sb.2.1 hv)] using e
  rw [eq,sum_biUnion hd]
  apply sum_congr rfl
  intro h _
  exact sum_image (fun _ _ _ _ h => List.append_cancel_left h)

theorem tail_sum {A : Type*} [AddCommMonoid A] (F : List ℕ→A) (z : Bool)
    {s b n h} (hh : h∈prefixes z b n) :
    ∑ t∈tails z s b n h,F t =
      if h.length=n then F [] else ∑ R∈Icc (b+2) (s+1+asc h),
        let low := lowerSet h R
        let slack := s+2+asc h-R
        ∑ v∈recordWords z (low.card+slack) low.card (n-h.length),F (v.map (positiveBook low R)) := by
  classical
  obtain ⟨_,mx,_⟩ := mem_prefixes.mp hh
  by_cases hn : h.length=n
  · simp [tails,hn]
  · rw [tails,if_neg hn,if_neg hn,sum_biUnion]
    · apply sum_congr rfl
      intro R hR
      obtain ⟨hr,hc⟩ := mem_Icc.mp hR
      have inc := positiveBook_inc (R := R) (low := lowerSet h R) (by omega)
        (fun a ha => mem_Ico.mp (mem_sdiff.mp ha).1)
      exact sum_image (fun _ _ _ _ he => List.map_injective_iff.mpr inc.injective he)
    · intro i hi j hj hn'
      apply disjoint_left.mpr
      intro v hv hw
      obtain ⟨_,t,et,_⟩ := (mem_physical z mx (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).mp hv
      obtain ⟨_,t',et',_⟩ := (mem_physical z mx (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).mp hw
      exact hn' (List.cons.inj (et.symm.trans et')).1

end
end AscentAvoidance.Records
