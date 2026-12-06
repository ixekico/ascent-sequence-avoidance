import AscentSeries.RecordMatrix
namespace AscentAvoidance.Records
open Finset Blocks Growth
noncomputable section

def smallWords (cap n : ℕ) := (range (n+1)).biUnion (allWords (cap+1))
theorem mem_smallWords (cap n : ℕ) (w : List ℕ) :
    w∈smallWords cap n ↔ w.length≤n ∧ ∀ a∈w,a≤cap := by
  simp only [smallWords,mem_biUnion,mem_range,mem_allWords,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,h,rfl,hb⟩; exact ⟨h,hb⟩
  · rintro ⟨h,hb⟩; exact ⟨_,h,rfl,hb⟩

def boundary (cap : ℕ) (v : List ℕ) : Prop := v=[] ∨ ∃ R t,v=R::t ∧ cap<R

theorem split_small (cap : ℕ) (w : List ℕ) : ∃ u v, w=u++v ∧
    (∀ a∈u,a≤cap) ∧ boundary cap v := by
  induction w with
  | nil => exact ⟨[],[],rfl,by simp,.inl rfl⟩
  | cons a w ih =>
    by_cases ha : a≤cap
    · obtain ⟨u,v,rfl,hu,hv⟩ := ih
      exact ⟨a::u,v,rfl,fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (hu x),hv⟩
    · exact ⟨[],a::w,rfl,by simp,.inr ⟨a,w,rfl,by omega⟩⟩

theorem take_small (cap : ℕ) {u v : List ℕ} (hu : ∀ a∈u,a≤cap) (hv : boundary cap v) :
    (u++v).takeWhile (fun a => decide (a≤cap))=u := by
  induction u with
  | nil => rcases hv with rfl | ⟨R,t,rfl,hr⟩ <;> simp_all
  | cons a u ih =>
    have ha := hu a (by simp)
    simpa [ha] using congrArg (a :: ·) (ih (fun b hb => hu _ (List.mem_cons_of_mem _ hb)))

/-- Split the tail after the initial zero at its first letter above cap.
T enumerates exactly the possible completions after the unique prefix. -/
theorem count_cut (mode : Mode) (cap n : ℕ) (T : List ℕ→Finset (List ℕ))
    (spec : ∀ u∈smallWords cap n, ∀ v, v∈T u ↔ boundary cap v ∧
          (0::(u++v))∈enumerate mode (n+1)) :
    (count mode (n+1):ℚ) =
      ∑ l∈range (n+1), ∑ u∈allWords (cap+1) l, ((T u).card:ℚ) := by
  classical
  let U := smallWords cap n
  let fam := fun u => (T u).image (fun v => 0::(u++v))
  have eq : (enumerate mode (n+1)).toFinset=U.biUnion fam := by
    ext w
    rw [List.mem_toFinset,mem_biUnion]
    constructor
    · intro hw
      obtain ⟨len,asc,_⟩ := (enumerate_spec ..).mp hw
      cases w with
      | nil => simp at len
      | cons a w =>
        obtain ⟨rfl,_⟩ := asc
        obtain ⟨u,v,rfl,small,last⟩ := split_small cap w
        have hu : u∈smallWords cap n := (mem_smallWords ..).mpr ⟨by simp at len; omega,small⟩
        exact ⟨u,hu,mem_image.mpr ⟨v,(spec u hu v).mpr ⟨last,hw⟩,rfl⟩⟩
    · rintro ⟨u,hu,hm⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      exact ((spec u hu v).mp hv).2
  have dis : U.toSet.PairwiseDisjoint fam := by
    intro u hu u' hu' ne
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨v,hv,eq₁⟩ := mem_image.mp hw
    obtain ⟨v',hv',eq₂⟩ := mem_image.mp hw'
    have same := (List.cons.inj (eq₁.trans eq₂.symm)).2
    apply ne
    have ht := congrArg (List.takeWhile (fun a => decide (a≤cap))) same
    rwa [take_small cap ((mem_smallWords ..).mp hu).2 ((spec _ hu _).mp hv).1,
      take_small cap ((mem_smallWords ..).mp hu').2 ((spec _ hu' _).mp hv').1] at ht
  have dl : (range (n+1)).toSet.PairwiseDisjoint (allWords (cap+1)) := by
    intro i _ j _ ne
    exact disjoint_left.mpr (fun w hi hj => ne
      (((mem_allWords ..).mp hi).1.symm.trans ((mem_allWords ..).mp hj).1))
  have eqN : count mode (n+1)=∑ l∈range (n+1), ∑ u∈allWords (cap+1) l, (T u).card := by
    rw [← sum_biUnion dl]
    change (enumerate mode (n+1)).length=_
    rw [← List.toFinset_card_of_nodup (enumerate_nodup ..),eq,card_biUnion dis]
    apply sum_congr rfl
    intro u _
    exact card_image_of_injective _ (fun v₁ v₂ e => List.append_cancel_left (List.cons.inj e).2)
  exact_mod_cast eqN

theorem binary_bounded (l B : ℕ) (w : List ℕ) (hb : 1≤B) (hw : ∀ a∈w,a≤1) :
    LegalFrom l B w := legal_of_bounded l B w (fun a h => (hw a h).trans hb)

private theorem zero_pre (u : List ℕ) (hu : ∀ a∈u,a≤0) (v : List ℕ) :
    LegalFrom 0 1 (u++v) ↔ LegalFrom 0 1 v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have h : a=0 := Nat.le_zero.mp (hu a (by simp))
    simpa [h,LegalFrom,nextBound] using ih (fun b hb => hu b (List.mem_cons_of_mem _ hb))

private theorem bad_zero_pre (u : List ℕ) (hu : ∀ a∈u,a≤0) (v : List ℕ) :
    Bad (u++v) ↔ Bad v := by
  constructor
  · rintro ⟨a,b,ha,hab,hs⟩
    exact ⟨a,b,ha,hab,(skip_prefix u (fun h => by have := hu a h; omega)).mp hs⟩
  · exact bad_mono (List.sublist_append_right u v)

def emptyTail (l n : ℕ) : Finset (List ℕ) := if l=n then {[]} else ∅
theorem mem_emptyTail (l n : ℕ) (v : List ℕ) : v∈emptyTail l n ↔ l=n ∧ v=[] := by
  by_cases h : l=n <;> simp [emptyTail,h]
theorem emptyTail_card (l n : ℕ) : (emptyTail l n).card=if l=n then 1 else 0 := by
  by_cases h : l=n <;> simp [emptyTail,h]

def singleTail (n : ℕ) (u : List ℕ) := emptyTail u.length n ∪ recordWords true 1 0 (n-u.length)

theorem single_spec (n : ℕ) (u : List ℕ) (hu : u∈smallWords 0 n) (v : List ℕ) :
    v∈singleTail n u ↔ boundary 0 v ∧ (0::(u++v))∈enumerate .middle (n+1) := by
  obtain ⟨hlen,hzero⟩ := (mem_smallWords ..).mp hu
  rw [singleTail,mem_union,mem_emptyTail,mem_record (by decide : 0<1),enumerate_spec]
  have middle : Forbidden .middle (0::(u++v)) ↔ Bad v :=
    (middle_iff_positive_triple _).trans (bad_zero_pre u hzero v)
  simp only [Ascent,true_and,middle,List.length_cons,List.length_append,Nat.add_left_inj,zero_pre u hzero]
  cases v with
  | nil => simp [boundary,LegalFrom,Bad]
  | cons a v =>
    simp only [List.cons_ne_nil,and_false,false_or,List.cons.injEq,exists_and_left,exists_eq',
      List.length_cons,boundary,allowed,true_or,LegalFrom,zero_add]
    constructor
    · rintro ⟨hl,t,⟨rfl,rfl⟩,leg,_,hg⟩
      exact ⟨⟨1,_,⟨rfl,rfl⟩,by decide⟩,by omega,⟨by decide,by simpa [nextBound] using leg⟩,hg⟩
    · rintro ⟨⟨R,t,⟨rfl,rfl⟩,hp⟩,hl,⟨ha,leg⟩,hg⟩
      have eq : a=1 := by omega
      subst a
      exact ⟨by omega,_,⟨rfl,rfl⟩,by simpa [nextBound] using leg,True.intro,hg⟩

end
end AscentAvoidance.Records
