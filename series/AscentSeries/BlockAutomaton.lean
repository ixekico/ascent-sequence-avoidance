import AscentSeries.WordAutomaton
import Mathlib.Tactic.DeriveFintype
namespace AscentAvoidance.Records
open Finset Growth FirstRank Blocks
noncomputable section

def hasPair (w : List ℕ) (a : ℕ) : Prop := ∃ b,a<b ∧ [a,b].Sublist w

theorem hasPair_snoc (w : List ℕ) (a z : ℕ) :
    hasPair (w++[z]) a ↔ hasPair w a ∨ a∈w ∧ a<z := by
  constructor
  · rintro ⟨b,hab,hs⟩
    rcases (sublist_snoc (p := [a]) (a := b) (z := z)).mp hs with h | ⟨rfl,h⟩
    · exact .inl ⟨_,hab,h⟩
    · exact .inr ⟨List.singleton_sublist.mp h,hab⟩
  · rintro (⟨b,hab,hs⟩ | ⟨hm,hz⟩)
    · exact ⟨b,hab,hs.trans (List.sublist_append_left ..)⟩
    · exact ⟨z,hz,(List.singleton_sublist.mpr hm).append (List.Sublist.refl [z])⟩

theorem bad_snoc (w : List ℕ) (z : ℕ) :
    Bad (w++[z]) ↔ Bad w ∨ 0<z ∧ hasPair w z := by
  constructor
  · rintro ⟨a,b,ha,hab,hs⟩
    rcases (sublist_snoc (p := [a,b]) (a := a) (z := z)).mp hs with h | ⟨rfl,h⟩
    · exact .inl ⟨a,b,ha,hab,h⟩
    · exact .inr ⟨ha,b,hab,h⟩
  · rintro (h | ⟨hz,b,hb,hs⟩)
    · exact bad_mono (List.sublist_append_left ..) h
    · exact ⟨z,b,hz,hb,hs.append (List.Sublist.refl [z])⟩

structure BlockState (j Q : ℕ) where
  last : Fin (j+2)
  seen : Finset (Fin (j+2))
  shadow : Finset (Fin (j+2))
  bad : Bool
  level : Fin (Q+1)
  deriving DecidableEq, Fintype

def boundedLetter (j a : ℕ) : Fin (j+2) := ⟨min a (j+1),by omega⟩
def blockStart (j Q : ℕ) : BlockState j Q :=
  ⟨⟨j+1,by omega⟩,{⟨j+1,by omega⟩},∅,false,⟨0,by omega⟩⟩

def blockStep {j Q} (i : BlockState j Q) (a : ℕ) : BlockState j Q :=
  let c := boundedLetter j a
  ⟨c,insert c i.seen,i.shadow ∪ i.seen.filter (fun x => x.val<c.val),
    i.bad || decide (0<c.val ∧ c∈i.shadow),
    ⟨min Q (i.level.val+(if i.last.val<c.val then 1 else 0)),by omega⟩⟩

def representsBlock {j Q} (i : BlockState j Q) (u : List ℕ) :=
  i.last.val=finalLetter (j+1) u ∧ (∀ k, k∈i.seen ↔ k.val∈(j+1)::u) ∧
  (∀ k, k∈i.shadow ↔ hasPair ((j+1)::u) k.val) ∧
  (i.bad=true ↔ Bad ((j+1)::u)) ∧ i.level.val=min Q (rises (j+1) u)

theorem blockStart_rep (j Q : ℕ) : representsBlock (blockStart j Q) [] := by
  refine ⟨rfl,?_,?_,?_,by simp [blockStart,rises]⟩
  · intro k; simp [blockStart,Fin.ext_iff]
  · intro k; simp only [blockStart,not_mem_empty,false_iff]; rintro ⟨b,_,h⟩
    have := h.length_le; simp at this
  · simp only [blockStart,Bool.false_eq_true,false_iff]; rintro ⟨a,b,_,_,h⟩
    have := h.length_le; simp at this

theorem blockStep_rep {j Q a u} {i : BlockState j Q} (h : representsBlock i u) (ha : a≤j+1) :
    representsBlock (blockStep i a) (u++[a]) := by
  obtain ⟨last,seen,shadow,bad,level⟩ := h
  have cval : (boundedLetter j a).val=a := min_eq_left ha
  have ends (l : ℕ) (v : List ℕ) : finalLetter l (v++[a])=a ∧
      rises l (v++[a])=rises l v+(if finalLetter l v<a then 1 else 0) := by
    induction v generalizing l with
    | nil => simp [finalLetter,rises]
    | cons z v ih => obtain ⟨he,hr⟩ := ih z
                     simp [finalLetter,rises,he,hr,Nat.add_assoc]
  obtain ⟨hl,hr⟩ := ends (j+1) u
  have app : (j+1)::(u++[a])=((j+1)::u)++[a] := rfl
  refine ⟨by simpa [blockStep,cval] using hl.symm,?_,?_,?_,?_⟩
  · intro k
    simp only [app,blockStep,mem_insert,seen,List.mem_append,List.mem_singleton,Fin.ext_iff,cval]
    tauto
  · intro k; simp only [app,blockStep,mem_union,mem_filter,cval,shadow,seen,hasPair_snoc]
  · simp only [app,blockStep,Bool.or_eq_true,decide_eq_true_eq,bad,shadow,cval,bad_snoc]
  · simp only [blockStep,level,last,cval,hr]
    split <;> omega

theorem read_rep {j Q} (u v : List ℕ) (i : BlockState j Q) (hi : representsBlock i u)
    (hv : ∀ a∈v,a≤j+1) : representsBlock (readWord blockStep i v) (u++v) := by
  induction v generalizing u i with
  | nil => simpa [readWord] using hi
  | cons a v ih =>
    simpa [readWord,List.append_assoc] using ih (u++[a]) (blockStep i a)
      (blockStep_rep hi (hv _ (by simp))) (fun x hx => hv _ (List.mem_cons_of_mem _ hx))

def accepts {j Q} (mark : ℕ→Bool) (i : BlockState j Q) : Prop :=
  (∀ c : Fin (j+2), 0<c.val → c∈i.seen) ∧ i.bad=false ∧ mark i.level.val=true

theorem accepts_rep {j Q} (mark : ℕ→Bool) (bounded : ∀ n, mark (min Q n)=mark n)
    (u : List ℕ) (i : BlockState j Q) (h : representsBlock i u) :
    accepts mark i ↔ (∀ a,0<a → a≤j+1 → a∈(j+1)::u) ∧ ¬Bad ((j+1)::u) ∧
      mark (asc ((j+1)::u))=true := by
  obtain ⟨_,seen,_,bad,level⟩ := h
  have flags : i.bad=false ↔ ¬Bad ((j+1)::u) := by rw [← bad]; cases i.bad <;> decide
  simp only [accepts,flags,level,bounded,asc,seen]
  constructor
  · rintro ⟨use,g,m⟩; exact ⟨fun a h₁ h₂ => use ⟨a,by omega⟩ h₁,g,m⟩
  · rintro ⟨use,g,m⟩; exact ⟨fun c h => use c.val h (by have := c.isLt; omega),g,m⟩

def marked (j : ℕ) (mark : ℕ→Bool) (p z : ℕ) : ℚ :=
  ∑ v∈atoms j p z, if mark (asc v)=true then 1 else 0

theorem marked_rational (j Q : ℕ) (mark : ℕ→Bool) (bounded : ∀ n, mark (min Q n)=mark n) :
    bi (marked j mark)∈ratTwo := by
  classical
  let fini := fun i : BlockState j Q => if accepts mark i then (1:ℚ) else 0
  let start := blockStart j Q
  let A := j+1
  have identity : bi (marked j mark)=bx*bi (weightedWords A blockStep fini start) := by
    apply PowerSeries.ext; intro p; apply PowerSeries.ext; intro z
    change atDegree p z (bi _)=atDegree p z (bx*bi _)
    rw [at_bi,at_bx]
    cases p with
    | zero =>
      rw [if_pos rfl]; apply sum_eq_zero; intro v hv; exact (Nat.lt_irrefl 0 (atom_positive hv)).elim
    | succ p =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,at_bi]
      let poss := allWords (A+1) (p+z)
      let pred := fun u => u.count 0=z ∧ accepts mark (readWord blockStep start u)
      have equiv : ((atoms j (p+1) z).filter (fun v => mark (asc v)=true)) =
          (poss.filter pred).image ((j+1)::·) := by
        ext w
        rw [mem_filter,atom_iff,mem_image]
        constructor
        · rintro ⟨⟨len,hd,mx,use,good,hz⟩,hm⟩
          cases w with
          | nil => simp at hd
          | cons a v =>
            have he : a=j+1 := by simpa using hd
            subst a
            have small := fun a (ha : a∈v) => mx a (List.mem_cons_of_mem _ ha)
            have rep := read_rep [] v start (blockStart_rep ..) small
            refine ⟨v,mem_filter.mpr ⟨(mem_allWords ..).mpr ⟨by simp at len; omega,
              fun a ha => Nat.lt_succ_of_le (small a ha)⟩,?_,?_⟩,rfl⟩
            · simpa using hz
            · exact (accepts_rep mark bounded v _ rep).mpr ⟨use,good,hm⟩
        · rintro ⟨v,hv,rfl⟩
          obtain ⟨ok,hz,fin⟩ := mem_filter.mp hv
          obtain ⟨len,mx⟩ := (mem_allWords ..).mp ok
          have small (a) (ha : a∈v) : a≤j+1 := Nat.le_of_lt_succ (mx a ha)
          have rep := read_rep [] v start (blockStart_rep ..) small
          obtain ⟨use,good,hm⟩ := (accepts_rep mark bounded v _ rep).mp fin
          exact ⟨⟨by simp [len]; omega,rfl,fun a ha => (List.mem_cons.mp ha).elim
            (fun eq => eq ▸ le_rfl) (small a),use,good,by simpa using hz⟩,hm⟩
      unfold marked weightedWords
      rw [← sum_filter,← sum_filter]
      change (∑ _v∈_, (1:ℚ))=∑ w∈poss.filter _, fini (readWord blockStep start w)
      rw [show (∑ w∈poss.filter (fun w => w.count 0=z),fini (readWord blockStep start w))=
          ∑ _w∈poss.filter pred,(1:ℚ) by
        dsimp only [fini]; rw [← sum_filter,filter_filter]]
      rw [equiv,sum_image (fun _ _ _ _ e => (List.cons.inj e).2)]
  rw [identity]
  exact ratTwo.mul_mem rat_x (finite_language_rational A blockStep fini start)

end
end AscentAvoidance.Records
