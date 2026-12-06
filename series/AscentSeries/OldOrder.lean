import AscentAvoidance.Structure
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Max

/-! Coding the order of distinct, previously seen letters in a block.
Their 231-avoidance permits a binary-tree encoding of length 2k+1. -/
namespace AscentAvoidance.Growth
noncomputable section

def DropTriple (w : List ℕ) : Prop := ∃ a b c, a < b ∧ b < c ∧ [b,c,a].Sublist w

inductive OrderTree where
  | leaf
  | node (left : OrderTree) (label : ℕ) (right : OrderTree)
  deriving DecidableEq

namespace OrderTree
def original : OrderTree → List ℕ
  | leaf => []
  | node l z r => l.original ++ z :: r.original
def ordered : OrderTree → List ℕ
  | leaf => []
  | node l z r => l.ordered ++ r.ordered ++ [z]
def bits : OrderTree → List Bool
  | leaf => [false]
  | node l _ r => true :: (l.bits ++ r.bits)

theorem rearranges (t : OrderTree) : t.original.Perm t.ordered := by
  induction t with
  | leaf => rfl
  | node l z r hl hr =>
    simpa [original,ordered,List.append_assoc] using
      hl.append ((hr.cons z).trans (by simpa using
        (List.perm_middle (l₁ := r.ordered) (l₂ := []) (a := z)).symm))

@[simp] theorem bits_length (t : OrderTree) : t.bits.length = 2*t.original.length+1 := by
  induction t with
  | leaf => rfl
  | node l z r hl hr => simp [bits,original,hl,hr]; omega

private theorem decode {t u : OrderTree} {x y : List Bool} {p q : List ℕ}
    (hs : t.bits++x = u.bits++y) (ho : t.ordered++p = u.ordered++q) :
    t=u ∧ x=y ∧ p=q := by
  induction t generalizing u x y p q with
  | leaf => cases u <;> simp_all [bits,ordered]
  | node l z r il ir =>
    cases u with
    | leaf => simp [bits] at hs
    | node l' z' r' =>
      simp only [bits,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at hs
      simp only [ordered,List.append_assoc,List.singleton_append] at ho
      obtain ⟨rfl,hb,hv⟩ := il hs ho
      obtain ⟨rfl,hx,hz⟩ := ir hb hv
      obtain ⟨rfl,rfl⟩ := List.cons.inj hz
      exact ⟨rfl,hx,rfl⟩

theorem recover {t u : OrderTree} (hb : t.bits=u.bits)
    (ht : t.ordered.Pairwise (· < ·)) (hu : u.ordered.Pairwise (· < ·))
    (same : t.original.toFinset = u.original.toFinset) : t=u := by
  have hm : ∀ a, a∈t.ordered ↔ a∈u.ordered := by
    intro a
    rw [← t.rearranges.mem_iff,← u.rearranges.mem_iff,← List.mem_toFinset, same,List.mem_toFinset]
  have perm := (List.perm_ext_iff_of_nodup (ht.imp (fun h => Nat.ne_of_lt h))
    (hu.imp (fun h => Nat.ne_of_lt h))).mpr hm
  have he := List.eq_of_perm_of_sorted perm (ht.imp (fun h => Nat.le_of_lt h))
    (hu.imp (fun h => Nat.le_of_lt h))
  exact (decode (x := []) (y := []) (p := []) (q := [])
    (by simpa using hb) (by simpa using he)).1

theorem exists_sorted (w : List ℕ) (nd : w.Nodup) (avoid : ¬DropTriple w) :
    ∃ t : OrderTree, t.original=w ∧ t.ordered.Pairwise (· < ·) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases he : w=[]
    · exact ⟨leaf,he.symm,by simp [ordered]⟩
    have hs : w.toFinset.Nonempty := by
      cases w with
      | nil => contradiction
      | cons a v => exact ⟨a,by simp⟩
    let M := w.toFinset.max' hs
    have hm : M∈w := List.mem_toFinset.mp (Finset.max'_mem _ _)
    have hbig (a : ℕ) (ha : a∈w) : a ≤ M := Finset.le_max' _ _ (List.mem_toFinset.mpr ha)
    obtain ⟨l,r,split⟩ := List.append_of_mem hm
    have hnd := nd
    rw [split,List.nodup_append] at hnd
    obtain ⟨hleft,hmr,disj⟩ := hnd
    have hright := (List.nodup_cons.mp hmr).2
    have hlen : l.length + (r.length+1) = n := by simpa [split] using hn
    have sl : l.Sublist w := split ▸ List.sublist_append_left ..
    have sr : r.Sublist w := split ▸ ((List.Sublist.refl r).cons M).trans (List.sublist_append_right ..)
    obtain ⟨tl,el,pl⟩ := ih l.length (by omega) l hleft
      (fun ⟨a,b,c,h₁,h₂,hsub⟩ => avoid ⟨a,b,c,h₁,h₂,hsub.trans sl⟩) rfl
    obtain ⟨tr,er,pr⟩ := ih r.length (by omega) r hright
      (fun ⟨a,b,c,h₁,h₂,hsub⟩ => avoid ⟨a,b,c,h₁,h₂,hsub.trans sr⟩) rfl
    have fromL {a} (ha : a∈tl.ordered) : a∈l := el ▸ (tl.rearranges.mem_iff.mpr ha)
    have fromR {a} (ha : a∈tr.ordered) : a∈r := er ▸ (tr.rearranges.mem_iff.mpr ha)
    have lmax {a} (ha : a∈l) : a<M := by
      have := hbig a (sl.subset ha)
      have hn : a ≠ M := fun h => disj ha (by simp [h])
      omega
    have rmax {a} (ha : a∈r) : a<M := by
      have := hbig a (sr.subset ha)
      have hne : a≠M := fun h => (List.nodup_cons.mp hmr).1 (h ▸ ha)
      omega
    refine ⟨node tl M tr,by simp [original,el,er,split],?_⟩
    simp only [ordered,List.pairwise_append,List.pairwise_singleton,pl,pr,true_and,and_true]
    constructor
    · intro a ha b hb
      have al := fromL ha
      have br := fromR hb
      have hne : a≠b := fun he => disj al (by simpa only [he] using List.mem_cons_of_mem M br)
      by_contra h
      have hs' : [a,M,b].Sublist w := split ▸
        (List.singleton_sublist.mpr al).append ((List.singleton_sublist.mpr br).cons₂ M)
      exact avoid ⟨b,a,M,by omega,lmax al,hs'⟩
    · intro a ha b hb
      have he := List.mem_singleton.mp hb
      subst b
      rcases List.mem_append.mp ha with hl | hr
      · exact lmax (fromL hl)
      · exact rmax (fromR hr)

end OrderTree
end
end AscentAvoidance.Growth
