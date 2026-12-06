import AscentSeries.NormalizedBlocks
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace AscentAvoidance.Records
open Finset Blocks Growth FirstRank
noncomputable section

def small (b : ℕ) (w : List ℕ) := (positives w).erase (b+1)

theorem support_head {b n w} (hh : w∈heads true b n) :
    small b w ⊆ Icc 1 b ∧ positives w=insert (b+1) (small b w) := by
  obtain ⟨⟨_,mx⟩,hd,_⟩ := (mem_heads ..).mp hh
  have root : b+1∈w := by cases w <;> simp_all
  have mem : b+1∈positives w := mem_erase.mpr ⟨by omega,List.mem_toFinset.mpr root⟩
  refine ⟨?_,(insert_erase mem).symm⟩
  intro a ha
  obtain ⟨ne,ha⟩ := mem_erase.mp ha
  obtain ⟨nz,ha⟩ := mem_erase.mp ha
  have := mx a (List.mem_toFinset.mp ha)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

def headSpace (b p z : ℕ) := (heads true b (p+z)).filter (fun w => w.count 0=z)

theorem head_sum {D : Type*} [AddCommMonoid D] (F : ℕ → ℕ → D) (b p z : ℕ) :
    ∑ w∈headSpace b p z, F (small b w).card (asc w) =
    ∑ j∈range (b+1), b.choose j • ∑ v∈atoms j p z, F j (asc v) := by
  classical
  let sub := (Icc 1 b).powerset
  let bundle := fun A : Finset ℕ => (atoms A.card p z).image (List.map (positiveBook A (b+1)))
  have valid {A : Finset ℕ} (ha : A∈sub) : A∈letters b A.card :=
    mem_powersetCard.mpr ⟨mem_powerset.mp ha,rfl⟩
  have eq : headSpace b p z = sub.biUnion bundle := by
    ext w
    constructor
    · intro hw
      obtain ⟨hh,hz⟩ := mem_filter.mp hw
      obtain ⟨hs,he⟩ := support_head hh
      exact mem_biUnion.mpr ⟨_,mem_powerset.mpr hs,(head_relabel (valid (mem_powerset.mpr hs)) _).mpr ⟨hh,hz,he⟩⟩
    · intro hw
      obtain ⟨A,ha,h⟩ := mem_biUnion.mp hw
      obtain ⟨hh,hz,_⟩ := (head_relabel (valid ha) _).mp h
      exact mem_filter.mpr ⟨hh,hz⟩
  have recover {A : Finset ℕ} {w} (ha : A∈sub) (hw : w∈bundle A) : small b w=A := by
    have ht : b+1∉A := fun hx => by have := (mem_Icc.mp (mem_powerset.mp ha hx)).2; omega
    simp only [small,((head_relabel (valid ha) w).mp hw).2.2,erase_insert ht]
  have hd : sub.toSet.PairwiseDisjoint bundle := by
    intro A ha B hb ne
    exact disjoint_left.mpr (fun w h₁ h₂ => ne ((recover ha h₁).symm.trans (recover hb h₂)))
  rw [eq,sum_biUnion hd]
  calc
    _ = ∑ A∈sub, ∑ v∈atoms A.card p z, F A.card (asc v) := by
      apply sum_congr rfl
      intro A hA
      have inc : StrictMono (positiveBook A (b+1)) := positiveBook_inc (by omega) (fun a ha =>
        ⟨(mem_Icc.mp (mem_powerset.mp hA ha)).1,by have := (mem_Icc.mp (mem_powerset.mp hA ha)).2; omega⟩)
      rw [show bundle A=_ from rfl,sum_image (fun _ _ _ _ he => List.map_injective_iff.mpr inc.injective he)]
      apply sum_congr rfl
      intro w hw
      rw [recover hA (mem_image_of_mem _ hw),asc_map inc]
    _ = _ := by
      dsimp only [sub]
      let f := fun j => ∑ v∈atoms j p z, F j (asc v)
      change (∑ A∈(Icc 1 b).powerset, f A.card) = _
      rw [sum_powerset]
      simp_rw [sum_powersetCard]
      simp [Nat.card_Icc,f]

private theorem gap_le (a : ℕ) (w : List ℕ) (i : ℕ) : gap a w i≤1 := by
  induction w generalizing a i with
  | nil => simp [gap]
  | cons b w ih => cases i with
    | zero => simp [gap,cost]; split <;> decide
    | succ i => exact ih b i

theorem bare_asc_le {j p : ℕ} {w : List ℕ} (hw : w∈blockWords j p) : asc w≤j := by
  induction j generalizing p w with
  | zero =>
    obtain ⟨_,hb⟩ := (blockWords_spec ..).mp hw
    obtain ⟨_,he⟩ := (bare_zero _).mp hb
    have aux (n : ℕ) : asc (List.replicate n 0)=0 := by
      have aux' (k : ℕ) : rises 0 (List.replicate k 0)=0 := by
        induction k with
        | zero => rfl
        | succ k ih => simp only [List.replicate_succ,rises,lt_self_iff_false,if_false,Nat.zero_add,ih]
      cases n <;> simp [asc,List.replicate_succ,aux']
    rw [he,aux]
  | succ j ih =>
    simp only [blockWords,List.mem_flatMap,List.mem_map,List.mem_range] at hw
    obtain ⟨m,hm,v,hv,i,hi,rfl⟩ := hw
    have hl := ((blockWords_spec ..).mp hv).1
    have hq := ih hv
    cases v with
    | nil => simp at hl; omega
    | cons a v =>
      rw [insert_asc a v i _ (by simp at hl; omega) (by omega)]
      have := gap_le a v i
      omega

private theorem decoration_rise (w d : List ℕ) (hl : w.length=d.length) :
    asc (decorated w d) ≤ asc w+d.sum := by
  induction w generalizing d with
  | nil => cases d <;> simp_all [decorated,expand,asc]
  | cons a w ih =>
    cases d with
    | nil => simp at hl
    | cons k d =>
      cases w with
      | nil => have hd : d=[] := by simpa using hl.symm
               subst d
               change asc ((a+1)::(List.replicate k 0 ++ [])) ≤ _
               rw [List.append_nil,Blocks.zeros_asc]; exact Nat.zero_le _
      | cons b w =>
        cases d with
        | nil => simp at hl
        | cons l d =>
          have rec := ih (l::d) (by simpa using hl)
          change asc ((a+1)::(List.replicate k 0 ++ (b+1)::(List.replicate l 0 ++ expand (w.zip d)))) ≤ _
          rw [Blocks.add_gap]
          change gapMark a b k + asc (decorated (b::w) (l::d)) ≤ (if a<b then 1 else 0)+rises b w + _
          change asc (decorated (b::w) (l::d)) ≤ rises b w + (l::d).sum at rec
          simp only [List.sum_cons]
          simp only [List.sum_cons] at rec
          unfold gapMark; split <;> split <;> omega

theorem atom_asc_le {j p z : ℕ} {w : List ℕ} (h : w∈atoms j p z) : asc w≤j+z := by
  obtain ⟨⟨u,d⟩,hu,rfl⟩ := mem_image.mp h
  obtain ⟨hu,hd⟩ := mem_product.mp hu
  have h' := List.mem_toFinset.mp hu
  obtain ⟨hl,hs⟩ := (mem_vectors ..).mp (List.mem_toFinset.mp hd)
  have hd' := decoration_rise u d (((blockWords_spec ..).mp h').1.trans hl.symm)
  exact hd'.trans (Nat.add_le_add (bare_asc_le h') hs.le)

end
end AscentAvoidance.Records
