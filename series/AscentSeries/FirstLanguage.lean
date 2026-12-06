import AscentSeries.FirstRank
import Mathlib.Data.List.Perm.Basic

namespace AscentAvoidance.FirstRank
open Finset
noncomputable section

def stateSet (K : ℕ) : Finset State :=
  let r := range K
  ((((range (K+1)) ×ˢ r) ×ˢ (r.powerset ×ˢ (r ×ˢ (range (K+1))).powerset))).image
    (fun p => ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩)

theorem mem_stateSet (K : ℕ) (s : State) :
    s ∈ stateSet K ↔ s.width ≤ K ∧ s.last < K ∧ s.used ⊆ range K ∧
      s.pairs ⊆ (range K) ×ˢ (range (K+1)) := by
  simp only [stateSet, mem_image, mem_product,mem_range,mem_powerset]
  constructor
  · rintro ⟨⟨⟨m,l⟩,u,p⟩,⟨⟨hm,hl⟩,hu,hp⟩,rfl⟩
    exact ⟨by dsimp at *; omega,hl,hu,hp⟩
  · rintro ⟨hm,hl,hu,hp⟩
    exact ⟨((_,_),(_,_)),⟨⟨by exact Nat.lt_succ_iff.mpr hm,hl⟩,hu,hp⟩,rfl⟩

theorem step_mem {s : State} {c K : ℕ} (hm : (step s c).width ≤ K)
    (hl : (step s c).last < (step s c).width) : step s c ∈ stateSet K := by
  apply (mem_stateSet K _).mpr
  refine ⟨hm,by omega,?_,?_⟩
  · intro i hi
    have h := mem_range.mp (filter_subset _ _ hi)
    change newWidth s c ≤ K at hm
    change i < newWidth s c at h
    exact mem_range.mpr (by omega)
  · intro p hp
    obtain ⟨hi,hj⟩ := mem_product.mp (filter_subset _ _ hp)
    change newWidth s c ≤ K at hm
    exact mem_product.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hm),
      mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) (Nat.add_le_add_right hm 1))⟩

def cutoff (d : ℕ) := 3*(d+1)

theorem initial_mem (d : ℕ) : initial ∈ stateSet (cutoff d) := by
  apply (mem_stateSet _ _).mpr
  simp [initial,cutoff,Finset.singleton_subset_iff]; omega

def ranks (K j : ℕ) (s : State) : List ℕ :=
  (List.range s.width).filter (fun c =>
    decide (cost s.last c ≤ j ∧ step s c ∈ stateSet K))

@[simp] theorem mem_ranks (K j : ℕ) (s : State) (c : ℕ) :
    c ∈ ranks K j s ↔ c < s.width ∧ cost s.last c ≤ j ∧ step s c ∈ stateSet K := by
  simp [ranks,List.mem_range]

def words (K : ℕ) : ℕ → ℕ → State → (ℕ → ℕ) → List (List ℕ)
  | 0, j, _, _ => if j=0 then [[]] else []
  | k+1, j, s, f => (ranks K j s).flatMap fun c =>
    (words K k (j-cost s.last c) (step s c) (nextBook s c f)).map (f c :: ·)

theorem words_spec (D k : ℕ) {p v : List ℕ} {l B e j s f}
    (hist : History p l B e) (hs : Realizes p l B s f) (good : ¬ Forbidden .first p)
    (budget : e+j ≤ D) :
    v ∈ words (cutoff D) k j s f ↔ v.length = k ∧ nonrises l v = j ∧
       LegalFrom l B v ∧ ¬ Forbidden .first (p++v) := by
  induction k generalizing p v l B e j s f with
  | zero =>
    cases v <;> by_cases hj : j=0 <;> simp [words,hj,LegalFrom,nonrises,good,eq_comm]
  | succ k ih =>
    cases v with
    | nil => simp [words]
    | cons z v =>
      simp only [words,List.mem_flatMap,List.mem_map,List.cons.injEq,mem_ranks]
      constructor
      · rintro ⟨c,⟨hc,hcost,_⟩,v',ht,rfl,rfl⟩
        have hb := (hs.atMost c).mpr hc
        have hn := hs.image (f c) |>.mp ⟨c,rfl⟩
        have hg : ¬ Forbidden .first (p++[f c]) := fun h => (forbidden_snoc.mp h).elim good hn
        have hlt : l < f c ↔ s.last < c := hs.prev ▸ hs.inc.lt_iff_lt
        have hco : cost l (f c) = cost s.last c := by simp [cost,hlt]
        obtain ⟨hlen,he,hleg,hav⟩ := (ih (hist.snoc _ hb) (advance hs c hc) hg (by omega)).mp ht
        exact ⟨by simp [hlen],by change cost l (f c) + _ = j; omega,
          ⟨hb,hleg⟩,by simpa using hav⟩
      · rintro ⟨hlen,he,⟨hb,hleg⟩,hav⟩
        have hg : ¬ Forbidden .first (p++[z]) :=
          fun h => hav (by simpa using forbidden_append h v)
        have hn : ¬ Pending .first p z := fun h => hg (forbidden_snoc.mpr (.inr h))
        obtain ⟨c,rfl⟩ := (hs.image _).mpr hn
        have hc := (hs.atMost c).mp hb
        have hlt : l < f c ↔ s.last < c := hs.prev ▸ hs.inc.lt_iff_lt
        have hco : cost l (f c) = cost s.last c := by simp [cost,hlt]
        change cost l (f c) + nonrises (f c) v = j at he
        have hist' := hist.snoc _ hb
        have hs' := advance hs c hc
        have hw := hs'.width_eq
        have hx := available_budget hist' hg
        have hm := step_mem (K := cutoff D) (s := s) (c := c)
          (by unfold cutoff; omega) hs'.last_lt
        refine ⟨c,⟨hc,by omega,hm⟩,v,(ih hist' hs' hg (by omega)).mpr
          ⟨by simpa using hlen,by omega,hleg,by simpa using hav⟩,rfl,rfl⟩

theorem words_nodup (K k j : ℕ) (s : State) {f : ℕ → ℕ} (hf : StrictMono f) :
    (words K k j s f).Nodup := by
  induction k generalizing j s f with
  | zero => by_cases he : j=0 <;> simp [words,he]
  | succ k ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      exact (ih _ _ (hf.comp (embed_inc (filter_subset _ _)))).map
        (fun _ _ he => (List.cons.inj he).2)
    · have hd : (ranks K j s).Nodup := List.nodup_range.filter _
      apply hd.imp
      intro a b hab x hx y hy he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact hab (hf.injective (List.cons.inj he).1)

def sliceCount (n d : ℕ) : ℕ := match n with
  | 0 => 0
  | k+1 => ((enumerate .first (k+1)).filter (fun w => statistic w == d)).length

theorem layer_count (k d : ℕ) :
    sliceCount (k+1) d = (words (cutoff d) k d initial id).length := by
  let src := (enumerate .first (k+1)).filter (fun w => statistic w == d)
  let dst := (words (cutoff d) k d initial id).map (0 :: ·)
  have hsrc : src.Nodup := (enumerate_nodup _ _).filter _
  have hdst : dst.Nodup := (words_nodup _ _ _ _ strictMono_id).map List.cons_injective
  have perm : src.Perm dst := by
    apply (List.perm_ext_iff_of_nodup hsrc hdst).mpr
    intro w
    cases w with
    | nil => simp [src,dst,enumerate]
    | cons a xs =>
      simp only [src,dst,List.mem_filter,beq_iff_eq,enumerate_spec,List.length_cons,
        Nat.succ.injEq,Ascent,statistic,List.mem_map,List.cons.injEq]
      constructor
      · rintro ⟨⟨hl,⟨rfl,hle⟩,hgood⟩,he⟩
        exact ⟨xs,(words_spec d k History.start initial_realizes (singleton_good .first)
          (by omega)).mpr ⟨hl,he,hle,hgood⟩,rfl,rfl⟩
      · rintro ⟨v,hv,rfl,rfl⟩
        obtain ⟨hl,he,hle,hgood⟩ := (words_spec d k History.start initial_realizes
          (singleton_good .first) (by omega)).mp hv
        exact ⟨⟨hl,⟨rfl,hle⟩,hgood⟩,he⟩
  simpa [sliceCount,src,dst] using perm.length_eq

end
end AscentAvoidance.FirstRank
