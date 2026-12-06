import AscentSeries.HeadWeights
namespace AscentAvoidance.Records
open Finset Blocks Growth FirstRank
noncomputable section

def delta (a b : ℕ) : ℚ := if a=b then 1 else 0

/-- Number of normalized suffixes with p positive letters and z zero letters. -/
def number (s b p z : ℕ) : ℚ :=
  ∑ w∈recordWords true s b (p+z), delta (w.count 0) z

theorem number_no_positive {s b} (hb : b<s) (z : ℕ) : number s b 0 z=0 := by
  apply sum_eq_zero
  intro w hw
  obtain ⟨hl,v,rfl,_⟩ := (mem_record hb w).mp hw
  have hv := List.count_le_length (l := v) (a := 0)
  have ne : (((b+1)::v).count 0)≠z := by simp [List.count_cons] at hl ⊢; omega
  exact if_neg ne

def continuation (s b j q p z : ℕ) : ℚ :=
  ∑ c∈Ico (b-j) (s-j+q), number (s-j+q) c p z

theorem offsets {s b h} (hb : b<s) (hh : h∈heads true b h.length) (p z : ℕ) :
    (∑ R∈Icc (b+2) (s+1+asc h), number ((lowerSet h R).card+(s+2+asc h-R))
        (lowerSet h R).card p z) =
      continuation s b (small b h).card (asc h) p z := by
  obtain ⟨sub,hs⟩ := support_head hh
  let j := (small b h).card
  have jb : j≤b := (card_le_card sub).trans_eq (by simp [Nat.card_Icc])
  have root : b+1∉small b h := not_mem_erase _ _
  have card : (positives h).card=j+1 := by rw [hs,card_insert_of_not_mem root]
  have mx := ((mem_heads ..).mp hh).1.2
  have sz {R : ℕ} (hR : R∈Icc (b+2) (s+1+asc h)) : (lowerSet h R).card=R-2-j := by
    rw [lower_size mx (mem_Icc.mp hR).1,card]; omega
  apply sum_bij (fun R _ => R-2-j)
  · intro R hr; obtain ⟨a,c⟩ := mem_Icc.mp hr; apply mem_Ico.mpr; dsimp only [j] at *; omega
  · intro R hr R' hr' he
    obtain ⟨_,_⟩ := mem_Icc.mp hr; obtain ⟨_,_⟩ := mem_Icc.mp hr'; omega
  · intro c hc
    obtain ⟨lo,hi⟩ := mem_Ico.mp hc
    refine ⟨c+j+2,mem_Icc.mpr ⟨?_,?_⟩,by omega⟩ <;> dsimp only [j] at * <;> omega
  · intro R hr
    obtain ⟨lo,hi⟩ := mem_Icc.mp hr
    rw [sz hr]
    change number _ _ _ _ = number (s-j+asc h) _ _ _
    congr 1; omega

theorem tail_number {s b p z h} (hb : b<s) (hh : h∈prefixes true b (p+z)) :
    ∑ t∈tails true s b (p+z) h, delta ((h++t).count 0) z =
    if (strip h).length≤p ∧ h.count 0≤z then
      (if h.length=p+z then 1 else 0) +
      continuation s b (small b h).card (asc h) (p-(strip h).length) (z-h.count 0)
    else 0 := by
  obtain ⟨hl,mx,hd,ha,hg⟩ := mem_prefixes.mp hh
  have hhead : h∈heads true b h.length := (mem_heads ..).mpr ⟨⟨rfl,mx⟩,hd,ha,hg⟩
  have len := strip_length h
  by_cases fits : (strip h).length≤p ∧ h.count 0≤z
  · rw [if_pos fits,tail_sum (fun t => delta ((h++t).count 0) z) true hh]
    by_cases he : h.length=p+z
    · have hp : (strip h).length=p := by omega
      have hz : h.count 0=z := by omega
      rw [if_pos he,if_pos he,hp,hz,Nat.sub_self,Nat.sub_self]
      have no : continuation s b (small b h).card (asc h) 0 0=0 := by
        apply sum_eq_zero
        intro c hc
        exact number_no_positive (mem_Ico.mp hc).2 0
      simp [no,delta,hz]
    · rw [if_neg he,if_neg he,zero_add,← offsets hb hhead]
      apply sum_congr rfl
      intro R hr
      let low := lowerSet h R
      have inc : StrictMono (positiveBook low R) := positiveBook_inc (by have := (mem_Icc.mp hr).1; omega)
        (fun a hm => mem_Ico.mp (mem_sdiff.mp hm).1)
      have e : p+z-h.length=(p-(strip h).length)+(z-h.count 0) := by omega
      simp only [number,← e]
      apply sum_congr rfl
      intro v _
      rw [List.count_append,count_zero_map inc rfl]
      simp only [delta,show h.count 0+v.count 0=z ↔ v.count 0=z-h.count 0 by omega]
  · rw [if_neg fits]
    apply sum_eq_zero
    intro t ht
    have eq : h.length+t.length=p+z := by
      rcases (tail_spec true hl mx).mp ht with ⟨eq,rfl⟩ | ⟨eq,_⟩
      · simpa using eq
      · exact eq
    have htlen := List.count_le_length (l := t) (a := 0)
    simp only [List.count_append,delta]
    rw [if_neg (by omega)]

theorem partition_heads {D : Type*} [AddCommMonoid D] (F : List ℕ → D) (b p z : ℕ) :
    ∑ h∈prefixes true b (p+z), (if (strip h).length≤p ∧ h.count 0≤z then F h else 0) =
      ∑ a∈range (p+1), ∑ e∈range (z+1), ∑ h∈headSpace b a e,F h := by
  classical
  let bounds := range (p+1) ×ˢ range (z+1)
  let fam := fun ae : ℕ×ℕ => headSpace b ae.1 ae.2
  have info {ae : ℕ×ℕ} {h : List ℕ} (hh : h∈fam ae) :
      (strip h).length=ae.1 ∧ h.count 0=ae.2 := by
    obtain ⟨hh,hz⟩ := mem_filter.mp hh
    have hl := ((mem_heads ..).mp hh).1.1
    have he := strip_length h
    exact ⟨by omega,hz⟩
  have hd : bounds.toSet.PairwiseDisjoint fam := by
    intro i _ j _ hne
    exact disjoint_left.mpr (fun w hi hj => hne (Prod.ext ((info hi).1.symm.trans (info hj).1)
      ((info hi).2.symm.trans (info hj).2)))
  rw [← sum_filter]
  have eq : ((prefixes true b (p+z)).filter (fun h => (strip h).length≤p ∧ h.count 0≤z)) =
      bounds.biUnion fam := by
    ext h
    simp only [mem_filter,mem_prefixes,mem_biUnion]
    constructor
    · rintro ⟨⟨hn,mx,hd,ha,hg⟩,hp,hz⟩
      refine ⟨((strip h).length,h.count 0),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
        mem_filter.mpr ⟨(mem_heads ..).mpr ⟨⟨(strip_length h).symm,mx⟩,hd,ha,hg⟩,rfl⟩⟩
    · rintro ⟨⟨a,e⟩,mem,hw⟩
      obtain ⟨aa,ee⟩ := mem_product.mp mem
      have ia := mem_range.mp aa; have ie := mem_range.mp ee
      obtain ⟨ip,iz⟩ := info hw
      obtain ⟨hh,_⟩ := mem_filter.mp hw
      obtain ⟨⟨ll,mx⟩,hd,ha,hg⟩ := (mem_heads ..).mp hh
      simp only at ia ie ip iz ll
      exact ⟨⟨by omega,mx,hd,ha,hg⟩,by omega,by omega⟩
  rw [eq,sum_biUnion hd]
  exact sum_product _ _ _

/-- Coefficient form of the untruncated record equation. Every transition
chooses a fixed smaller alphabet, a decorated block, and the next record. -/
theorem number_rec {s b : ℕ} (hb : b<s) (p z : ℕ) :
    number s b p z =
    ∑ a∈range (p+1), ∑ e∈range (z+1), ∑ j∈range (b+1),
      b.choose j • ∑ v∈atoms j a e,
        ((if a=p ∧ e=z then 1 else 0) + continuation s b j (asc v) (p-a) (z-e)) := by
  rw [number,record_sum _ true hb]
  trans ∑ h∈prefixes true b (p+z), (if (strip h).length≤p ∧ h.count 0≤z then
      (if h.length=p+z then 1 else 0) +
      continuation s b (small b h).card (asc h) (p-(strip h).length) (z-h.count 0) else 0)
  · exact sum_congr rfl (fun _ hh => tail_number hb hh)
  rw [partition_heads]
  apply sum_congr rfl
  intro a hm
  apply sum_congr rfl
  intro e he
  rw [← head_sum (fun j q => (if a=p ∧ e=z then 1 else 0) +
    continuation s b j q (p-a) (z-e))]
  apply sum_congr rfl
  intro h hh
  obtain ⟨hd,hz⟩ := mem_filter.mp hh
  have hl := ((mem_heads ..).mp hd).1.1
  have len := strip_length h
  have hp : (strip h).length=a := by omega
  have aa := mem_range.mp hm; have ee := mem_range.mp he
  simp only [hp,hz,show h.length=p+z ↔ a=p ∧ e=z by omega]

end
end AscentAvoidance.Records
