import AscentSeries.FirstRank
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-! A common lower bound for all three classes. Each rectangular block uses
one permutation in each column; reading across a row is always an ascent. -/
namespace AscentAvoidance.Growth
open FirstRank Finset
noncomputable section

def rises (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::xs => (if a < b then 1 else 0) + rises b xs

theorem rises_nonrises (a : ℕ) (xs : List ℕ) : rises a xs + nonrises a xs = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    have := ih b
    simp only [rises,nonrises,List.length_cons]; split <;> omega

theorem legal_append (l B : ℕ) (u v : List ℕ) :
    LegalFrom l B (u++v) ↔ LegalFrom l B u ∧
      LegalFrom (finalLetter l u) (B+rises l u) v := by
  induction u generalizing l B with
  | nil => simp [rises,finalLetter,LegalFrom]
  | cons a u ih => simp [LegalFrom,ih,rises,nextBound,finalLetter,and_assoc,Nat.add_assoc]

theorem legal_of_bounded (l B : ℕ) (v : List ℕ) (hb : ∀ z ∈ v, z ≤ B) : LegalFrom l B v := by
  induction v generalizing l B with
  | nil => trivial
  | cons z v ih =>
    refine ⟨hb _ (by simp),ih _ _ ?_⟩
    intro a ha
    have := hb a (by simp [ha])
    unfold nextBound; omega

theorem inc_nonrises (r : List ℕ) (hr : IncRun r) (last : ℕ) : nonrises last r ≤ 1 := by
  have go (a : ℕ) (xs : List ℕ) (h : IncRun (a::xs)) : nonrises a xs = 0 := by
    induction xs generalizing a with
    | nil => rfl
    | cons b xs ih =>
      obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
      simp [nonrises,h₁ b (by simp),ih b h₂]
  cases r with
  | nil => simp [nonrises]
  | cons a r =>
    simp only [nonrises,go a r hr]
    split <;> omega

def digits (r : ℕ) : List ℕ := (List.replicate r [0,1]).flatten

theorem digits_facts (r : ℕ) :
    (digits r).length = 2*r ∧ (∀ z ∈ digits r, z ≤ 1) ∧ LegalFrom 0 1 (digits r) ∧
    rises 0 (digits r) = r := by
  have aux (r : ℕ) (l B : ℕ) (hB : 1 ≤ B) :
      LegalFrom l B (digits r) ∧ rises l (digits r) = r := by
    induction r generalizing l B with
    | zero => simp [digits,rises,LegalFrom]
    | succ r ih =>
      have hd : digits (r+1) = 0::1::digits r := by simp [digits,List.replicate_succ]
      rw [hd]
      have ht := ih 1 (B+1) (by omega)
      simp [LegalFrom,nextBound,rises,hB,ht.1,ht.2,Nat.add_comm]
  have pairs : (digits r).length = 2*r ∧ ∀ z ∈ digits r, z ≤ 1 := by
    induction r with
    | zero => simp [digits]
    | succ r ih =>
      have hd : digits (r+1) = 0::1::digits r := by simp [digits,List.replicate_succ]
      rw [hd]
      obtain ⟨hlen,hb⟩ := ih
      refine ⟨by simp [hlen]; omega,?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | h
      · decide
      · decide
      · exact hb z h
  exact ⟨pairs.1,pairs.2,aux r 0 1 (by decide)⟩

abbrev Code (g h m : ℕ) := Fin g → Fin h → Equiv.Perm (Fin m)

private def column {g h m : ℕ} (p : Code g h m) (b : ℕ) (j : Fin h) : Equiv.Perm (Fin m) :=
  if hb : b < g then p ⟨b,hb⟩ j else Equiv.refl _

def value {g h m : ℕ} (p : Code g h m) (i : ℕ × Fin m × Fin h) : ℕ :=
  2+(i.1*h+i.2.2.val)*m+(column p i.1 i.2.2 i.2.1).val

def row {g h m : ℕ} (p : Code g h m) (b : ℕ) (i : Fin m) : List ℕ :=
  (List.finRange h).map (fun j => value p (b,i,j))

def block {g h m : ℕ} (p : Code g h m) (b : ℕ) : List ℕ :=
  (List.finRange m).flatMap (row p b)

def high {g h m : ℕ} (p : Code g h m) (k : ℕ) : List ℕ := (List.range k).flatMap (block p)

private theorem disjoint_digits {a b i j m : ℕ} (hi : i < m) (hj : j < m)
    (he : a*m+i=b*m+j) : a=b ∧ i=j := by
  have lt_block {a b i : ℕ} (h : a < b) (hi : i < m) : a*m+i < b*m := by
    have h' := Nat.mul_le_mul_right m (show a+1 ≤ b by omega)
    rw [Nat.add_mul,one_mul] at h'; omega
  have hab : a=b := by
    rcases lt_trichotomy a b with h | h | h
    · have := lt_block h hi; omega
    · exact h
    · have := lt_block h hj; omega
  exact ⟨hab,by subst b; omega⟩

theorem value_injective {g h m : ℕ} (p : Code g h m) : Function.Injective (value p) := by
  rintro ⟨b,i,j⟩ ⟨c,i',j'⟩ he
  change 2+(b*h+j.val)*m+(column p b j i).val =
    2+(c*h+j'.val)*m+(column p c j' i').val at he
  obtain ⟨hk,hv⟩ := disjoint_digits (column p b j i).isLt (column p c j' i').isLt
    (show (b*h+j.val)*m+(column p b j i).val =
      (c*h+j'.val)*m+(column p c j' i').val by omega)
  obtain ⟨rfl,hj⟩ := disjoint_digits j.isLt j'.isLt hk
  have heq : j=j' := Fin.ext hj
  subst j'
  have : i=i' := (column p b j).injective (Fin.ext hv)
  subst i'; rfl

theorem row_inc {g h m} (p : Code g h m) (b : ℕ) (i : Fin m) : IncRun (row p b i) := by
  apply (List.pairwise_lt_finRange h).map
  intro j k hjk
  have hab : b*h+j.val+1 ≤ b*h+k.val := by change j.val < k.val at hjk; omega
  have hs := Nat.mul_le_mul_right m hab
  rw [Nat.add_mul,one_mul] at hs
  have := (column p b j i).isLt
  change 2+(b*h+j.val)*m+_ < 2+(b*h+k.val)*m+_
  omega

theorem block_length {g h m} (p : Code g h m) (b : ℕ) : (block p b).length = m*h := by
  simp [block,row,List.length_flatMap,Function.comp_def]

theorem block_nonrises {g h m} (p : Code g h m) (b last : ℕ) :
    nonrises last (block p b) ≤ m := by
  have go (is : List (Fin m)) (l : ℕ) :
      nonrises l (is.flatMap (row p b)) ≤ is.length := by
    induction is generalizing l with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,nonrises_append]
      have := inc_nonrises (row p b i) (row_inc p b i) l
      have := ih (finalLetter l (row p b i))
      simp only [List.length_cons]; omega
  simpa [block] using go (List.finRange m) last

theorem block_bounds {g h m} (p : Code g h m) (b z : ℕ) (hz : z ∈ block p b) :
    2 ≤ z ∧ z ≤ 1+(b+1)*(m*h) := by
  obtain ⟨i,_,hrow⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hrow
  have hj := j.isLt
  have hc := (column p b j i).isLt
  have hl : b*h+j.val+1 ≤ (b+1)*h := by rw [Nat.add_mul,one_mul]; omega
  have ht := Nat.mul_le_mul_right m hl
  rw [Nat.add_mul,one_mul] at ht
  have eq : (b+1)*h*m = (b+1)*(m*h) := by ring
  dsimp [value]; omega

theorem high_succ {g h m} (p : Code g h m) (k : ℕ) :
    high p (k+1) = high p k ++ block p k := by simp [high,List.range_succ]

theorem high_legal {g h m} (p : Code g h m) (r last k : ℕ) (hr : m*h+k*m ≤ r) :
    LegalFrom last (1+r) (high p k) ∧ nonrises last (high p k) ≤ k*m ∧
      (high p k).length = k*(m*h) := by
  induction k with
  | zero => simp [high,LegalFrom,nonrises]
  | succ k ih =>
    rw [Nat.add_mul,one_mul] at hr
    obtain ⟨hl,hcost,hlen⟩ := ih (by omega)
    rw [high_succ,legal_append,nonrises_append,List.length_append,block_length,
      Nat.add_mul,one_mul,Nat.add_mul,one_mul]
    have hsteps := rises_nonrises last (high p k)
    have hblock := block_nonrises p k (finalLetter last (high p k))
    refine ⟨⟨hl,legal_of_bounded _ _ _ ?_⟩,by omega,by omega⟩
    intro z hz
    have hb := (block_bounds p k z hz).2
    rw [Nat.add_mul,one_mul] at hb; omega

def triples (k m h : ℕ) : List (ℕ × Fin m × Fin h) :=
  (List.range k).flatMap fun b =>
    (List.finRange m).flatMap fun i => (List.finRange h).map fun j => (b,i,j)

theorem high_map {g h m} (p : Code g h m) (k : ℕ) :
    high p k = (triples k m h).map (value p) := by
  simp [high,triples,block,row,List.map_flatMap,List.map_map,Function.comp_def]
  rfl

theorem triples_nodup (k m h : ℕ) : (triples k m h).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro b _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      exact (List.nodup_finRange h).map (fun {_ _} he => (congrArg (fun t : ℕ × Fin m × Fin h => t.2.2) he))
    · apply (List.nodup_finRange m).imp
      rintro i j hne x hx y hy he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact hne (congrArg (fun t : ℕ × Fin m × Fin h => t.2.1) he)
  · apply List.nodup_range.imp
    rintro b c hne x hx y hy he
    obtain ⟨_,_,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_,_,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact hne (congrArg Prod.fst he)

theorem high_injective (g h m : ℕ) : Function.Injective (fun p : Code g h m => high p g) := by
  intro p q he
  change high p g = high q g at he
  rw [high_map p,high_map q] at he
  funext b j
  apply Equiv.ext
  intro i
  have hm : (b.val,i,j) ∈ triples g m h := by simp [triples]
  have hv := (List.map_inj_left.mp he) _ hm
  apply Fin.ext
  simpa [value,column,b.isLt] using hv

theorem high_values {g h m} (p : Code g h m) (k z : ℕ) (h : z ∈ high p k) : 2 ≤ z := by
  obtain ⟨b,_,hz⟩ := List.mem_flatMap.mp h
  exact (block_bounds p b z hz).1

private theorem pad_info (pad : ℕ) :
    finalLetter 0 (List.replicate pad 0) = 0 ∧ rises 0 (List.replicate pad 0) = 0 := by
  induction pad with
  | zero => simp [finalLetter,rises]
  | succ n ih => simpa [List.replicate_succ,finalLetter,rises] using ih

private theorem rises_append (l : ℕ) (u v : List ℕ) :
    rises l (u++v) = rises l u + rises (finalLetter l u) v := by
  induction u generalizing l with
  | nil => simp [rises,finalLetter]
  | cons a u ih => simp [rises,finalLetter,ih,Nat.add_assoc]

theorem block_lower (g h m pad r : ℕ) (hr : m*h+g*m ≤ r) :
    (m.factorial)^(h*g) ≤ count .both (1+pad+2*r+g*(m*h)) := by
  classical
  let n := 1+pad+2*r+g*(m*h)
  let tail := List.replicate pad 0 ++ digits r
  let encode (p : Code g h m) := (0::tail) ++ high p g
  obtain ⟨hlen,hlow,hbin,hasc⟩ := digits_facts r
  have hpad : LegalFrom 0 1 (List.replicate pad 0) := legal_of_bounded _ _ _ (by simp)
  have hinfo := pad_info pad
  have htail : LegalFrom 0 1 tail := (legal_append _ _ _ _).mpr ⟨hpad,by simpa [hinfo.1,hinfo.2] using hbin⟩
  have hrise : rises 0 tail = r := by
    simp [tail,rises_append,hinfo.1,hinfo.2,hasc]
  have valid (p : Code g h m) : encode p ∈ enumerate .both n := by
    rw [enumerate_spec]
    obtain ⟨hleg,_,hsize⟩ := high_legal p r (finalLetter 0 tail) g hr
    refine ⟨by simp [encode,n,tail,hlen,hsize]; omega,⟨rfl,?_⟩,?_⟩
    · apply (legal_append 0 1 tail _).mpr
      exact ⟨htail,by simpa [hrise] using hleg⟩
    · have binary : ∀ z ∈ tail, z ≤ 1 := by
        intro z hz
        rcases List.mem_append.mp hz with hp | hd
        · have := List.eq_of_mem_replicate hp; omega
        · exact hlow _ hd
      intro bad
      obtain ⟨a,b,_,hs⟩ := (binary_cut tail (high p g) binary (high_values p g)).mp bad
      have nd : (high p g).Nodup := by
        rw [high_map]; exact (triples_nodup ..).map (value_injective p)
      have bogus := nd.sublist hs
      simp at bogus
  let target := (enumerate .both n).toFinset
  let enc (p : Code g h m) : ↥target := ⟨encode p,List.mem_toFinset.mpr (valid p)⟩
  have inj : Function.Injective enc := by
    intro p q hp
    apply high_injective g h m
    have eq := congrArg Subtype.val hp
    simpa [enc,encode] using eq
  have bound := Fintype.card_le_of_injective enc inj
  have he : Fintype.card ↥target = count .both n :=
    (Fintype.card_coe target).trans (List.toFinset_card_of_nodup (enumerate_nodup .both _))
  rw [he] at bound
  simpa [Code,Fintype.card_pi_const,Fintype.card_perm,← pow_mul] using bound

end
end AscentAvoidance.Growth
