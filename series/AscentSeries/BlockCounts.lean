import AscentSeries.Blocks
import AscentSeries.GrowthWords
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Derivative

namespace AscentAvoidance.Blocks
open Growth FirstRank Finset
open scoped Polynomial
noncomputable section

def blockWords : ℕ → ℕ → List (List ℕ)
  | 0, L => if L=0 then [] else [List.replicate L 0]
  | j+1, L => (List.range L).flatMap (fun m => (blockWords j m).flatMap (fun w =>
      (List.range m).map (fun i => insertRun w (i+1) (L-m))))

theorem bare_zero (w : List ℕ) :
    Bare 0 w ↔ 0<w.length ∧ w=List.replicate w.length 0 := by
  constructor
  · rintro ⟨hd,hb,_,_⟩
    constructor
    · cases w <;> simp_all
    · apply List.eq_replicate_iff.mpr
      exact ⟨rfl,fun a ha => Nat.le_zero.mp (hb a ha)⟩
  · rintro ⟨hl,he⟩
    generalize hL : w.length = L at *
    subst w
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    refine ⟨by simp [List.replicate_succ],?_,?_,?_⟩
    · intro a ha; simp [List.eq_of_mem_replicate ha]
    · intro a ha; simp [Nat.le_zero.mp ha,List.replicate_succ]
    · rintro ⟨a,b,hab,hs⟩
      have ha := List.eq_of_mem_replicate (hs.subset (by simp : a∈[a,b,a]))
      have hb := List.eq_of_mem_replicate (hs.subset (by simp : b∈[a,b,a]))
      omega

theorem blockWords_spec (j L : ℕ) (w : List ℕ) :
    w ∈ blockWords j L ↔ w.length=L ∧ Bare j w := by
  induction j generalizing L w with
  | zero =>
    rw [bare_zero]
    by_cases h : L=0
    · subst L
      change w ∈ ([] : List (List ℕ)) ↔ _
      constructor
      · simp
      · rintro ⟨hlen,hpos,_⟩; omega
    · simp only [blockWords,if_neg h,List.mem_singleton]
      constructor
      · rintro rfl; simp [Nat.pos_of_ne_zero h]
      · rintro ⟨rfl,_,he⟩; exact he
  | succ j ih =>
    simp only [blockWords,List.mem_flatMap,List.mem_map,List.mem_range,ih]
    constructor
    · rintro ⟨m,hm,u,⟨hlen,hu⟩,i,hi,rfl⟩
      refine ⟨by rw [insert_length,hlen]; omega,?_⟩
      exact bare_insert hu _ _ (by omega) (by omega) (by omega)
    · rintro ⟨hlen,hw⟩
      obtain ⟨s,k,hs,hs',hk,he⟩ := bare_factor hw
      have heL := congrArg List.length he
      rw [insert_length] at heL
      refine ⟨(strip w).length,by omega,strip w,⟨rfl,bare_strip hw⟩,s-1,by omega,?_⟩
      rw [show s-1+1=s by omega,show L-(strip w).length=k by omega,← he]

theorem blockWords_nodup (j L : ℕ) : (blockWords j L).Nodup := by
  induction j generalizing L with
  | zero => by_cases h : L=0 <;> simp [blockWords,h]
  | succ j ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro m hm
      have hm' := List.mem_range.mp hm
      apply List.pairwise_flatMap.mpr
      constructor
      · intro w hw
        have hlen := ((blockWords_spec _ _ _).mp hw).1
        apply List.pairwise_map.mpr
        apply (List.nodup_range (n := m)).imp_of_mem
        intro a b ha hb hne he
        have ha' := List.mem_range.mp ha
        have hb' := List.mem_range.mp hb
        have hfirst := congrArg firstZero he
        rw [firstZero_insert _ _ _ (by omega) (by omega),
          firstZero_insert _ _ _ (by omega) (by omega)] at hfirst
        omega
      · apply (ih m).imp
        rintro a b hab x hx y hy he
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        exact hab (by simpa using congrArg strip he)
    · apply List.nodup_range.imp_of_mem
      intro m n hm hn hmn x hx y hy he
      obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      have hab : a=b := by simpa using congrArg strip he
      exact hmn (((blockWords_spec _ _ _).mp ha).1.symm.trans
        ((congrArg List.length hab).trans ((blockWords_spec _ _ _).mp hb).1))

def asc : List ℕ → ℕ
  | [] => 0
  | a::xs => rises a xs

def gap (a : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b::_, 0 => cost a b
  | b::xs, i+1 => gap b xs i

private theorem rises_zeros (a n : ℕ) : rises a (List.replicate n 0) = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,rises,ih]

private theorem rises_raise (a : ℕ) (xs : List ℕ) : rises (a+1) (raiseWord xs) = rises a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    change (if a+1 < b+1 then 1 else 0) + rises (b+1) (raiseWord xs) = _
    simp [rises,ih b]

private theorem initial_zeros (k b : ℕ) (xs : List ℕ) :
    rises 0 (List.replicate k 0 ++ (b+1)::raiseWord xs) = 1+rises b xs := by
  induction k with
  | zero => simp [rises,rises_raise]
  | succ k ih => simpa [List.replicate_succ,rises] using ih

theorem rises_insert (a : ℕ) (xs : List ℕ) (slot k : ℕ) (hs : slot ≤ xs.length) (hk : 0<k) :
    rises (a+1) (insertRun xs slot k) = rises a xs + gap a xs slot := by
  induction xs generalizing a slot with
  | nil =>
    have he : slot=0 := by simpa using hs
    simp [insertRun,he,raiseWord,rises_zeros,rises,gap]
  | cons b xs ih =>
    cases slot with
    | zero =>
      obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hr := initial_zeros k' b xs
      change (if a+1 < 0 then 1 else 0) +
        rises 0 (List.replicate k' 0 ++ (b+1)::raiseWord xs) = _
      rw [hr]
      simp only [Nat.not_lt_zero,if_false,Nat.zero_add,rises,gap,cost]; split <;> omega
    | succ i =>
      change (if a+1 < b+1 then 1 else 0) + rises (b+1) (insertRun xs i k) = _
      have hi : i ≤ xs.length := by simpa using hs
      simp [ih b i hi,rises,gap,Nat.add_assoc]

theorem insert_asc (a : ℕ) (xs : List ℕ) (slot k : ℕ) (hs : slot ≤ xs.length) (hk : 0<k) :
    asc (insertRun (a::xs) (slot+1) k) = asc (a::xs) + gap a xs slot :=
  rises_insert a xs slot k hs hk

def gapCosts (a : ℕ) : List ℕ → List ℕ
  | [] => [0]
  | b::xs => cost a b :: gapCosts b xs

theorem gap_profile (a : ℕ) (xs : List ℕ) :
    (List.range (xs.length+1)).map (gap a xs) = gapCosts a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    simpa [gap,gapCosts,List.map_map,Function.comp_def] using
      congrArg (cost a b :: ·) (ih b)

def mass (v : List ℕ) : ℤ[X] := Polynomial.X ^ asc v
def rowPoly (j L : ℕ) : ℤ[X] := ((blockWords j L).map mass).sum
def slotWeight (v : List ℕ) : ℤ[X] := match v with
  | [] => 0
  | a::xs => let u : ℤ[X] := Polynomial.X
             let q := rises a xs
             ((q+1 : ℕ) : ℤ[X])*u^q + (nonrises a xs : ℤ[X])*u^(q+1)

private theorem sum_gap_weights (a : ℕ) (xs : List ℕ) (q : ℕ) :
    ((gapCosts a xs).map (fun c => (Polynomial.X : ℤ[X])^(q+c))).sum =
      ((rises a xs + 1 : ℕ) : ℤ[X])*Polynomial.X^q +
        (nonrises a xs : ℤ[X])*Polynomial.X^(q+1) := by
  induction xs generalizing a with
  | nil => simp [gapCosts,rises,nonrises]
  | cons b xs ih =>
    by_cases h : a<b <;> simp [gapCosts,cost,rises,nonrises,h,ih] <;> ring

theorem insertion_mass (v : List ℕ) (k : ℕ) (hk : 0<k) :
    ((List.range v.length).map (fun i => mass (insertRun v (i+1) k))).sum = slotWeight v := by
  cases v with
  | nil => simp [slotWeight]
  | cons a xs =>
    have he : (List.range (xs.length+1)).map (fun i => mass (insertRun (a::xs) (i+1) k)) =
        ((List.range (xs.length+1)).map (gap a xs)).map
          (fun c => (Polynomial.X : ℤ[X])^(rises a xs+c)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      change Polynomial.X ^ asc (insertRun (a::xs) (i+1) k) =
        (Polynomial.X : ℤ[X])^(rises a xs+gap a xs i)
      rw [insert_asc a xs i k (by have := List.mem_range.mp hi; omega) hk]; rfl
    rw [List.length_cons,he,gap_profile]
    exact sum_gap_weights a xs _

theorem rowPoly_sum (j L : ℕ) :
    rowPoly (j+1) L = ((List.range L).map (fun m =>
       ((blockWords j m).map slotWeight).sum)).sum := by
  have flat {α β : Type} (L : List α) (g : α → List β) (f : β → ℤ[X]) :
      ((L.flatMap g).map f).sum = (L.map (fun a => ((g a).map f).sum)).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => simp [ih]
  simp only [rowPoly,blockWords,flat,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  have hl := ((blockWords_spec _ _ _).mp hv).1
  simpa only [Function.comp_def,hl] using insertion_mass v (L-m) (by have := List.mem_range.mp hm; omega)

theorem rowPoly_succ (j L : ℕ) :
    rowPoly (j+1) (L+1) = rowPoly (j+1) L + ((blockWords j L).map slotWeight).sum := by
  simp only [rowPoly_sum,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
    List.sum_singleton]

end
end AscentAvoidance.Blocks
