import AscentSeries.BlockSeries
import Mathlib.Algebra.BigOperators.NatAntidiagonal
namespace AscentAvoidance.Blocks
open Growth
noncomputable section

def expand : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (a,k)::ps => (a+1) :: (List.replicate k 0 ++ expand ps)

def separate : List ℕ → ℕ × List (ℕ × ℕ)
  | [] => (0,[])
  | 0::w => let (k,ps) := separate w; (k+1,ps)
  | (a+1)::w => let (k,ps) := separate w; (0,(a,k)::ps)

theorem separate_zeros (n : ℕ) (w : List ℕ) :
    separate (List.replicate n 0 ++ w) = ((separate w).1+n,(separate w).2) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,separate,ih,Nat.add_assoc]

theorem separate_expand (ps : List (ℕ × ℕ)) : separate (expand ps) = (0,ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨a,k⟩; simp [expand,separate,separate_zeros,ih]

theorem expand_separate (w : List ℕ) :
    List.replicate (separate w).1 0 ++ expand (separate w).2 = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨k,ps,h⟩ : ∃ k ps, separate w = (k,ps) := ⟨_,_,rfl⟩
    rw [h] at ih
    cases a <;> simp [separate,h,expand,List.replicate_succ,ih]

theorem expand_inj : Function.Injective expand := by
  intro p q h
  simpa only [separate_expand,Prod.mk.injEq,true_and] using congrArg separate h

def vectors : ℕ → ℕ → List (List ℕ)
  | 0, z => if z=0 then [[]] else []
  | k+1, z => (List.range (z+1)).flatMap fun i => (vectors k (z-i)).map (i :: ·)

theorem mem_vectors (k z : ℕ) (l : List ℕ) : l∈vectors k z ↔ l.length=k ∧ l.sum=z := by
  induction k generalizing z l with
  | zero => cases l <;> by_cases hz : z=0 <;> simp [vectors,hz,eq_comm]
  | succ k ih =>
    cases l with
    | nil => simp [vectors]
    | cons a l =>
      simp only [vectors,List.mem_flatMap,List.mem_map,List.mem_range,List.cons.injEq,ih,List.length_cons,
        Nat.succ.injEq,List.sum_cons]
      constructor
      · rintro ⟨i,hi,_,⟨hl,hs⟩,rfl,rfl⟩
        exact ⟨hl,by omega⟩
      · rintro ⟨hl,hs⟩
        exact ⟨a,by omega,l,⟨hl,by omega⟩,rfl,rfl⟩

theorem vectors_nodup (k z : ℕ) : (vectors k z).Nodup := by
  induction k generalizing z with
  | zero => by_cases h : z=0 <;> simp [vectors,h]
  | succ k ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i hi; exact (ih (z-i)).map List.cons_injective
    · apply List.nodup_range.imp
      rintro a b hab x hx y hy he
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact hab (List.cons.inj he).1

def decorated (w ds : List ℕ) := expand (w.zip ds)
def gapMark (a b k : ℕ) := if a<b ∨ 0<k then 1 else 0

private theorem add_gap (a b k : ℕ) (tail : List ℕ) :
    asc ((a+1) :: (List.replicate k 0 ++ (b+1)::tail)) =
    gapMark a b k + asc ((b+1)::tail) := by
  have go (k : ℕ) : rises 0 (List.replicate k 0 ++ (b+1)::tail) = 1+rises (b+1) tail := by
    induction k with
    | zero => simp [rises]
    | succ k ih => simpa [List.replicate_succ,rises] using ih
  cases k with
  | zero => simp [asc,rises,gapMark]
  | succ k => simp [asc,rises,gapMark,List.replicate_succ,go]

def decoratedRow (w : List ℕ) (z : ℕ) : Coeff :=
  ((vectors w.length z).map (fun ds => u^(asc (decorated w ds)))).sum

def markedGap (a b : ℕ) : BlockSeries := PowerSeries.mk (fun k => u^gapMark a b k)
def ones : BlockSeries := PowerSeries.mk (fun _ => 1)
def decorations (w : List ℕ) : BlockSeries := PowerSeries.mk (decoratedRow w)

private theorem zeros_asc (a k : ℕ) : asc ((a+1)::List.replicate k 0) = 0 := by
  change rises (a+1) (List.replicate k 0) = 0
  have hz (n l : ℕ) : rises l (List.replicate n 0)=0 := by
    induction n generalizing l with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,rises,ih]
  exact hz ..

theorem one_position (a : ℕ) : decorations [a] = ones := by
  ext z
  simp only [decorations,ones,PowerSeries.coeff_mk,decoratedRow,List.length_singleton]
  have vv : vectors 1 z=[[z]] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup (vectors_nodup ..) (by simp)).mpr
    intro t
    rw [mem_vectors]
    cases t with
    | nil => simp
    | cons a t => cases t <;> simp
  simp [vv,decorated,expand,zeros_asc]

private theorem flat_mass {α β : Type} (l : List α) (g : α → List β) (f : β → Coeff) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem next_position (a b : ℕ) (w : List ℕ) :
    decorations (a::b::w) = markedGap a b * decorations (b::w) := by
  apply PowerSeries.ext
  intro z
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [decorations,markedGap,PowerSeries.coeff_mk]
  change ((vectors ((b::w).length+1) z).map _).sum = _
  rw [vectors,flat_mass]
  have he (i : ℕ) (hi : i∈List.range (z+1)) :
      ((((vectors (b::w).length (z-i)).map (i :: ·)).map
        (fun ds => u^asc (decorated (a::b::w) ds))).sum) =
      u^gapMark a b i * decoratedRow (b::w) (z-i) := by
    rw [List.map_map,decoratedRow,← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro ds hds
    have hl := ((mem_vectors _ _ _).mp hds).1
    cases ds with
    | nil => simp at hl
    | cons k ds =>
      change u^asc ((a+1)::(List.replicate i 0 ++ (b+1)::(List.replicate k 0 ++ _))) = _
      rw [add_gap,pow_add]
      rfl
  rw [List.map_congr_left he]
  have hrange : (List.range (z+1)).toFinset = Finset.range (z+1) := by ext; simp [List.mem_range]
  simpa only [hrange] using
    (List.sum_toFinset (fun i => u^gapMark a b i * decoratedRow (b::w) (z-i))
      (List.nodup_range (n := z+1))).symm

def lowGap : BlockSeries := 1 + (ones-1)*PowerSeries.C Coeff u
def upGap : BlockSeries := PowerSeries.C Coeff u * ones

theorem gap_series (a b : ℕ) :
    markedGap a b = if a<b then upGap else lowGap := by
  apply PowerSeries.ext
  intro n
  by_cases h : a<b <;> cases n <;>
    simp [markedGap,ones,upGap,lowGap,gapMark,h,PowerSeries.coeff_one,
      mul_comm _ (PowerSeries.C Coeff u),PowerSeries.coeff_C_mul]

theorem decoration_product (a : ℕ) (w : List ℕ) :
    decorations (a::w) = ones * upGap^(rises a w) * lowGap^(nonrises a w) := by
  induction w generalizing a with
  | nil => simp [one_position,rises,nonrises]
  | cons b w ih =>
    rw [next_position,gap_series,ih]
    by_cases h : a<b <;> simp [rises,nonrises,h,pow_add] <;> ring

theorem ones_identity : (1-PowerSeries.X)*ones = (1 : BlockSeries) := by
  rw [sub_mul,one_mul]
  apply PowerSeries.ext
  intro n
  cases n <;> simp [ones,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one]

/-- Coefficient in positive length of the zero-decorated block series (2).
The factors are G, uG and 1+Zu respectively, so no division in ℤ[u] is needed. -/
theorem decorated_blocks (j L : ℕ) :
    ((blockWords j L).map decorations).sum =
      ((blockWords j L).map (fun w => ones * upGap^(asc w) *
        lowGap^(L-1-asc w))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  obtain ⟨len,head,rest⟩ := (blockWords_spec _ _ _).mp hw
  cases w with
  | nil => simp at head
  | cons a w =>
    have h := rises_nonrises a w
    simp only [List.length_cons] at len
    rw [decoration_product,asc,show L-1-rises a w=nonrises a w by omega]

end
end AscentAvoidance.Blocks
