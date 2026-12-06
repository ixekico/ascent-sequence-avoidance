import AscentSeries.FirstLanguage
import AscentSeries.Transfer

namespace AscentAvoidance.FirstRank
open Finset
open scoped BigOperators Matrix
noncomputable section

abbrev Node (K : ℕ) := ↥(stateSet K)

def edges (K b : ℕ) : Matrix (Node K) (Node K) ℕ := fun i j =>
  ∑ c ∈ range i.val.width, if cost i.val.last c = b ∧ step i.val c = j.val then 1 else 0

private theorem sum_node (K : ℕ) (s : State) (g : State → ℕ) :
    (∑ j : Node K, if s = j.val then g j.val else 0) =
      if s ∈ stateSet K then g s else 0 := by
  classical
  by_cases hs : s ∈ stateSet K
  · let i : Node K := ⟨s,hs⟩
    calc
      _ = ∑ j : Node K, if j=i then g s else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j; simp [i]
        · have hne : s ≠ j.val := fun h => hj (Subtype.ext h.symm)
          simp [hj,hne]
      _ = _ := by simp [hs]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro j _
    exact if_neg (fun (h : s = j.val) => hs (h.symm ▸ j.property))

theorem row_apply (K b : ℕ) (i : Node K) (g : State → ℕ) :
    (∑ j : Node K, edges K b i j * g j.val) =
    ∑ c ∈ range i.val.width, if cost i.val.last c=b ∧ step i.val c ∈ stateSet K
      then g (step i.val c) else 0 := by
  classical
  simp only [edges,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases he : cost i.val.last c=b
  · simpa [he,ite_mul] using sum_node K (step i.val c) g
  · simp [he]

def paths (K : ℕ) : ℕ → ℕ → State → ℕ
  | 0, d, _ => if d=0 then 1 else 0
  | n+1, d, s => ∑ c ∈ range s.width,
    if cost s.last c ≤ d ∧ step s c ∈ stateSet K then
      paths K n (d-cost s.last c) (step s c) else 0

private theorem filtered_sum (l : List ℕ) (p : ℕ → Bool) (g : ℕ → ℕ) :
    ((l.filter p).map g).sum = (l.map (fun i => if p i then g i else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases he : p a <;> simp [he,ih]

private theorem list_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem paths_step (K k j : ℕ) (s : State) :
    paths K (k+1) j s = ((ranks K j s).map
      (fun c => paths K k (j-cost s.last c) (step s c))).sum := by
  simp only [paths,ranks,filtered_sum,list_range_sum,decide_eq_true_eq]

theorem words_length (K k j : ℕ) (s : State) (f : ℕ → ℕ) :
    (words K k j s f).length = paths K k j s := by
  induction k generalizing j s f with
  | zero => by_cases h : j=0 <;> simp [words,paths,h]
  | succ k ih =>
    simp only [words,List.length_flatMap,Function.comp_def,List.length_map,ih,paths,
      ranks,filtered_sum,list_range_sum,decide_eq_true_eq]

theorem paths_walks (K k j : ℕ) (i : Node K) :
    paths K k j i.val = Transfer.walks (edges K 0) (edges K 1) k j i := by
  induction k generalizing j i with
  | zero => rfl
  | succ k ih =>
    have hx (b d : ℕ) (i : Node K) :
        (∑ t, edges K b i t * Transfer.walks (edges K 0) (edges K 1) k d t) =
        ∑ c ∈ range i.val.width, if cost i.val.last c=b ∧ step i.val c ∈ stateSet K
           then paths K k d (step i.val c) else 0 := by
      simpa only [← ih] using row_apply K b i (paths K k d)
    cases j with
    | zero =>
      rw [paths,Transfer.walks,hx]
      apply sum_congr rfl
      intro c _
      by_cases h : i.val.last < c <;> simp [cost,h]
    | succ j =>
      rw [paths,Transfer.walks,hx,hx,← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      by_cases h : i.val.last < c <;> simp [cost,h]

def sliceSeries (d : ℕ) : Transfer.R := PowerSeries.mk fun n => (sliceCount n d : ℚ)

/-- The transfer-matrix formula for precisely d nonrises, for literal 0120
avoidance at every length. A and B count rank choices with multiplicity. -/
theorem slice_matrix (d : ℕ) :
    let K := cutoff d
    let A := edges K 0
    let B := edges K 1
    let R := Transfer.resolvent A
    sliceSeries d = Transfer.X *
      ((R * (Transfer.weighted B * R)^d) *ᵥ (fun _ => 1)) ⟨initial,initial_mem d⟩ := by
  dsimp only
  rw [← Transfer.transfer]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [sliceSeries,sliceCount,Transfer.X,PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [sliceSeries,Transfer.F,PowerSeries.coeff_mk,layer_count,words_length]
    exact congrArg Nat.cast (paths_walks (cutoff d) k d ⟨initial,initial_mem d⟩)

theorem nonrises_le (l : ℕ) (v : List ℕ) : nonrises l v ≤ v.length := by
  induction v generalizing l with
  | nil => rfl
  | cons z v ih =>
    have := ih z
    simp only [nonrises,List.length_cons]
    split <;> omega

private theorem sum_partition (xs : List (List ℕ)) (n : ℕ) (bound : ∀ w ∈ xs, statistic w < n) :
    ∑ d ∈ range n, (xs.filter (fun w => statistic w == d)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := bound a (by simp)
    have htail := ih (fun w hw => bound w (by simp [hw]))
    calc
      _ = ∑ d ∈ range n, ((xs.filter (fun w => statistic w == d)).length +
            if d=statistic a then 1 else 0) := by
          apply sum_congr rfl
          intro d _
          by_cases h : statistic a = d
          · subst d; simp
          · simp [h,Ne.symm h]
      _ = _ := by rw [sum_add_distrib,htail]; simp [ha]

theorem sum_slice (k : ℕ) : (∑ d ∈ range (k+1), sliceCount (k+1) d) = count .first (k+1) := by
  apply sum_partition
  intro w hw
  obtain ⟨hl,_,_⟩ := (enumerate_spec .first (k+1) w).mp hw
  cases w with
  | nil => simp at hl
  | cons a xs =>
    have := nonrises_le a xs
    change nonrises a xs < k+1
    simp only [List.length_cons] at hl
    omega

end
end AscentAvoidance.FirstRank
