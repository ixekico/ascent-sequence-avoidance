import AscentSeries.TraceBounds
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.LinearCombination

namespace AscentAvoidance.FirstRank
open Transfer
noncomputable section

def ordinary (K d : ℕ) (s : State) : R := PowerSeries.mk fun n => (paths K n d s : ℚ)
def rest (K d : ℕ) (s : State) := (ranks K d s).filter fun c => !decide (erased s c)
def repeatFactor (s : State) : R := if canonical s then (1-X)⁻¹ else 1
def weight (s : State) (cs : List ℕ) : R := X^cs.length * ((1-X)⁻¹)^visits s cs

def skeleton (K : ℕ) : ℕ → ℕ → State → List (List ℕ)
  | 0, _, _ => []
  | fuel+1, d, s => (if d=0 then [[]] else []) ++ (rest K d s).flatMap fun c =>
      (skeleton K fuel (d-cost s.last c) (step s c)).map (c :: ·)

@[simp] theorem mem_rest (K d : ℕ) (s : State) (c : ℕ) :
    c ∈ rest K d s ↔ (c<s.width ∧ cost s.last c≤d ∧ step s c ∈ stateSet K) ∧ ¬erased s c := by
  simp [rest]

theorem skeleton_sound {K fuel d s cs} (h : cs ∈ skeleton K fuel d s) :
    cs.length < fuel ∧ legalTrace s cs ∧ reduced s cs ∧ expense s cs=d := by
  induction fuel generalizing d s cs with
  | zero => simp [skeleton] at h
  | succ fuel ih =>
    simp only [skeleton,List.mem_append,List.mem_flatMap,List.mem_map] at h
    rcases h with h | ⟨c,hc,v,hv,rfl⟩
    · split at h <;> simp_all [legalTrace,reduced,expense]
    · obtain ⟨⟨hce,hcost,_⟩,nr⟩ := (mem_rest ..).mp hc
      obtain ⟨hl,hleg,hred,he⟩ := ih hv
      exact ⟨by simp; omega,⟨hce,hleg⟩,⟨nr,hred⟩,by change cost s.last c+_=d; omega⟩

theorem skeleton_complete {D fuel w l B past s f cs d} (hist : History w l B past)
    (rep : Realizes w l B s f) (good : ¬ Forbidden .first w) (budget : past+d ≤ D)
    (len : cs.length < fuel) (leg : legalTrace s cs) (red : reduced s cs) (he : expense s cs=d) :
    cs ∈ skeleton (cutoff D) fuel d s := by
  induction fuel generalizing w l B past s f cs d with
  | zero => omega
  | succ fuel ih =>
    cases cs with
    | nil => have hd : 0=d := he; simp [skeleton,← hd]
    | cons c cs =>
      have hc := leg.1
      have hg : ¬ Forbidden .first (w++[f c]) :=
        fun h => (forbidden_snoc.mp h).elim good ((rep.image _).mp ⟨c,rfl⟩)
      have hh := hist.snoc _ ((rep.atMost c).mpr hc)
      have hr := advance rep c hc
      have hco : cost l (f c)=cost s.last c := by
        have hl : l < f c ↔ s.last<c := rep.prev ▸ rep.inc.lt_iff_lt
        simp [cost,hl]
      have hw := hr.width_eq
      have hx := available_budget hh hg
      change cost s.last c + expense (step s c) cs = d at he
      have hm := step_mem (K := cutoff D) (s := s) (c := c) (by dsimp [cutoff]; omega) hr.last_lt
      apply List.mem_append_right _ (List.mem_flatMap.mpr ?_)
      refine ⟨c,(mem_rest ..).mpr ⟨⟨hc,by omega,hm⟩,red.1⟩,List.mem_map.mpr ⟨cs,?_,rfl⟩⟩
      exact ih hh hr hg (by omega) (by simpa using len) leg.2 red.2 (by omega)

theorem skeleton_nodup (K fuel d : ℕ) (s : State) : (skeleton K fuel d s).Nodup := by
  induction fuel generalizing d s with
  | zero => simp [skeleton]
  | succ fuel ih =>
    rw [skeleton,List.nodup_append]
    refine ⟨by split <;> simp,?_,?_⟩
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro c _
        exact (ih _ _).map (fun {_ _} he => (List.cons.inj he).2)
      · have nd : (rest K d s).Nodup := (List.nodup_range.filter _).filter _
        apply nd.imp
        intro c c' h x hx y hy he
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
        exact h (List.cons.inj he).1
    · intro v hv hv'
      split at hv <;> simp_all

private theorem sum_filters {α : Type} (L : List α) (p : α → Bool) (g : α → R) :
    (L.map g).sum = ((L.filter p).map g).sum + ((L.filter (fun c => !p c)).map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : p a <;> simp [h,ih,add_assoc,add_comm,add_left_comm]

private theorem erased_part (K d : ℕ) {s : State} (hs : s ∈ stateSet K) :
    ((ranks K d s).filter fun c => decide (erased s c)) =
       if canonical s then [s.last+1] else [] := by
  classical
  by_cases h : canonical s
  · rw [if_pos h]
    have hl := erased_loop (show erased s (s.last+1) from ⟨h,rfl⟩)
    have perm : (((ranks K d s).filter fun c => decide (erased s c))).Perm [s.last+1] := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).filter _) (by simp)).mpr
      intro c
      simp only [List.mem_filter,mem_ranks,decide_eq_true_eq,List.mem_singleton,erased]
      constructor
      · exact fun hh => hh.2.2
      · rintro rfl
        exact ⟨⟨List.mem_range.mpr hl.1,by simp [cost,hl.2.1],by rw [hl.2.2]; exact hs⟩,h,rfl⟩
    simpa using perm
  · rw [if_neg h]
    simp [erased,h]

private theorem coeff_list {α : Type} (n : ℕ) (l : List α) (f : α → R) :
    PowerSeries.coeff ℚ n (l.map f).sum = (l.map (fun a => PowerSeries.coeff ℚ n (f a))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem ordinary_eq (K d : ℕ) (s : State) :
    ordinary K d s = (if d=0 then 1 else 0) + X*
      ((ranks K d s).map (fun c => ordinary K (d-cost s.last c) (step s c))).sum := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    by_cases hd : d=0 <;> simp [ordinary,paths,hd,X,PowerSeries.coeff_zero_X_mul]
  | succ n =>
    by_cases hd : d=0 <;>
      simp [ordinary,hd,X,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,paths_step,coeff_list,
        List.map_map,Function.comp_def,Nat.cast_list_sum]

theorem ordinary_reduced (K d : ℕ) {s : State} (hs : s∈stateSet K) :
    ordinary K d s = repeatFactor s * ((if d=0 then 1 else 0) + X*
      ((rest K d s).map (fun c => ordinary K (d-cost s.last c) (step s c))).sum) := by
  have h := ordinary_eq K d s
  let g := fun c => ordinary K (d-cost s.last c) (step s c)
  have he := sum_filters (ranks K d s) (fun c => decide (erased s c)) g
  rw [erased_part K d hs] at he
  change ordinary K d s = _ + X * ((ranks K d s).map g).sum at h
  rw [he] at h
  change ordinary K d s = _ + X * (((if canonical s then [s.last+1] else []).map g).sum +
    ((rest K d s).map g).sum) at h
  by_cases can : canonical s
  · have hl := erased_loop (show erased s (s.last+1) from ⟨can,rfl⟩)
    have self : g (s.last+1) = ordinary K d s := by simp [g,hl.2.2,cost,hl.2.1]
    simp only [if_pos can,List.map_singleton,List.sum_singleton,self] at h
    have inv : (1-X)⁻¹*(1-X)=(1:R) := PowerSeries.inv_mul_cancel _ (by simp [X])
    unfold repeatFactor
    rw [if_pos can]
    calc
      _ = ((1-X)⁻¹*(1-X))*ordinary K d s := by rw [inv,one_mul]
      _ = _ := by change _ = (1-X)⁻¹*((if d=0 then 1 else 0)+X*((rest K d s).map g).sum)
                  linear_combination (1-X)⁻¹*h
  · simpa [repeatFactor,can,g] using h

theorem weight_nil (s : State) : weight s [] = repeatFactor s := by
  by_cases h : canonical s <;> simp [weight,visits,repeatFactor,h]

theorem weight_cons (s : State) (c : ℕ) (v : List ℕ) :
    weight s (c::v) = repeatFactor s * X * weight (step s c) v := by
  by_cases h : canonical s <;> simp [weight,visits,repeatFactor,h,pow_add,pow_succ] <;> ring

private theorem sum_flat {α β : Type} (l : List α) (g : α → List β) (f : β → R) :
    ((l.flatMap g).map f).sum = (l.map (fun a => ((g a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem finite_evaluation (K fuel d : ℕ) (s : State) (hs : s∈stateSet K)
    (bound : ∀ cs, legalTrace s cs → reduced s cs → expense s cs ≤ d → cs.length<fuel) :
    ordinary K d s = ((skeleton K fuel d s).map (weight s)).sum := by
  induction fuel generalizing d s with
  | zero => exact (Nat.not_lt_zero _ (bound [] trivial trivial (Nat.zero_le _))).elim
  | succ fuel ih =>
    rw [ordinary_reduced _ _ hs,skeleton,List.map_append,List.sum_append,sum_flat]
    have part (c : ℕ) (hc : c ∈ rest K d s) :
        (((skeleton K fuel (d-cost s.last c) (step s c)).map (c :: ·)).map (weight s)).sum =
        (repeatFactor s*X)*ordinary K (d-cost s.last c) (step s c) := by
      obtain ⟨⟨hwidth,hj,hstate⟩,hr⟩ := (mem_rest ..).mp hc
      rw [ih _ _ hstate (by
        intro cs hl hred he
        have := bound (c::cs) ⟨hwidth,hl⟩ ⟨hr,hred⟩ (by change cost s.last c+_ ≤ d; omega)
        simpa using this)]
      simp [List.map_map,Function.comp_def,weight_cons,List.sum_map_mul_left]
    have hsums := List.map_congr_left part
    rw [hsums]
    rw [List.sum_map_mul_left]
    by_cases hd : d=0 <;> simp [hd,weight_nil,mul_add,mul_assoc]

def roots (d : ℕ) :=
  skeleton (cutoff d) (spanBound 1 d+1) d initial

theorem initial_expansion (d : ℕ) :
    sliceSeries d = X*((roots d).map (weight initial)).sum := by
  have idn : sliceSeries d = X*ordinary (cutoff d) d initial := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [sliceSeries,sliceCount,X,PowerSeries.coeff_zero_X_mul]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp [sliceSeries,ordinary,PowerSeries.coeff_mk,layer_count,words_length]
  rw [idn]
  congr 1
  apply finite_evaluation _ _ _ _ (initial_mem d)
  intro cs h red hcost
  have hlen := (reduced_bounds History.start initial_realizes (singleton_good _) h red).1
  exact Nat.lt_succ_of_le (hlen.trans (span_mono_right 1 hcost))

theorem root_visits (d : ℕ) {cs : List ℕ} (h : cs∈roots d) :
    visits initial cs ≤ (d+2).choose 2 := by
  obtain ⟨_,hl,hr,he⟩ := skeleton_sound h
  have hb := (reduced_bounds History.start initial_realizes (singleton_good _) hl hr).2
  simpa [he,triangle_eq] using hb

end
end AscentAvoidance.FirstRank
