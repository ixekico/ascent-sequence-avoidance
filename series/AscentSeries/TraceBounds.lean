import AscentSeries.RisePaths
import Mathlib.Data.Nat.Choose.Basic
namespace AscentAvoidance.FirstRank
noncomputable section

theorem finish_append (s : State) (u v : List ℕ) :
    finish s (u++v) = finish (finish s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons c u ih => exact ih _

theorem legalTrace_append (s : State) (u v : List ℕ) :
    legalTrace s (u++v) ↔ legalTrace s u ∧ legalTrace (finish s u) v := by
  induction u generalizing s with
  | nil => simp [legalTrace,finish]
  | cons c u ih => simp [legalTrace,finish,ih,and_assoc]

theorem reduced_append (s : State) (u v : List ℕ) :
    reduced s (u++v) ↔ reduced s u ∧ reduced (finish s u) v := by
  induction u generalizing s with
  | nil => simp [reduced,finish]
  | cons c u ih => simp [reduced,finish,ih,and_assoc]

theorem expense_append (s : State) (u v : List ℕ) :
    expense s (u++v) = expense s u + expense (finish s u) v := by
  induction u generalizing s with
  | nil => simp [expense,finish]
  | cons c u ih => simp [expense,finish,ih,Nat.add_assoc]

theorem visits_join (s : State) (u : List ℕ) (c : ℕ) (v : List ℕ) :
    visits s (u++c::v) = visits s u + visits (step (finish s u) c) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [visits,finish,ih,Nat.add_assoc]

theorem expense_zero (s : State) (u : List ℕ) : expense s u=0 ↔ onlyRises s u := by
  induction u generalizing s with
  | nil => simp [expense,onlyRises]
  | cons c u ih =>
    by_cases h : s.last<c <;> simp [expense,onlyRises,cost,h,ih]

theorem first_nonrise {s : State} {cs : List ℕ} (hn : ¬ onlyRises s cs) :
    ∃ u c v, cs=u++c::v ∧ onlyRises s u ∧ ¬ (finish s u).last<c := by
  induction cs generalizing s with
  | nil => exact (hn trivial).elim
  | cons a cs ih =>
    by_cases ha : s.last<a
    · obtain ⟨u,c,v,he,hu,hc⟩ := ih (show ¬ onlyRises (step s a) cs from fun h => hn ⟨ha,h⟩)
      exact ⟨a::u,c,v,by simp [he],⟨ha,hu⟩,hc⟩
    · exact ⟨[],a,cs,rfl,trivial,ha⟩

theorem lift_trace {w l B e s f} (hist : History w l B e) (rep : Realizes w l B s f)
    (good : ¬ Forbidden .first w) (cs : List ℕ) (leg : legalTrace s cs) :
    ∃ w' l' B' f', History w' l' B' (e+expense s cs) ∧ Realizes w' l' B' (finish s cs) f' ∧
      ¬ Forbidden .first w' ∧ B' ≤ B+cs.length := by
  induction cs generalizing w l B e s f with
  | nil => exact ⟨_,_,_,_,hist,rep,good,le_rfl⟩
  | cons c cs ih =>
    have hc := leg.1
    have he : cost l (f c)=cost s.last c := by
      have hlt : l<f c ↔ s.last<c := rep.prev ▸ rep.inc.lt_iff_lt
      simp [cost,hlt]
    have good' : ¬Forbidden .first (w++[f c]) :=
      fun h => (forbidden_snoc.mp h).elim good ((rep.image _).mp ⟨c,rfl⟩)
    obtain ⟨w',l',B',f',hh,hr,hg,hB⟩ := ih (hist.snoc _ ((rep.atMost _).mpr hc))
      (advance rep c hc) good' leg.2
    refine ⟨w',l',B',f',by simpa [expense,he,Nat.add_assoc] using hh,hr,hg,?_⟩
    simp only [List.length_cons,nextBound] at hB ⊢
    split at hB <;> omega

theorem pure_visits {w l B e s f} (hist : History w l B e) (rep : Realizes w l B s f)
    (good : ¬Forbidden .first w) {cs : List ℕ} (leg : legalTrace s cs) (red : reduced s cs)
    (rise : onlyRises s cs) : visits s cs ≤ e+1 := by
  induction cs generalizing w l B e s f with
  | nil => simp only [visits]; split <;> omega
  | cons c cs ih =>
    by_cases can : canonical s
    · obtain ⟨hp,hs⟩ := can
      let b := s.last-1
      let H := upper s
      have eq : s=peak b 0 H := hs
      have hr : Realizes w l B (peak b 0 H) f := eq ▸ rep
      have hu := canonical_budget hist good hr
      rw [eq] at leg red rise ⊢
      exact le_trans (peak_rise_bound leg red rise hp).2 (by omega)
    · have hr : l < f c := rep.prev ▸ rep.inc rise.1
      have hh := hist.snoc (f c) ((rep.atMost c).mpr leg.1)
      simp only [cost,if_pos hr,Nat.add_zero] at hh
      have hg : ¬ Forbidden .first (w++[f c]) :=
        fun h => (forbidden_snoc.mp h).elim good ((rep.image _).mp ⟨c,rfl⟩)
      simpa only [visits,if_neg can,Nat.zero_add] using
        ih hh (advance rep c leg.1) hg leg.2 red.2 rise.2

def triangle (e : ℕ) : ℕ → ℕ
  | 0 => e+1
  | d+1 => e+1+triangle (e+1) d

theorem triangle_eq (e d : ℕ) :
    triangle e d = (d+2).choose 2 + (d+1)*e := by
  induction d generalizing e with
  | zero => simp [triangle,Nat.choose,Nat.add_comm]
  | succ d ih =>
    rw [triangle,ih,Nat.choose_succ_succ (d+2) 1,Nat.choose_one_right]
    ring

def spanBound (B : ℕ) : ℕ → ℕ
  | 0 => 3*B+2
  | d+1 => 3*B+3+spanBound (4*B+3) d

theorem span_mono_left (d : ℕ) {a b : ℕ} (h : a≤b) : spanBound a d ≤ spanBound b d := by
  induction d generalizing a b with
  | zero => simp only [spanBound]; omega
  | succ d ih =>
    have := ih (show 4*a+3≤4*b+3 by omega)
    simp only [spanBound]; omega

theorem span_mono_right (B : ℕ) {a b : ℕ} (h : a≤b) : spanBound B a ≤ spanBound B b := by
  apply monotone_nat_of_le_succ _ h
  intro k
  have := span_mono_left k (show B≤4*B+3 by omega)
  rw [spanBound]; omega

theorem reduced_bounds {w l B e s f} (hist : History w l B e) (rep : Realizes w l B s f)
    (good : ¬ Forbidden .first w) {cs : List ℕ} (leg : legalTrace s cs) (red : reduced s cs) :
    cs.length ≤ spanBound B (expense s cs) ∧ visits s cs ≤ triangle e (expense s cs) := by
  induction heq : expense s cs generalizing w l B e s f cs with
  | zero =>
    have hr := (expense_zero ..).mp heq
    exact ⟨pure_length hist rep leg red hr,pure_visits hist rep good leg red hr⟩
  | succ d ih =>
    have hn : ¬ onlyRises s cs := fun h => by have := (expense_zero ..).mpr h; omega
    obtain ⟨u,c,v,rfl,hu,hc⟩ := first_nonrise hn
    obtain ⟨lu,lv⟩ := (legalTrace_append ..).mp leg
    obtain ⟨ru,rv⟩ := (reduced_append ..).mp red
    have eu := (expense_zero ..).mpr hu
    have hrest : expense (step (finish s u) c) v = d := by
      have hex : 1+expense (step (finish s u) c) v = d+1 := by
        simpa [expense_append,eu,expense,cost,hc] using heq
      omega
    obtain ⟨w',l',B',f',hh,hr,hg,hB⟩ := lift_trace hist rep good u lu
    rw [eu,Nat.add_zero] at hh
    have nr : ¬ l' < f' c := fun h => hc (hr.inc.lt_iff_lt.mp (hr.prev.symm ▸ h))
    have hh' := hh.snoc _ ((hr.atMost _).mpr lv.1)
    rw [show cost l' (f' c)=1 by simp [cost,nr]] at hh'
    have hg' : ¬ Forbidden .first (w'++[f' c]) :=
      fun h => (forbidden_snoc.mp h).elim hg ((hr.image _).mp ⟨c,rfl⟩)
    obtain ⟨len,vis⟩ := ih hh' (advance hr c lv.1) hg' lv.2 rv.2 hrest
    have hlen := pure_length hist rep lu ru hu
    have hvisit := pure_visits hist rep good lu ru hu
    have hcmp := span_mono_left d (show nextBound l' B' (f' c) ≤ 4*B+3 by
      simp [nextBound,nr]; omega)
    rw [visits_join,List.length_append,List.length_cons,spanBound,triangle]
    omega

end
end AscentAvoidance.FirstRank
