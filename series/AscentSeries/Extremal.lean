import AscentSeries.Joining
import AscentSeries.PolePolynomial
namespace AscentAvoidance.FirstRank
open Finset Growth Transfer
noncomputable section

theorem decode_rises {w l B s f} (rep : Realizes w l B s f) {cs}
    (leg : legalTrace s cs) (rise : onlyRises s cs) : IncRun (l::decode s f cs) := by
  induction cs generalizing w l B s f with
  | nil => simp [decode,IncRun,List.pairwise_cons]
  | cons c cs ih =>
    have hl : l<f c := rep.prev ▸ rep.inc rise.1
    have rt := ih (advance rep c leg.1) leg.2 rise.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,rt⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hl
    · exact lt_trans hl ((List.pairwise_cons.mp rt).1 _ ha)

theorem decode_prefix {s : State} {f : ℕ→ℕ} (hf : StrictMono f) {cs ds tail}
    (eq : decode s f cs=decode s f ds++tail) : ∃ rest, cs=ds++rest := by
  induction ds generalizing s f cs with
  | nil => exact ⟨cs,rfl⟩
  | cons c ds ih =>
    cases cs with
    | nil => simp [decode] at eq
    | cons d cs =>
      obtain ⟨hd,ht⟩ := List.cons.inj eq
      have he := hf.injective hd
      subst d
      obtain ⟨r,hr⟩ := ih (hf.comp (embed_inc (filter_subset _ _))) ht
      exact ⟨r,by simp [hr]⟩

private theorem initial_interval (v : List ℕ) (inc : IncRun v) (a k : ℕ)
    (base : ∀z∈v, a≤z) (full : ∀ i<k, a+i∈v) :
    ∃ rest, v=List.range' a k ++ rest := by
  induction k generalizing a v with
  | zero => exact ⟨v,rfl⟩
  | succ k ih =>
    have ha : a∈v := by simpa using full 0 (Nat.zero_lt_succ _)
    cases v with
    | nil => simp at ha
    | cons z v =>
      obtain ⟨hp,ht⟩ := List.pairwise_cons.mp inc
      have hz : z=a := by
        have := base z (by simp)
        rcases List.mem_cons.mp ha with hr | hm
        · omega
        · have := hp a hm; omega
      subst z
      obtain ⟨rest,he⟩ := ih v ht (a+1) (fun z hz => hp _ hz) (by
        intro i hi
        have hm := full (i+1) (by omega)
        rcases List.mem_cons.mp hm with bad | hm
        · omega
        · simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hm)
      exact ⟨rest,by simp [List.range',he]⟩

theorem join_unique (b : ℕ) {c cs c' cs'} (J : Join b c cs) (J' : Join b c' cs')
    (chosen : decode (peak b 0 1) id (c'::cs')=List.range (b+2)) :
    c::cs=c'::cs' := by
  classical
  let s := peak b 0 1
  let v := decode s id (c::cs)
  obtain ⟨leg,cn,rise,hzero,done⟩ := J
  have rep := art_rep b
  have tr := trace_realizes rep leg
  have lastRep := tr.1
  change Realizes ([b,b+1]++v) (finalLetter (b+1) v) (b+2+rises (b+1) v) _ _ at lastRep
  rw [done] at lastRep
  let f := finalBook s id (c::cs)
  have prev : f 1=finalLetter (b+1) v := lastRep.prev
  have inc : IncRun v := decode_rises (advance rep c leg.1) leg.2 rise
  have nd := (show v.Pairwise (·<·) from inc).imp (fun h => Nat.ne_of_lt h)
  have expenseOne : nonrises (b+1) v=1 := by
    rw [← tr.2]
    simp [expense,cost,cn,(expense_zero ..).mpr rise]
  have nv := rises_nonrises (b+1) v
  have stock := unused_identity lastRep
  have stSize : ((range (peak 0 0 (b+2)).width) \ (peak 0 0 (b+2)).used).card=b+2 := by
    rw [card_sdiff (by intro i hi; simp [peak] at hi ⊢; omega),card_range]
    simp [peak]
  rw [stSize] at stock
  have hcard : ([b,b+1]++v).toFinset.card = v.toFinset.card := by
    rw [List.toFinset_card_of_nodup nd]; omega
  have sets : v.toFinset=([b,b+1]++v).toFinset :=
    Finset.eq_of_subset_of_card_le (fun z hz => List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp hz))) hcard.le
  have mx : b+1≤finalLetter (b+1) v := by
    have hrep : Realizes ([b,b+1]++v) (f (0+0+1)) _ (peak 0 0 (b+2)) f := prev.symm ▸ lastRep
    have bound := peak_top (b := 0) (g := 0) (h := b+2) hrep (b+1) (by simp)
    rwa [show f (0+0+1)=finalLetter (b+1) v from prev] at bound
  have allLow (z : ℕ) (hz : z<b+2) : z∈v := by
    apply List.mem_toFinset.mp
    rw [sets,List.mem_toFinset]
    by_cases hn : z∈[b,b+1]++v
    · exact hn
    exfalso
    obtain ⟨i,he⟩ := missing_available (w := [b,b+1]++v) lastRep z hn
    have hle : i≤1 := lastRep.inc.le_iff_le.mp (show f i≤f 1 by change f i=z at he; omega)
    exact hn (he ▸ (lastRep.used i).mp (by simp [peak]; omega))
  obtain ⟨rem,he⟩ := initial_interval v inc 0 (b+2) (by simp) (by simpa using allLow)
  rw [← List.range_eq_range'] at he
  obtain ⟨rs,eq⟩ := decode_prefix (s := s) strictMono_id
    (show decode s id (c::cs)=decode s id (c'::cs')++rem by rw [chosen]; exact he)
  cases rs with
  | nil => simpa using eq
  | cons a rs =>
    obtain ⟨hc,ht⟩ := List.cons.inj eq
    subst c'
    have no := (prior_zero_iff ..).mp hzero cs' a rs ht
    have end' := J'.2.2.2.2
    change finish (step s c) cs'=peak 0 0 (b+2) at end'
    rw [end'] at no
    simp at no

def joinHead (b : ℕ) := (join_exists b).choose
def joinTail (b : ℕ) := (join_exists b).choose_spec.choose
theorem chosen_join (b : ℕ) : Join b (joinHead b) (joinTail b) ∧
    decode (peak b 0 1) id (joinHead b :: joinTail b)=List.range (b+2) :=
  (join_exists b).choose_spec.choose_spec

def extremal : ℕ → List ℕ
  | 0 => [1]
  | d+1 => extremal d ++ joinHead d :: (joinTail d ++ saturated 0 (d+2))

theorem pole_succ (d : ℕ) : poleBound (d+1)=poleBound d+(d+2) := by
  unfold poleBound
  rw [Nat.choose_succ_succ (d+2) 1,Nat.choose_one_right,add_comm]

theorem extremal_spec (d : ℕ) :
    legalTrace initial (extremal d) ∧ reduced initial (extremal d) ∧
    expense initial (extremal d)=d ∧ visits initial (extremal d)=poleBound d ∧
    finish initial (extremal d)=peak d 0 1 := by
  induction d with
  | zero =>
    have ni : ¬canonical initial := by simp [canonical,initial,upper,peak]
    have hi : initial.last<1 := by decide
    have hi' : 1 < initial.width := by decide
    simp [extremal,legalTrace,reduced,expense,visits,finish,erased,ni,initial_rise,
      poleBound,cost,hi,hi',canonical_peak,Nat.choose]
  | succ d ih =>
    obtain ⟨hl,hr,he,hv,hf⟩ := ih
    obtain ⟨jl,jn,ja,jv,jf⟩ := (chosen_join d).1
    obtain ⟨sl,sr,sa,sv,sf⟩ := saturates 0 (d+2) (by omega)
    have jred := reduced_of_prior_zero jv
    have use : cost (peak d 0 1).last (joinHead d)=1 := by simp [cost,jn]
    have notErase : ¬erased (peak d 0 1) (joinHead d) :=
      fun h => jn (erased_loop h).2.1
    have hf' : finish (step (peak d 0 1) (joinHead d)) (joinTail d)=peak 0 0 (d+2) := jf
    have jexp := (expense_zero ..).mpr ja
    have sexp := (expense_zero ..).mpr sa
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [extremal,legalTrace_append,hf,legalTrace,hf',hl,jl.1,jl.2,sl,true_and]
    · simp only [extremal,reduced_append,hf,reduced,hf',hr,jred,notErase,sr,true_and]; simp
    · simp only [extremal,expense_append,hf,expense,hf',he,jexp,sexp,use,zero_add,add_zero]
    · change visits initial (extremal d ++ joinHead d :: (joinTail d ++ saturated 0 (d+2)))=_
      rw [visits_join,hf,visits_append,jv,zero_add,hf',sv,hv,pole_succ]
    · simp only [extremal,finish_append,hf,finish,hf',sf]; congr 1; omega

theorem last_nonrise {s cs} (hn : ¬onlyRises s cs) :
    ∃ u c v, cs=u++c::v ∧ ¬(finish s u).last<c ∧ onlyRises (step (finish s u) c) v := by
  induction cs generalizing s with
  | nil => exact (hn trivial).elim
  | cons a cs ih =>
    by_cases ha : onlyRises (step s a) cs
    · exact ⟨[],a,cs,rfl,fun h => hn ⟨h,ha⟩,ha⟩
    · obtain ⟨u,c,v,he,hc,hv⟩ := ih ha
      exact ⟨a::u,c,v,by simp [he],hc,hv⟩

theorem extremal_unique (d : ℕ) {cs} (hl : legalTrace initial cs) (hr : reduced initial cs)
    (he : expense initial cs=d) (hv : visits initial cs=poleBound d) : cs=extremal d := by
  induction d generalizing cs with
  | zero =>
    have ha := (expense_zero ..).mp he
    cases cs with
    | nil => simp [visits,initial,canonical,upper,peak,poleBound,Nat.choose] at hv
    | cons c cs =>
      have hc : c<2 := hl.1
      have hc' : 0<c := ha.1
      have eq : c=1 := by omega
      subst c
      have hl' := hl.2
      have hr' := hr.2
      have ha' := ha.2
      rw [initial_rise] at hl' hr' ha'
      have val : visits (peak 0 0 1) cs=1 := by
        have ni : ¬ canonical initial := by simp [canonical,upper,initial,peak]
        simpa only [visits,if_neg ni,zero_add,initial_rise] using hv
      have hsat := saturated_unique (by decide : 0<1) hl' hr' ha' val
      rw [hsat]; rfl
  | succ d ih =>
    obtain ⟨u,c,v,rfl,hn,ha⟩ := last_nonrise (show ¬onlyRises initial cs from
      fun h => by have := (expense_zero ..).mpr h; omega)
    obtain ⟨lu,lv⟩ := (legalTrace_append ..).mp hl
    obtain ⟨ru,rv⟩ := (reduced_append ..).mp hr
    have eu : expense initial u=d := by
      simp [expense_append,expense,cost,hn,(expense_zero ..).mpr ha] at he
      omega
    obtain ⟨w,l,B,f,hw,rep,good,_⟩ := lift_trace History.start initial_realizes
      (singleton_good _) u lu
    simp only [eu,zero_add] at hw
    have hb := (rep.atMost c).mpr lv.1
    have hc : ¬l<f c := fun h => hn (rep.inc.lt_iff_lt.mp (rep.prev.symm ▸ h))
    have hist := hw.snoc (f c) hb
    rw [show cost l (f c)=1 by simp [cost,hc]] at hist
    have good' : ¬Forbidden .first (w++[f c]) :=
      fun h => (forbidden_snoc.mp h).elim good ((rep.image _).mp ⟨_,rfl⟩)
    have rep' := advance rep c lv.1
    have vcap := pure_visits hist rep' good' lv.2 rv.2 ha
    have ucap := (reduced_bounds History.start initial_realizes (singleton_good _) lu ru).2
    rw [eu,triangle_eq] at ucap
    change visits initial u ≤ (d+2).choose 2 + (d+1)*0 at ucap
    simp only [Nat.mul_zero,Nat.add_zero] at ucap
    change visits initial u ≤ poleBound d at ucap
    rw [visits_join,pole_succ] at hv
    have eU := ih lu ru eu (by omega)
    have cf : finish initial u = peak d 0 1 := eU ▸ (extremal_spec d).2.2.2.2
    obtain ⟨p,hp,hzero,hpeak⟩ := tight_run hist rep' good' lv.2 rv.2 ha (by omega)
    subst v
    obtain ⟨lp,_⟩ := (legalTrace_append ..).mp lv.2
    obtain ⟨ap,_⟩ := (onlyRises_append ..).mp ha
    have jj : Join d c p := by
      unfold Join
      rw [← cf]
      exact ⟨⟨lv.1,lp⟩,hn,ap,hzero,hpeak⟩
    have eq := join_unique d jj (chosen_join d).1 (chosen_join d).2
    obtain ⟨ch,ct⟩ := List.cons.inj eq
    rw [eU,ch,ct]; rfl

theorem sharp_numerator (d : ℕ) : (polynomial d).eval 1=1 := by
  have one : tight d = [extremal d] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup ((skeleton_nodup ..).filter _) (by simp)).mpr
    intro cs
    change cs∈(roots d).filter _ ↔ _
    simp only [List.mem_filter,beq_iff_eq,List.mem_singleton]
    constructor
    · rintro ⟨hs,hmax⟩
      obtain ⟨_,hl,hr,he⟩ := skeleton_sound hs
      exact extremal_unique d hl hr he hmax
    · rintro rfl
      obtain ⟨hl,hr,he,hv,_⟩ := extremal_spec d
      refine ⟨skeleton_complete History.start initial_realizes (singleton_good _) (by omega) ?_ hl hr he,hv⟩
      have hlen := (reduced_bounds History.start initial_realizes (singleton_good _) hl hr).1
      rw [he] at hlen; omega
  rw [numerator_at_one,one]; norm_num

end
end AscentAvoidance.FirstRank
