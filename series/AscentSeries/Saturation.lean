import AscentSeries.TraceDecode
namespace AscentAvoidance.FirstRank
noncomputable section

def saturated (b : ℕ) : ℕ → List ℕ
  | 0 | 1 => []
  | h+2 => (b+3)::(b+3)::saturated (b+1) (h+1)

def fromPeak (b g h : ℕ) := if g=0 then saturated b h else (b+g+2)::saturated (b+g) h

theorem saturates (b h : ℕ) (hh : 0<h) :
    let s := peak b 0 h
    let cs := saturated b h
    legalTrace s cs ∧ reduced s cs ∧ onlyRises s cs ∧ visits s cs=h ∧
      finish s cs=peak (b+(h-1)) 0 1 := by
  cases h with
  | zero => contradiction
  | succ h =>
    induction h generalizing b with
    | zero => simp [saturated,legalTrace,reduced,onlyRises,visits,canonical_peak,finish]
    | succ h ih =>
      have ht : 1<h+2 := by omega
      have h₁ : step (peak b 0 (h+2)) (b+3)=peak b 1 (h+1) := by
        simpa using peak_rise b 0 (h+2) 1 ht
      have h₂ : step (peak b 1 (h+1)) (b+3)=peak (b+1) 0 (h+1) := by
        simpa using peak_rise b 1 (h+1) 0 (by omega)
      obtain ⟨l,r,a,v,f⟩ := ih (b+1) (Nat.zero_lt_succ _)
      have hc₁ : canonical (peak b 0 (h+2)) := (canonical_peak ..).mpr ⟨by omega,rfl⟩
      have hc₂ : ¬ canonical (peak b 1 (h+1)) := by simp
      have he₁ : ¬ erased (peak b 0 (h+2)) (b+3) :=
        fun e => by have eq : b+3=b+0+1+1 := e.2; omega
      have he₂ : ¬ erased (peak b 1 (h+1)) (b+3) := fun e => hc₂ e.1
      simp only [saturated,legalTrace,reduced,onlyRises,visits,finish,h₁,h₂,if_pos hc₁,if_neg hc₂]
      refine ⟨⟨?_,?_,l⟩,⟨he₁,he₂,r⟩,⟨?_,?_,a⟩,?_,?_⟩
      · dsimp [peak]; omega
      · dsimp [peak]; omega
      · dsimp [peak]; omega
      · dsimp [peak]; omega
      · omega
      · rw [f]; congr 1; omega

theorem saturated_unique {b g h : ℕ} {cs : List ℕ} (hp : 0<h)
    (leg : legalTrace (peak b g h) cs) (red : reduced (peak b g h) cs)
    (rise : onlyRises (peak b g h) cs) (maximal : visits (peak b g h) cs=h) :
    cs = fromPeak b g h := by
  induction cs generalizing b g h with
  | nil =>
    simp only [visits,canonical_peak] at maximal
    split at maximal
    · obtain ⟨_,rfl⟩ := ‹0<h ∧ g=0›
      subst h; rfl
    · omega
  | cons c cs ih =>
    have hlt : b+g+1<c := rise.1
    have hcap : c<b+g+1+1+h := leg.1
    let t := c-(b+g+2)
    have ht : t<h := by dsimp [t]; omega
    have he : c=b+g+2+t := by dsimp [t]; omega
    have hs : step (peak b g h) c=peak (b+g) t (h-t) := he ▸ peak_rise b g h t ht
    obtain ⟨_,leg'⟩ := leg
    obtain ⟨hr,red'⟩ := red
    obtain ⟨_,rise'⟩ := rise
    rw [hs] at leg' red' rise'
    have hv := (peak_rise_bound leg' red' rise' (by omega)).2
    simp only [visits,canonical_peak,hs] at maximal
    by_cases hg : g=0
    · subst g
      have hne : t≠0 := by
        intro hz
        exact hr ⟨(canonical_peak ..).mpr ⟨hp,rfl⟩,by change c=b+0+1+1; omega⟩
      simp only [hp,and_self,if_true] at maximal
      have ht1 : t=1 := by omega
      have v' : visits (peak (b+0) t (h-t)) cs = h-t := by omega
      have he' := ih (show 0<h-t by omega) leg' red' rise' v'
      obtain ⟨k,hk⟩ : ∃ k,h=k+2 := ⟨h-2,by omega⟩
      rw [he',he,hk,ht1]
      simp [fromPeak,saturated]
    · simp only [hg,and_false,if_false,zero_add] at maximal
      have ht0 : t=0 := by omega
      have v' : visits (peak (b+g) t (h-t)) cs = h-t := by omega
      have he' := ih (show 0<h-t by omega) leg' red' rise' v'
      rw [he',he,ht0]
      simp [fromPeak,hg]

def priorVisits (s : State) : List ℕ → ℕ
  | [] => 0
  | c::cs => (if canonical s then 1 else 0) + priorVisits (step s c) cs

theorem visits_append (s : State) (u v : List ℕ) :
    visits s (u++v)=priorVisits s u + visits (finish s u) v := by
  induction u generalizing s with
  | nil => simp [priorVisits,finish]
  | cons c u ih => simp [visits,priorVisits,finish,ih,Nat.add_assoc]

theorem first_visit {s : State} {cs : List ℕ} (h : 0<visits s cs) :
    ∃ u v, cs=u++v ∧ priorVisits s u=0 ∧ canonical (finish s u) := by
  induction cs generalizing s with
  | nil =>
    by_cases hc : canonical s
    · exact ⟨[],[],rfl,rfl,hc⟩
    · simp [visits,hc] at h
  | cons c cs ih =>
    by_cases hc : canonical s
    · exact ⟨[],c::cs,rfl,rfl,hc⟩
    · obtain ⟨u,v,he,hz,hcan⟩ := ih (s := step s c) (by simpa [visits,hc] using h)
      exact ⟨c::u,v,by simp [he],by simp [priorVisits,hc,hz],hcan⟩

theorem onlyRises_append (s : State) (u v : List ℕ) :
    onlyRises s (u++v) ↔ onlyRises s u ∧ onlyRises (finish s u) v := by
  induction u generalizing s with
  | nil => simp [onlyRises,finish]
  | cons c u ih => simp [onlyRises,finish,ih,and_assoc]

/-- The equality case of the one-run bound must first reach zero lower
holes and maximal upper allowance, then follow the explicit saturated run. -/
theorem tight_run {w l B e s f cs} (hist : History w l B e) (rep : Realizes w l B s f)
    (good : ¬Forbidden .first w) (leg : legalTrace s cs) (red : reduced s cs)
    (rise : onlyRises s cs) (he : visits s cs=e+1) :
    ∃ u, cs=u++saturated 0 (e+1) ∧ priorVisits s u=0 ∧ finish s u=peak 0 0 (e+1) := by
  obtain ⟨u,v,rfl,hz,can⟩ := first_visit (show 0<visits s cs by omega)
  obtain ⟨lu,lv⟩ := (legalTrace_append ..).mp leg
  obtain ⟨ru,rv⟩ := (reduced_append ..).mp red
  obtain ⟨au,av⟩ := (onlyRises_append ..).mp rise
  obtain ⟨w',l',B',f',hh,hr,hg,_⟩ := lift_trace hist rep good u lu
  rw [(expense_zero ..).mpr au,Nat.add_zero] at hh
  rw [visits_append,hz,zero_add] at he
  obtain ⟨hp,hstate⟩ := can
  let b := (finish s u).last-1
  let H := upper (finish s u)
  have eq : finish s u=peak b 0 H := hstate
  rw [eq] at lv rv av hr he
  have hu := canonical_budget hh hg hr
  have hmax := (peak_rise_bound lv rv av hp).2
  have bh : b=0 := by omega
  have hH : H=e+1 := by omega
  have ev := saturated_unique hp lv rv av (he.trans hH.symm)
  change v=saturated b H at ev
  rw [bh,hH] at ev eq
  exact ⟨u,by rw [ev],hz,eq⟩

end
end AscentAvoidance.FirstRank
