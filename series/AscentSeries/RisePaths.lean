import AscentSeries.Peaks

namespace AscentAvoidance.FirstRank
open Finset
noncomputable section

def upper (s : State) := s.width-1-s.last
def canonical (s : State) : Prop := 0 < upper s ∧ s=peak (s.last-1) 0 (upper s)
instance (s : State) : Decidable (canonical s) := inferInstanceAs (Decidable (_ ∧ _ = _))

@[simp] theorem upper_peak (b g h : ℕ) : upper (peak b g h) = h := by
  dsimp [upper,peak]; omega

@[simp] theorem canonical_peak (b g h : ℕ) : canonical (peak b g h) ↔ 0 < h ∧ g=0 := by
  unfold canonical; rw [upper_peak,peak_eq_iff]; dsimp [peak]; omega

def erased (s : State) (c : ℕ) := canonical s ∧ c=s.last+1
instance (s : State) (c : ℕ) : Decidable (erased s c) := inferInstanceAs (Decidable (_ ∧ _ = _))

theorem erased_loop {s : State} {c : ℕ} (h : erased s c) :
    c < s.width ∧ s.last < c ∧ step s c=s := by
  obtain ⟨⟨hh,hs⟩,hc⟩ := h
  let b := s.last-1
  let H := upper s
  have e : s=peak b 0 H := hs
  have ch : c=b+2 := by rw [hc,e]; rfl
  rw [e,ch]
  exact ⟨by dsimp [peak]; omega,by dsimp [peak]; omega,canonical_loop b H hh⟩

def finish (s : State) : List ℕ → State
  | [] => s
  | c::cs => finish (step s c) cs

def legalTrace (s : State) : List ℕ → Prop
  | [] => True
  | c::cs => c<s.width ∧ legalTrace (step s c) cs

def reduced (s : State) : List ℕ → Prop
  | [] => True
  | c::cs => ¬erased s c ∧ reduced (step s c) cs

def onlyRises (s : State) : List ℕ → Prop
  | [] => True
  | c::cs => s.last<c ∧ onlyRises (step s c) cs

def expense (s : State) : List ℕ → ℕ
  | [] => 0
  | c::cs => cost s.last c + expense (step s c) cs

def visits (s : State) : List ℕ → ℕ
  | [] => if canonical s then 1 else 0
  | c::cs => (if canonical s then 1 else 0) + visits (step s c) cs

theorem peak_rise_bound {b g h : ℕ} {cs : List ℕ} (leg : legalTrace (peak b g h) cs)
    (red : reduced (peak b g h) cs) (rise : onlyRises (peak b g h) cs) (hh : 0<h) :
    cs.length ≤ 2*h+(if g=0 then 0 else 1) ∧ visits (peak b g h) cs ≤ h := by
  induction cs generalizing b g h with
  | nil => simp [visits,canonical_peak]; split <;> omega
  | cons c cs ih =>
    obtain ⟨hc,leg⟩ := leg
    obtain ⟨nr,red⟩ := red
    obtain ⟨hr,rise⟩ := rise
    change b+g+1 < c at hr
    change c < b+g+1+1+h at hc
    let t := c-(b+g+2)
    have ht : t<h := by dsimp [t]; omega
    have eq : c=b+g+2+t := by dsimp [t]; omega
    have hs : step (peak b g h) c = peak (b+g) t (h-t) := eq ▸ peak_rise b g h t ht
    rw [hs] at leg red rise
    obtain ⟨h₁,h₂⟩ := ih leg red rise (by omega)
    simp only [List.length_cons,visits,canonical_peak,hs]
    have hn : g=0 → 0<t := by
      intro hg
      apply Nat.pos_of_ne_zero
      intro hz
      apply nr
      exact ⟨(canonical_peak ..).mpr ⟨hh,hg⟩,by change c=b+g+1+1; omega⟩
    split <;> split <;> split at h₁ <;> omega

theorem History.last_decomp {w l B e} (h : History w l B e) : ∃ u, w=u++[l] := by
  cases h with
  | start => exact ⟨[],rfl⟩
  | snoc h z hz => exact ⟨_,rfl⟩

/-- From a prefix ending at its historical maximum, a strict rise enters
one of the explicit two-record states. -/
theorem from_maximum {w l B e s f c} (hist : History w l B e)
    (rep : Realizes w l B s f) (maximal : ∀ z ∈ w, z ≤ l) (hc : c<s.width) (hr : s.last<c) :
    ∃ b, step s c = peak b (f c-l-1) (B+1-f c) := by
  obtain ⟨u,rfl⟩ := hist.last_decomp
  have hlt : l < f c := rep.prev ▸ rep.inc hr
  have hs := advance rep c hc
  rw [show nextBound l B (f c)=B+1 by simp [nextBound,hlt],List.append_assoc] at hs
  exact after_record (fun z hz => maximal z (List.mem_append_left _ hz)) hlt hs (normalized_step ..)

private theorem top_length {w l B e s f} (hist : History w l B e) (rep : Realizes w l B s f)
    (maximal : ∀ z ∈ w, z ≤ l) {cs : List ℕ} (leg : legalTrace s cs)
    (red : reduced s cs) (rise : onlyRises s cs) :
    cs.length ≤ 2*(B-l)+2 := by
  cases cs with
  | nil => simp
  | cons c cs =>
    have hlt : l < f c := rep.prev ▸ rep.inc rise.1
    obtain ⟨b,he⟩ := from_maximum hist rep maximal leg.1 rise.1
    have hB := (rep.atMost c).mpr leg.1
    have hl := leg.2
    have hr := red.2
    have hR := rise.2
    rw [he] at hl hr hR
    have h := (peak_rise_bound hl hr hR (by omega)).1
    simp only [List.length_cons]; split at h <;> omega

theorem pure_length {w l B e s f} (hist : History w l B e) (rep : Realizes w l B s f)
    {cs : List ℕ} (leg : legalTrace s cs) (red : reduced s cs) (rise : onlyRises s cs) :
    cs.length ≤ 3*B+2 := by
  have go (cs : List ℕ) {w l B e s f} (hist : History w l B e)
      (rep : Realizes w l B s f) (M : ℕ) (hm : ∀ z ∈ w, z ≤ M)
      (leg : legalTrace s cs) (red : reduced s cs) (rise : onlyRises s cs) :
      cs.length ≤ (M-l)+2*(B-l)+2 := by
    induction cs generalizing w l B e s f M with
    | nil => simp
    | cons c cs ih =>
      by_cases h : M≤l
      · have h₁ := top_length hist rep (fun z hz => le_trans (hm z hz) h) leg red rise
        omega
      · have hlt : l<f c := rep.prev ▸ rep.inc rise.1
        have hB := (rep.atMost c).mpr leg.1
        have hM : ∀ z ∈ w++[f c], z ≤ max M (f c) := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact le_trans (hm z hz) (le_max_left ..)
          · exact (List.mem_singleton.mp hz) ▸ le_max_right ..
        have hx := ih (hist.snoc _ hB) (advance rep c leg.1) (max M (f c)) hM leg.2 red.2 rise.2
        simp only [nextBound,if_pos hlt] at hx
        simp only [List.length_cons]; omega
  have h := go cs hist rep B rep.bounded leg red rise
  omega

theorem canonical_budget {w l B e b h f} (hist : History w l B e) (good : ¬ Forbidden .first w)
    (rep : Realizes w l B (peak b 0 h) f) : b+h ≤ e+1 := by
  classical
  let s := peak b 0 h
  let lpool := (range s.width) \ s.used
  have hu : lpool.card = b+h := by
    have hm : s.used ⊆ range s.width := by
      intro z hz; simp [s,peak] at hz ⊢; omega
    rw [show lpool = range s.width \ s.used from rfl,card_sdiff hm,card_range]
    simp [s,peak]; omega
  obtain ⟨hlen,hb,xs,rfl,hd,_⟩ := hist.facts
  have hsub : (0::xs).toFinset ⊆ range (B+1) := by
    intro z hz; exact mem_range.mpr (by have := hb z (List.mem_toFinset.mp hz); omega)
  have hs : lpool.image f ⊆ range (B+1) \ (0::xs).toFinset := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hir,hnot⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_range.mpr (by have := (rep.atMost i).mpr (mem_range.mp hir); omega),
      fun hm => hnot ((rep.used i).mpr (List.mem_toFinset.mp hm))⟩
  have hc := card_le_card hs
  rw [card_image_of_injective _ rep.inc.injective,hu,card_sdiff hsub,card_range] at hc
  have := distinct_add_repeats (0::xs)
  have := repeats_le_twice_nonrises 0 xs good
  omega

end
end AscentAvoidance.FirstRank
