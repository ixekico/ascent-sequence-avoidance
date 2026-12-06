import AscentSeries.FirstMatrix
import Mathlib.Order.WellFounded

/-! Transitions at the two surviving record letters. Positions b and b+g+1
are the two used letters. The rightmost h positions have never been used. -/
namespace AscentAvoidance.FirstRank
open Finset
noncomputable section

private theorem state_ext {s t : State} (hw : s.width=t.width) (hl : s.last=t.last)
    (hu : s.used=t.used) (hp : s.pairs=t.pairs) : s=t := by
  cases s; cases t; simp_all

def peak (b g h : ℕ) : State :=
  let l := b+g+1
  ⟨l+1+h,l,{b,l},{b} ×ˢ ((range (l+1+h+1)).filter (fun j => l < j))⟩

theorem peak_eq_iff {b g h b' g' h' : ℕ} :
    peak b g h = peak b' g' h' ↔ b=b' ∧ g=g' ∧ h=h' := by
  constructor
  · intro he
    have hl := congrArg State.last he
    have hw := congrArg State.width he
    have hu := congrArg State.used he
    simp only [peak] at *
    have h₁ : b ∈ ({b',b'+g'+1} : Finset ℕ) := hu ▸ (by simp)
    have h₂ : b' ∈ ({b,b+g+1} : Finset ℕ) := hu.symm ▸ (by simp)
    simp only [mem_insert,mem_singleton] at h₁ h₂
    exact ⟨by omega,by omega,by omega⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem peak_keep (b g h t : ℕ) (ht : t < h) :
    keep (peak b g h) (b+g+2+t) = (range (b+g+2+h)).erase b := by
  ext i
  simp [keep,peak,Finset.mem_erase,Nat.add_assoc]
  omega

def jump (b i : ℕ) := if i < b then i else i+1

private theorem jump_inc (b : ℕ) : StrictMono (jump b) := by
  intro i j h
  simp only [jump]; split <;> split <;> omega

theorem embed_erase (b m : ℕ) (hb : b < m) :
    embed ((range m).erase b) m = jump b := by
  apply (embed_inc (erase_subset b (range m))).range_inj (jump_inc b) |>.mp
  ext j
  rw [Set.mem_range,Set.mem_range,embed_range]
  simp only [mem_erase,mem_range]
  constructor
  · intro h
    by_cases hj : j < b
    · exact ⟨j,by simp [jump,hj]⟩
    · exact ⟨j-1,by simp only [jump]; split <;> omega⟩
  · rintro ⟨i,rfl⟩
    simp only [jump]; split <;> omega

theorem peak_rise (b g h t : ℕ) (ht : t < h) :
    step (peak b g h) (b+g+2+t) = peak (b+g) t (h-t) := by
  let c := b+g+2+t
  let m := b+g+2+h
  have hb : b<m := by dsimp [m]; omega
  have hc : c<m := by dsimp [m,c]; omega
  have hr : (peak b g h).last < c := by dsimp [peak,c]; omega
  have hk : keep (peak b g h) c = (range m).erase b := peak_keep _ _ _ _ ht
  have hwidth : (peak b g h).width = m := rfl
  have hnew : newWidth (peak b g h) c = m := by
    rw [newWidth,hk,if_pos hr,card_erase_of_mem (mem_range.mpr hb),card_range]; omega
  have tbook : embed (keep (peak b g h) c) (peak b g h).width = jump b := by
    rw [hk,hwidth,embed_erase _ _ hb]
  have rc : rankOf (keep (peak b g h) c) c = c-1 := by
    have hmem : c ∈ keep (peak b g h) c := by
      rw [hk]; exact mem_erase.mpr ⟨by dsimp [c]; omega,mem_range.mpr hc⟩
    have hi := (rank_spec hmem (peak b g h).width).2
    rw [tbook] at hi
    dsimp only [jump] at hi
    split at hi <;> dsimp [c] at * <;> omega
  have hn : (peak (b+g) t (h-t)).width = m := by dsimp [peak,m]; omega
  change step (peak b g h) c = _
  apply state_ext <;> simp only [step,hnew,tbook,rc]
  · exact hn.symm
  · dsimp [peak,c]; omega
  · ext i
    simp only [peak,mem_filter,mem_range,mem_insert,mem_singleton,jump]
    dsimp [c,m] at *
    split <;> omega
  · ext p
    rcases p with ⟨i,j⟩
    simp only [peak,mem_filter,mem_range,mem_product,mem_insert,mem_singleton,jump]
    dsimp [c,m] at *
    split <;> split <;> omega

theorem canonical_loop (b h : ℕ) (hp : 0 < h) :
    step (peak b 0 h) (b+2) = peak b 0 h := by simpa using peak_rise b 0 h 0 hp

theorem peak_rise_changes {b g h t : ℕ} (ht : t < h) :
    step (peak b g h) (b+g+2+t) = peak b g h ↔ g=0 ∧ t=0 := by
  rw [peak_rise _ _ _ _ ht,peak_eq_iff]
  omega

theorem consecutive_tail {f : ℕ → ℕ} (inc : StrictMono f) {i p : ℕ} (hi : f i=p)
    (surj : ∀ z, p ≤ z → ∃ j, f j=z) (k : ℕ) : f (i+k) = p+k := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    obtain ⟨j,hj⟩ := surj (p+k+1) (by omega)
    have hh : f (i+k) < f j := by omega
    have hn : i+k+1 ≤ j := inc.lt_iff_lt.mp hh
    have hle := inc.monotone hn
    have hgt := inc (show i+k < i+k+1 by omega)
    change f (i+k+1) = _
    omega

def normalized (s : State) : Prop :=
  s.pairs ⊆ (range s.width) ×ˢ (range (s.width+1))

theorem normalized_step (s : State) (c : ℕ) : normalized (step s c) := filter_subset _ _

/-- When the old maximum p is immediately followed by a fresh record R,
the entire state is determined by the unused lower letters, gap and slack. -/
theorem after_record {u : List ℕ} {p R B s f} (hu : ∀ a ∈ u, a ≤ p) (hr : p < R)
    (rep : Realizes (u++[p,R]) R B s f) (norm : normalized s) :
    ∃ b, s = peak b (R-p-1) (B-R) := by
  let w := u++[p,R]
  have hR : R ≤ B := rep.bounded R (by simp)
  have wp (a : ℕ) (hp : a ∈ u++[p]) : a ≤ p := by
    rcases List.mem_append.mp hp with h | h
    · exact hu a h
    · exact (List.mem_singleton.mp h).le
  have livehigh (z : ℕ) (hz : p ≤ z) : ¬ Pending .first w z := by
    rw [show w=(u++[p])++[R] by simp [w,List.append_assoc]]
    rw [pending_update]
    rintro (⟨a,b,c,hab,hbc,he,hs⟩ | ⟨b,hzb,_,hs⟩)
    · have heq : z=a := by simpa [endings] using he
      have hlow := wp c (hs.subset (by simp))
      omega
    · have := wp b (hs.subset (by simp)); omega
  obtain ⟨b,hb⟩ := (rep.image p).mpr (livehigh p le_rfl)
  have ft := consecutive_tail rep.inc hb (fun z hz => (rep.image z).mpr (livehigh z hz))
  have hmax : f (b+(R-p)) = R := by rw [ft]; omega
  have hl : s.last = b+(R-p) := rep.inc.injective (rep.prev.trans hmax.symm)
  have hcap : f s.width = B+1 := by simpa using rep.tail 0
  have hw : s.width = b+(B+1-p) := rep.inc.injective (by rw [hcap,ft]; omega)
  have liveUsed (i : ℕ) (hi : f i ∈ w) : f i=p ∨ f i=R := by
    rcases List.mem_append.mp hi with mem | mem
    · have hle := hu _ mem
      by_cases he : f i=p
      · exact .inl he
      · have triple : [f i,p,R].Sublist w :=
          (List.singleton_sublist.mpr mem).append (.refl [p,R])
        exact ((rep.image _).mp ⟨i,rfl⟩ ⟨f i,p,R,by omega,hr,by simp [endings],triple⟩).elim
    · simpa using mem
  have test (i j : ℕ) : belowPair w (f i) (f j) ↔ f i=p ∧ R < f j := by
    constructor
    · rintro ⟨v,hv,hj,hsub⟩
      have hm := liveUsed i (hsub.subset (by simp))
      have hmem : v ∈ w := hsub.subset (by simp)
      change v ∈ u++[p,R] at hmem
      rcases List.mem_append.mp hmem with hlow | htop
      · have := hu _ hlow; omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at htop; omega
    · rintro ⟨hi,hj⟩
      exact ⟨R,by omega,hj,hi ▸ List.sublist_append_right u [p,R]⟩
  refine ⟨b,state_ext ?_ ?_ ?_ ?_⟩
  · dsimp [peak]; omega
  · dsimp [peak]; omega
  · ext i
    rw [rep.used]
    simp only [peak,mem_insert,mem_singleton]
    have ei : f i=p ↔ i=b := hb ▸ rep.inc.injective.eq_iff
    have er : f i=R ↔ i=s.last := rep.prev ▸ rep.inc.injective.eq_iff
    constructor
    · intro hm; rcases liveUsed _ hm with hp | htop
      · exact .inl (ei.mp hp)
      · exact .inr (by have := er.mp htop; omega)
    · rintro (rfl | he)
      · simp [hb]
      · have hi : i=s.last := by omega
        simp [hi,rep.prev]
  · ext ij
    obtain ⟨i,j⟩ := ij
    simp only [peak,mem_product,mem_singleton,mem_filter,mem_range]
    by_cases hj : j ≤ s.width
    · have eq := rep.pairs i j
      rw [min_eq_left hj,test] at eq
      rw [eq]
      have e₁ : f i=p ↔ i=b := hb ▸ rep.inc.injective.eq_iff
      have e₂ : R < f j ↔ s.last < j := rep.prev ▸ rep.inc.lt_iff_lt
      rw [e₁,e₂]
      omega
    · have no : (i,j) ∉ s.pairs := by
        intro hp
        have hj' : j < s.width+1 := mem_range.mp (mem_product.mp (norm hp)).2
        omega
      constructor
      · exact fun h => (no h).elim
      · rintro ⟨_,hj',_⟩
        omega

end
end AscentAvoidance.FirstRank
