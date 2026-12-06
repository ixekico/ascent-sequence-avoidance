import AscentSeries.TraceBounds
import AscentSeries.GrowthWords
namespace AscentAvoidance.FirstRank
open Finset Growth
noncomputable section

def decode (s : State) (f : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | c::cs => f c :: decode (step s c) (nextBook s c f) cs

def finalBook (s : State) (f : ℕ → ℕ) : List ℕ → (ℕ → ℕ)
  | [] => f
  | c::cs => finalBook (step s c) (nextBook s c f) cs

theorem decode_append (s : State) (f : ℕ → ℕ) (u v : List ℕ) :
    decode s f (u++v) = decode s f u ++ decode (finish s u) (finalBook s f u) v := by
  induction u generalizing s f with
  | nil => rfl
  | cons c u ih => simp [decode,finish,finalBook,ih]

@[simp] theorem decode_length (s : State) (f : ℕ → ℕ) (cs : List ℕ) :
    (decode s f cs).length = cs.length := by
  induction cs generalizing s f with
  | nil => rfl
  | cons c cs ih => simp [decode,ih]

theorem decode_inj (s : State) {f : ℕ → ℕ} (hf : StrictMono f) :
    Function.Injective (decode s f) := by
  intro u
  induction u generalizing s f with
  | nil => intro v he; cases v <;> simp_all [decode]
  | cons c u ih =>
    intro v he
    cases v with
    | nil => simp [decode] at he
    | cons t v =>
      obtain ⟨hc,ht⟩ := List.cons.inj he
      have e := hf.injective hc
      subst t
      exact congrArg (c :: ·) (ih _ (hf.comp (embed_inc (filter_subset _ _))) ht)

theorem trace_realizes {w l B s f} (rep : Realizes w l B s f)
    {cs : List ℕ} (leg : legalTrace s cs) :
    let v := decode s f cs
    Realizes (w++v) (finalLetter l v) (B+rises l v) (finish s cs) (finalBook s f cs) ∧
    expense s cs=nonrises l v := by
  induction cs generalizing w l B s f with
  | nil => simpa [decode,finalLetter,rises,finish,finalBook,expense,nonrises] using rep
  | cons c cs ih =>
    obtain ⟨hr,he⟩ := ih (advance rep c leg.1) leg.2
    have hlt : l < f c ↔ s.last<c := rep.prev ▸ rep.inc.lt_iff_lt
    refine ⟨?_,?_⟩
    · simpa [decode,finalLetter,rises,finish,finalBook,nextBound,hlt,Nat.add_assoc] using hr
    · simp only [expense,decode,nonrises,cost,hlt,he]

theorem normalized_finish {s : State} (hs : normalized s) (cs : List ℕ) :
    normalized (finish s cs) := by
  induction cs generalizing s with
  | nil => exact hs
  | cons c cs ih => exact ih (normalized_step _ _)

theorem realizes_unique {w l B s t f g} (hr : Realizes w l B s f) (hr' : Realizes w l B t g)
    (hs : normalized s) (ht : normalized t) : s=t ∧ f=g := by
  have e : f=g := hr.inc.range_inj hr'.inc |>.mp (by ext z; exact (hr.image _).trans (hr'.image _).symm)
  subst g
  have hw := hr.width_eq.trans hr'.width_eq.symm
  have hl := hr.inc.injective (hr.prev.trans hr'.prev.symm)
  have hu : s.used=t.used := by ext i; exact (hr.used i).trans (hr'.used i).symm
  have hp : s.pairs=t.pairs := by
    ext ⟨i,j⟩
    by_cases h : j≤s.width
    · simpa only [← hw,min_eq_left h] using (hr.pairs i j).trans (hr'.pairs i j).symm
    · have hno : (i,j)∉s.pairs := fun h' => h (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp (hs h')).2))
      have hno' : (i,j)∉t.pairs := fun h' => h (hw ▸ Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp (ht h')).2))
      simp [hno,hno']
  exact ⟨by cases s; cases t; simp_all,rfl⟩

theorem missing_available {w l B s f} (rep : Realizes w l B s f) (z : ℕ) (hz : z∉w) :
    ∃ i, f i=z := by
  apply (rep.image _).mpr
  rintro ⟨a,b,c,_,_,he,h⟩
  have hza : z=a := by simpa [endings] using he
  exact hz (hza.symm ▸ h.subset (List.mem_cons_self ..))

theorem unused_identity {w l B s f} (rep : Realizes w l B s f) :
    ((range s.width) \ s.used).card + w.toFinset.card = B+1 := by
  let a := (range s.width) \ s.used
  have eq : a.image f = range (B+1) \ w.toFinset := by
    ext z
    rw [mem_image,mem_sdiff,mem_range,List.mem_toFinset]
    constructor
    · rintro ⟨i,hm,rfl⟩
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hm
      exact ⟨Nat.lt_succ_iff.mpr ((rep.atMost _).mpr (mem_range.mp hi)),fun h => hn ((rep.used _).mpr h)⟩
    · rintro ⟨hz,hn⟩
      obtain ⟨i,rfl⟩ := missing_available rep z hn
      exact ⟨i,mem_sdiff.mpr ⟨mem_range.mpr ((rep.atMost _).mp (Nat.lt_succ_iff.mp hz)),
        fun h => hn ((rep.used _).mp h)⟩,rfl⟩
  have he := congrArg Finset.card eq
  rw [card_image_of_injective _ rep.inc.injective] at he
  have sub : w.toFinset ⊆ range (B+1) := fun z hz => mem_range.mpr (Nat.lt_succ_iff.mpr
    (rep.bounded z (List.mem_toFinset.mp hz)))
  change a.card + _ = _
  rw [he,card_sdiff_add_card_eq_card sub,card_range]

theorem peak_top {w B b g h f} (rep : Realizes w (f (b+g+1)) B (peak b g h) f) :
    ∀ z∈w, z ≤ f (b+g+1) := by
  intro z hz
  let M := w.toFinset.max' ⟨z,List.mem_toFinset.mpr hz⟩
  have hm : M∈w := List.mem_toFinset.mp (max'_mem _ _)
  have hmax (a : ℕ) (ha : a∈w) : a≤M := le_max' _ _ (List.mem_toFinset.mpr ha)
  have hnot : ¬ Pending .first w M := by
    rintro ⟨a,y,t,hay,hyt,he,hs⟩
    have hMa : M=a := by simpa [endings] using he
    have hb := hmax t (hs.subset (by simp))
    omega
  obtain ⟨i,hi⟩ := (rep.image _).mpr hnot
  have hused := (rep.used i).mpr (hi ▸ hm)
  simp [peak] at hused
  have hle : i≤b+g+1 := by omega
  exact (hmax z hz).trans (hi ▸ rep.inc.monotone hle)

theorem art_rep (b : ℕ) : Realizes [b,b+1] (b+1) (b+2) (peak b 0 1) id := by
  refine ⟨strictMono_id,?_,?_,?_,rfl,?_,?_,?_⟩
  · intro z
    simp only [id_eq,exists_eq, true_iff]
    rintro ⟨a,y,t,_,_,_,h⟩
    have := h.length_le; simp at this
  · intro k; rfl
  · dsimp [peak]; omega
  · intro z hz; simp at hz; omega
  · intro i; simp [peak]
  · intro i j
    have he : belowPair [b,b+1] i j ↔ i=b ∧ b+1<j := by
      constructor
      · rintro ⟨a,ha,hj,hs⟩
        have h₁ := hs.subset (by simp : i∈[i,a])
        have h₂ := hs.subset (by simp : a∈[i,a])
        simp at h₁ h₂; omega
      · rintro ⟨rfl,hj⟩; exact ⟨_,by omega,hj,.refl _⟩
    simp [peak,he]; omega

theorem initial_rise : step initial 1=peak 0 0 1 := by
  have h := advance initial_realizes 1 (by decide)
  have hn : normalized (peak 0 0 1) := by
    rintro ⟨i,j⟩ hp
    simp [peak] at hp ⊢
    omega
  exact (realizes_unique h (art_rep 0) (normalized_step ..) hn).1

end
end AscentAvoidance.FirstRank
