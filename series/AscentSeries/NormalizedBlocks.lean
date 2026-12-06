import AscentSeries.RecordCut
namespace AscentAvoidance.Records
open Finset Blocks Growth FirstRank
noncomputable section

theorem bad_strip (w : List ℕ) : Bad w ↔ Obstruction (strip w) := by
  constructor
  · rintro ⟨a,b,ha,hab,hs⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
    exact ⟨i,j,by omega,(raise_sublist _ _).mp hs⟩
  · rintro ⟨i,j,h,hs⟩
    exact ⟨i+1,j+1,by omega,by omega,(raise_sublist _ _).mpr hs⟩

@[simp] theorem strip_expand (ps : List (ℕ × ℕ)) : strip (expand ps)=ps.map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨a,k⟩; simp [expand,strip,ih]

@[simp] theorem count_expand (ps : List (ℕ × ℕ)) :
    (expand ps).count 0=(ps.map Prod.snd).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨a,k⟩; simp [expand,List.count_cons,ih]

theorem strip_length (w : List ℕ) : (strip w).length + w.count 0 = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [strip,List.count_cons] at * <;> omega

private theorem zip_eq {α β : Type} (ps : List (α × β)) :
    (ps.map Prod.fst).zip (ps.map Prod.snd) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

theorem zip_proj (u v : List ℕ) (hl : u.length=v.length) :
    (u.zip v).map Prod.fst=u ∧ (u.zip v).map Prod.snd=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      obtain ⟨h₁,h₂⟩ := ih v (by simpa using hl)
      simp [h₁,h₂]

def atoms (j p z : ℕ) : Finset (List ℕ) :=
  ((blockWords j p).toFinset ×ˢ (vectors p z).toFinset).image
    (fun pair => decorated pair.1 pair.2)

theorem atom_spec (j p z : ℕ) (w : List ℕ) :
    w∈atoms j p z ↔ w.head?=some (j+1) ∧ strip w∈blockWords j p ∧ w.count 0=z := by
  constructor
  · intro hw
    obtain ⟨⟨u,d⟩,hm,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hd⟩ := mem_product.mp hm
    have hu' := List.mem_toFinset.mp hu
    obtain ⟨hl,hb⟩ := (blockWords_spec ..).mp hu'
    obtain ⟨len,sum⟩ := (mem_vectors ..).mp (List.mem_toFinset.mp hd)
    obtain ⟨e₁,e₂⟩ := zip_proj u d (hl.trans len.symm)
    refine ⟨?_,by simpa [decorated,e₁] using hu',by simpa [decorated,e₂] using sum⟩
    cases u with
    | nil => have := hb.1; simp at this
    | cons a u =>
      have he : a=j := by simpa using hb.1
      cases d with
      | nil => simp at len; simp_all
      | cons k d => simp [decorated,expand,he]
  · rintro ⟨head,hu,hz⟩
    obtain ⟨s,ps,hs⟩ : ∃ k ps, separate w = (k,ps) := ⟨_,_,rfl⟩
    have h0 : s=0 := by
      cases w with
      | nil => simp at head
      | cons a w =>
        have e : a=j+1 := by simpa using head
        subst a
        simp [separate] at hs; exact hs.1.symm
    subst s
    have he := expand_separate w
    rw [hs] at he
    simp only [List.replicate_zero,List.nil_append] at he
    have eqw : expand ps=w := he
    have hm : ps.map Prod.fst∈blockWords j p := by simpa [← eqw] using hu
    have hl := ((blockWords_spec ..).mp hm).1
    have hvec := (mem_vectors p z (ps.map Prod.snd)).mpr ⟨by simpa using hl,by simpa [← eqw] using hz⟩
    exact mem_image.mpr ⟨(ps.map Prod.fst,ps.map Prod.snd),mem_product.mpr
      ⟨List.mem_toFinset.mpr hm,List.mem_toFinset.mpr hvec⟩,by simpa [decorated,zip_eq] using eqw⟩

theorem atom_iff (j p z : ℕ) (w : List ℕ) :
    w∈atoms j p z ↔ w.length=p+z ∧ w.head?=some (j+1) ∧ (∀ a∈w,a≤j+1) ∧
      (∀ a,0<a → a≤j+1 → a∈w) ∧ ¬Bad w ∧ w.count 0=z := by
  rw [atom_spec]
  have hlen := strip_length w
  constructor
  · rintro ⟨head,hm,hz⟩
    obtain ⟨hl,_,hu,hs,hg⟩ := (blockWords_spec ..).mp hm
    refine ⟨by omega,head,?_,?_,fun h => hg ((bad_strip _).mp h),hz⟩
    · intro a ha; cases a with
      | zero => omega
      | succ a => have := hu _ ((mem_strip a _).mpr ha); omega
    · intro a h₀ h₁
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
      exact (mem_strip a _).mp (hs _ (by omega))
  · rintro ⟨hl,head,hu,hs,hg,hz⟩
    refine ⟨head,(blockWords_spec ..).mpr ⟨by omega,?_,?_,?_,fun h => hg ((bad_strip _).mpr h)⟩,hz⟩
    · cases w with
      | nil => simp at head
      | cons a w => have he : a=j+1 := by simpa using head
                    simp [he,strip]
    · intro a ha; have := hu _ ((mem_strip a _).mp ha); omega
    · intro a ha; exact (mem_strip a _).mpr (hs _ (by omega) (by omega))

theorem count_zero_map {F : ℕ→ℕ} (inc : StrictMono F) (hf : F 0=0) (w : List ℕ) :
    (w.map F).count 0=w.count 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he : F a=0 ↔ a=0 := by
      constructor
      · exact fun h => inc.injective (h.trans hf.symm)
      · rintro rfl; exact hf
    by_cases h : a=0
    · simp [h,hf,ih]
    · have h' : F a≠0 := fun e => h (he.mp e)
      simp [List.count_cons,h,h',ih]

theorem asc_map {F : ℕ→ℕ} (inc : StrictMono F) (w : List ℕ) :
    asc (w.map F)=asc w := by cases w with
  | nil => rfl
  | cons a w => exact rises_map inc a w

def letters (b j : ℕ) := (Icc 1 b).powersetCard j

theorem letters_card (b j : ℕ) : (letters b j).card=b.choose j := by
  simp [letters,Finset.card_powersetCard,Nat.card_Icc]

theorem head_relabel {b j p z : ℕ} {A : Finset ℕ} (Aok : A∈letters b j) (w : List ℕ) :
    w ∈ (atoms j p z).image (List.map (positiveBook A (b+1))) ↔
      w ∈ heads true b (p+z) ∧ w.count 0=z ∧ (positives w)=insert (b+1) A := by
  classical
  obtain ⟨As,Ac⟩ := mem_powersetCard.mp Aok
  let F := positiveBook A (b+1)
  have inc : StrictMono F := positiveBook_inc (by omega) (fun a ha =>
    ⟨(mem_Icc.mp (As ha)).1,by have := (mem_Icc.mp (As ha)).2; omega⟩)
  have top : F (j+1)=b+1 := by simpa [Ac] using book_tail A (b+1) 0
  have rangeLow (i : ℕ) (hi : 0 < i) (hj : i≤j) : F i∈A := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hlt : i<A.card := by omega
    simp [F,positiveBook,lift,embed,hlt]
  have fromLow (a : ℕ) (ha : a∈A) : ∃ i, 0 < i ∧ i≤j ∧ F i=a := by
    have hr := rank_spec ha (b+1)
    exact ⟨rankOf A a+1,by omega,by omega,hr.2⟩
  constructor
  · rintro hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨len,head,mx,use,good,hz⟩ := (atom_iff ..).mp hv
    have hit : (v.map F).head?=some (b+1) := by simp [List.head?_map,head,top]
    refine ⟨(mem_heads ..).mpr ⟨⟨by simpa using len,?_⟩,hit,Or.inl rfl,
        fun h => good ((bad_map inc rfl _).mp h)⟩,by rwa [count_zero_map inc rfl],?_⟩
    · intro a ha; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact (inc.monotone (mx i hi)).trans_eq top
    · ext a
      simp only [positives,mem_erase,List.mem_toFinset,List.mem_map,mem_insert]
      constructor
      · rintro ⟨hn,i,hi,rfl⟩
        by_cases h : i=j+1
        · exact .inl (h ▸ top)
        · exact .inr (rangeLow i (Nat.pos_of_ne_zero (fun e => hn (show F i=0 by rw [e]; rfl))) (by have := mx i hi; omega))
      · rintro (rfl | h)
        · exact ⟨by omega,j+1,use _ (by omega) le_rfl,top⟩
        · obtain ⟨i,hp,hj,hi⟩ := fromLow a h
          exact ⟨by have := (mem_Icc.mp (As h)).1; omega,i,use _ hp (by omega),hi⟩
  · rintro ⟨hw,hz,supp⟩
    obtain ⟨⟨len,mx⟩,head,_,good⟩ := (mem_heads ..).mp hw
    have existsCode (a : ℕ) (ha : a∈w) : ∃ i,F i=a := by
      by_cases he : a=0
      · exact ⟨0,he.symm⟩
      have hm : a∈positives w := mem_erase.mpr ⟨he,List.mem_toFinset.mpr ha⟩
      rw [supp,mem_insert] at hm
      rcases hm with rfl | low
      · exact ⟨j+1,top⟩
      · obtain ⟨i,_,_,e⟩ := fromLow a low; exact ⟨i,e⟩
    obtain ⟨v,rfl⟩ := inverse_word F w existsCode
    apply mem_image.mpr
    refine ⟨v,(atom_iff ..).mpr ⟨by simpa using len,?_,?_,?_,fun h => good ((bad_map inc rfl _).mpr h),
      by simpa [count_zero_map inc rfl] using hz⟩,rfl⟩
    · cases v with
      | nil => simp at head
      | cons i v =>
        have eq : F i=b+1 := by simpa using head
        simp [inc.injective (eq.trans top.symm)]
    · intro i hi
      exact inc.le_iff_le.mp (show F i≤F (j+1) by rw [top]; exact mx _ (List.mem_map_of_mem hi))
    · intro i hp hi
      have hm : F i∈insert (b+1) A := by
        by_cases e : i=j+1
        · exact mem_insert.mpr (.inl (e ▸ top))
        · exact mem_insert.mpr (.inr (rangeLow i hp (by omega)))
      rw [← supp] at hm
      obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_erase.mp hm).2)
      exact inc.injective he ▸ hr

end
end AscentAvoidance.Records
