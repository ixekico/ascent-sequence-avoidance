import AscentSeries.Meta
import Mathlib.Data.Nat.Sqrt
namespace AscentAvoidance.Growth
open Finset FirstRank
noncomputable section

def tagSet : Finset Tag := {.zero,.fresh,.back,.old}
@[simp] theorem tag_mem (a : Tag) : a∈tagSet := by cases a <;> simp [tagSet]
@[simp] theorem tag_card : tagSet.card = 4 := by decide

theorem rows_length (p : List ℕ) (rs : List (List ℕ)) : (rows p rs).length=rs.length := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih => simp [rows,ih]

theorem total_refs (p : List ℕ) (rs : List (List ℕ)) :
    ((rows p rs).flatMap refs).length + (numbered (extSets (rows p rs))).card ≤
      oldSteps (pastSet p) rs.flatten := by
  rw [numbered_card]
  induction rs generalizing p with
  | nil => simp [rows,extSets,oldSteps]
  | cons a rs ih =>
    let t := readRow (pastSet p) [] a
    have hrow := (row_stats (pastSet p) [] a (zero_past _)).2.2.2.2.1
    have nd : (external t).Nodup := (external_info ..).2.1
    have he : (external t).toFinset.card = (external t).length := List.toFinset_card_of_nodup nd
    have htail := ih (p++a)
    simp only [past_append] at htail
    simp only [List.toFinset_nil,union_empty] at hrow
    change (refs t ++ (rows (p++a) rs).flatMap refs).length +
      ((external t).toFinset.card + ((extSets (rows (p++a) rs)).map Finset.card).sum) ≤ _
    rw [List.flatten_cons,old_append,List.length_append,he]
    change (refs t).length + (external t).length ≤ _ at hrow
    omega

theorem row_limits (p : List ℕ) {rs : List (List ℕ)} {B N : ℕ}
    (h : ∀ r∈rs, r.length≤B ∧ ∀ z∈r,z<N) :
    ∀ t∈rows p rs, (tags t).length ≤ B ∧ (∀ i∈refs t, i<B) ∧
      (external t).length≤B ∧ (external t).toFinset ⊆ range N := by
  induction rs generalizing p with
  | nil => simp [rows]
  | cons r rs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have hr := h r (by simp)
      have st := row_stats (pastSet p) [] r (zero_past p)
      have es := (external_info (pastSet p) [] r).1
      refine ⟨st.1 ▸ hr.1,?_,es.length_le.trans hr.1,?_⟩
      · intro i hi
        have hh := st.2.2.2.2.2 i hi
        simp only [List.length_nil,zero_add] at hh; omega
      · intro z hz
        exact mem_range.mpr (hr.2 z (es.subset (List.mem_toFinset.mp hz)))
    · exact ih (p++r) (fun a ha => h a (List.mem_cons_of_mem _ ha)) t ht

abbrev Pack := (List (List Tag) × List ℕ) × (Finset (ℕ × ℕ) × (List (List Bool) × Finset ℕ))

def pack (B W : ℕ) (xs : List ℕ) : Pack :=
  let t := rows [] (divide B B xs)
  ((t.map tags,t.flatMap refs),(numbered (extSets t),
    (extBits t,shapeSet (keys W {0} 0 0 xs))))

def menu (N B v k : ℕ) : Finset Pack :=
  ((shortLists (shortLists tagSet B) B) ×ˢ (shortLists (range B) (v-k))) ×ˢ
  ((((range B) ×ˢ (range N)).powersetCard k) ×ˢ
   ((shortLists (shortLists (univ : Finset Bool) (2*B+1)) B) ×ˢ
    ((range ((v+2)^2+(N-v))).powersetCard (N-v))))

theorem pack_inj {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    {B v : ℕ} {a b : List ℕ} (hA : a.length ≤ B*B) (hB : b.length≤B*B)
    (ha : LegalFrom 0 1 a) (hb : LegalFrom 0 1 b)
    (ga : ¬ Forbidden mode (0::a)) (gb : ¬ Forbidden mode (0::b))
    (va : 1+oldSteps {0} a=v) (vb : 1+oldSteps {0} b=v)
    (eq : pack B (v+2) a=pack B (v+2) b) : a=b := by
  let ar := divide B B a
  let br := divide B B b
  have ea : ar.flatten=a := (divide_spec B B a hA).2.1
  have eb : br.flatten=b := (divide_spec B B b hB).2.1
  obtain ⟨⟨tg,ref⟩,set,bit,key⟩ := Prod.mk.inj eq |>.imp Prod.mk.inj
    (fun e => (Prod.mk.inj e).imp id (fun z => Prod.mk.inj z))
  have aa := all_ext hm [] ar (by simpa [ea] using ga)
  have bb := all_ext hm [] br (by simpa [eb] using gb)
  have er := ext_recover aa bb bit set
  have et := same_rows tg ref er
  have kait := word_keys a ha
  have kbit := word_keys b hb
  dsimp only at kait kbit
  rw [va] at kait
  rw [vb] at kbit
  have ek := shape_recover kait.2.1 kbit.2.1 key
  have flat := recover_flatten (p := []) (W := v+2) (l := 0) (e := 0) (rs := ar) (ts := br)
    (by simpa [ea,pastSet] using kait.1) (by simpa [eb,pastSet] using kbit.1) et
    (by simpa [ea,eb,pastSet] using ek)
  simpa [ea,eb] using flat

theorem legal_digit_bound (l B : ℕ) (xs : List ℕ) (h : LegalFrom l B xs) :
    ∀ z∈xs, z < B+xs.length := by
  induction xs generalizing l B with
  | nil => simp
  | cons a xs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · have := h.1; simp only [List.length_cons]; omega
    · have := ih _ _ h.2 z hz
      simp only [nextBound,List.length_cons] at *; split at this <;> omega

theorem pack_mem {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (B : ℕ) (xs : List ℕ) (len : xs.length≤B*B) (legal : LegalFrom 0 1 xs)
    (good : ¬ Forbidden mode (0::xs)) :
    let N := xs.length+1
    let v := 1+oldSteps {0} xs
    let c := pack B (v+2) xs
    c ∈ menu N B v c.2.1.card ∧ c.2.1.card ≤ v ∧ v≤N := by
  let rs := divide B B xs
  let t := rows [] rs
  let W := (1+oldSteps {0} xs)+2
  obtain ⟨lr,flat,small⟩ := divide_spec B B xs len
  have bf : rs.flatten=xs := flat
  have lt : t.length=B := (rows_length ..).trans lr
  have hh := row_limits [] (rs := rs) (N := xs.length+1) (B := B) (by
    intro r hr
    refine ⟨small r hr,?_⟩
    intro z hz
    have h : z∈rs.flatten := List.mem_flatten.mpr ⟨r,hr,hz⟩
    have := legal_digit_bound 0 1 xs legal z (bf ▸ h); omega)
  have goodExt := all_ext hm [] rs (by simpa [bf] using good)
  have href := total_refs [] rs
  change (t.flatMap refs).length + (numbered (extSets t)).card ≤ _ at href
  simp only [bf,pastSet,List.toFinset_nil,insert_empty_eq] at href
  have keysInfo := word_keys xs legal
  have keysLen := keys_length W {0} 0 0 xs
  have keySize : (keys W {0} 0 0 xs).length = xs.length+1-(1+oldSteps {0} xs) := by omega
  refine ⟨?_,by change (numbered (extSets t)).card ≤ 1+oldSteps {0} xs; omega,by omega⟩
  change ((t.map tags,t.flatMap refs),(numbered (extSets t),
    (extBits t,shapeSet (keys W {0} 0 0 xs)))) ∈
    menu (xs.length+1) B (1+oldSteps {0} xs) (numbered (extSets t)).card
  simp only [menu,mem_product]
  refine ⟨⟨(short_mem ..).mpr ⟨by simpa using lt.le,?_⟩,
    (short_mem ..).mpr ⟨by omega,?_⟩⟩,
    ⟨mem_powersetCard.mpr ⟨?_,rfl⟩,⟨(short_mem ..).mpr ⟨by simpa [extBits] using lt.le,?_⟩,?_⟩⟩⟩
  · intro tags' h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact (short_mem ..).mpr ⟨(hh r hr).1,fun a _ => tag_mem a⟩
  · intro i hi
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hi
    exact mem_range.mpr ((hh r hr).2.1 _ h)
  · have sub := numbered_bound (extSets t) (xs.length+1) (by
      intro a ha; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      exact (hh r hr).2.2.2)
    simpa [extSets,lt] using sub
  · intro bits hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    have hE := goodExt r hr
    have he := (treeOf_spec hE.1 hE.2).1
    exact (short_mem ..).mpr ⟨by rw [OrderTree.bits_length,he]; have := (hh r hr).2.2.1; omega,
      fun _ _ => mem_univ _⟩
  · have h := shape_mem keysInfo.2.1 keysInfo.2.2
    simpa only [← keySize] using h

end
end AscentAvoidance.Growth
