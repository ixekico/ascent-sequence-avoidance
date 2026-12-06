import AscentSeries.RepeatBlocks
namespace AscentAvoidance.Growth
open Finset FirstRank
noncomputable section

theorem keys_append (W : ℕ) (S : Finset ℕ) (last e : ℕ) (u v : List ℕ) :
    keys W S last e (u++v) = keys W S last e u ++
      keys W (S∪u.toFinset) (finalLetter last u) (e+nonrises last u) v := by
  induction u generalizing S last e with
  | nil => simp [keys,finalLetter,nonrises]
  | cons a u ih =>
    have he : S∪(a::u).toFinset=insert a S∪u.toFinset := by ext; simp [or_assoc,or_left_comm]
    by_cases ha : a∈S <;> simp [keys,ha,ih,he,finalLetter,nonrises,cost,Nat.add_assoc]

theorem rank_bound_append (W : ℕ) (S : Finset ℕ) (u v : List ℕ) :
    boundedRanks W S (u++v) ↔ boundedRanks W S u ∧ boundedRanks W (S∪u.toFinset) v := by
  induction u generalizing S with
  | nil => simp [boundedRanks]
  | cons a u ih =>
    have he : S∪(a::u).toFinset=insert a S∪u.toFinset := by ext; simp [or_assoc,or_left_comm]
    simp [boundedRanks,ih,he,and_assoc]

theorem old_append (S : Finset ℕ) (u v : List ℕ) :
    oldSteps S (u++v) = oldSteps S u + oldSteps (S∪u.toFinset) v := by
  induction u generalizing S with
  | nil => simp [oldSteps]
  | cons a u ih =>
    have he : S∪(a::u).toFinset=insert a S∪u.toFinset := by ext; simp [or_assoc,or_left_comm]
    simp [oldSteps,ih,he,Nat.add_assoc]

def pastSet (p : List ℕ) := insert 0 p.toFinset
@[simp] theorem past_append (p r : List ℕ) :
    pastSet (p++r)=pastSet p∪r.toFinset := by ext; simp [pastSet,or_assoc]
@[simp] theorem zero_past (p : List ℕ) : 0∈pastSet p := by simp [pastSet]

@[simp] theorem refs_count (r : List Token) : (refs r).length = (tags r).count .back := by
  induction r with
  | nil => rfl
  | cons a r ih => cases a <;> simp_all [refs,tags,Token.tag,Token.offset?,List.count_cons]

theorem same_rows {rs ts : List (List Token)}
    (ht : rs.map tags=ts.map tags) (hr : rs.flatMap refs=ts.flatMap refs)
    (hs : rs.map external=ts.map external) : rs=ts := by
  induction rs generalizing ts with
  | nil => cases ts <;> simp_all
  | cons a rs ih =>
    cases ts with
    | nil => simp at ht
    | cons b ts =>
      obtain ⟨ht₁,ht₂⟩ := List.cons.inj ht
      obtain ⟨hs₁,hs₂⟩ := List.cons.inj hs
      have hl : (refs a).length=(refs b).length := by simp [ht₁]
      obtain ⟨hr₁,hr₂⟩ := (List.append_inj hr hl)
      exact congrArg₂ List.cons (streams_recover a b ht₁ hr₁ hs₁) (ih ht₂ hr₂ hs₂)

theorem recover_flatten {p : List ℕ} {rs ts : List (List ℕ)} {l e W : ℕ}
    (h₁ : boundedRanks W (pastSet p) rs.flatten) (h₂ : boundedRanks W (pastSet p) ts.flatten)
    (ht : rows p rs = rows p ts)
    (hk : keys W (pastSet p) l e rs.flatten = keys W (pastSet p) l e ts.flatten) :
    rs.flatten=ts.flatten := by
  induction rs generalizing p ts l e with
  | nil => cases ts <;> simp_all [rows]
  | cons a rs ih =>
    cases ts with
    | nil => simp [rows] at ht
    | cons b ts =>
      obtain ⟨ha,hb⟩ := List.cons.inj ht
      change readRow (pastSet p) [] a=readRow (pastSet p) [] b at ha
      have sa := row_stats (pastSet p) [] a (zero_past p)
      have sb := row_stats (pastSet p) [] b (zero_past p)
      have lk : (keys W (pastSet p) l e a).length = (keys W (pastSet p) l e b).length := by
        have a₁ := sa.2.2.2.1
        have a₂ := sb.2.2.2.1
        rw [ha] at a₁
        simp only [List.toFinset_nil,union_empty] at a₁ a₂
        have hla := keys_length W (pastSet p) l e a
        have hlb := keys_length W (pastSet p) l e b
        omega
      simp only [List.flatten_cons,keys_append] at hk
      obtain ⟨k₁,k₂⟩ := List.append_inj hk lk
      obtain ⟨a₁,a₂⟩ := (rank_bound_append _ _ _ _).mp h₁
      obtain ⟨b₁,b₂⟩ := (rank_bound_append _ _ _ _).mp h₂
      have ab : a=b := recover_row (u := []) (zero_past p) (by simpa using a₁)
        (by simpa using b₁) ha (by simpa using k₁)
      subst b
      have tt := ih (p := p++a) (l := finalLetter l a) (e := e+nonrises l a)
        (by simpa using a₂) (by simpa using b₂) hb (by simpa using k₂)
      simp [tt]

def treeOf (r : List ℕ) : OrderTree := by
  classical
  exact if h : ∃ t : OrderTree, t.original=r ∧ t.ordered.Pairwise (·<·) then h.choose else .leaf

theorem treeOf_spec {r : List ℕ} (hd : r.Nodup) (ha : ¬ DropTriple r) :
    (treeOf r).original=r ∧ (treeOf r).ordered.Pairwise (·<·) := by
  have h := OrderTree.exists_sorted r hd ha
  simpa [treeOf,dif_pos h] using h.choose_spec

def extSets (rs : List (List Token)) := rs.map (fun r => (external r).toFinset)
def extBits (rs : List (List Token)) := rs.map (fun r => (treeOf (external r)).bits)

theorem all_ext {mode : Mode} (hm : mode=.first ∨ mode=.middle ∨ mode=.both)
    (p : List ℕ) (rs : List (List ℕ)) (good : ¬Forbidden mode (0::(p++rs.flatten))) :
    ∀ r∈rows p rs, (external r).Nodup ∧ ¬DropTriple (external r) := by
  induction rs generalizing p with
  | nil => simp [rows]
  | cons a rs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | ht
    · exact ⟨(external_info _ _ _).2.1,ext_drop_free hm p a rs.flatten
        (by simpa [List.append_assoc] using good)⟩
    · exact ih (p++a) (by simpa [List.append_assoc] using good) _ ht

theorem ext_recover {r s : List (List Token)}
    (hr : ∀ a∈r, (external a).Nodup ∧ ¬DropTriple (external a))
    (hs : ∀ a∈s, (external a).Nodup ∧ ¬DropTriple (external a))
    (bits : extBits r=extBits s) (sets : numbered (extSets r)=numbered (extSets s)) :
    r.map external=s.map external := by
  have len := congrArg List.length bits
  have eq := numbered_inj (by simpa [extSets,extBits] using len) sets
  clear len sets
  induction r generalizing s with
  | nil => cases s <;> simp_all [extBits]
  | cons a r ih =>
    cases s with
    | nil => simp [extBits] at bits
    | cons b s =>
      obtain ⟨e₁,e₂⟩ := List.cons.inj eq
      obtain ⟨b₁,b₂⟩ := List.cons.inj bits
      have ha := hr a (by simp)
      have hb := hs b (by simp)
      have ta := treeOf_spec ha.1 ha.2
      have tb := treeOf_spec hb.1 hb.2
      have t := OrderTree.recover b₁ ta.2 tb.2 (by rw [ta.1,tb.1]; exact e₁)
      have v := ih (fun z hz => hr z (List.mem_cons_of_mem _ hz))
        (fun z hz => hs z (List.mem_cons_of_mem _ hz)) b₂ e₂
      exact congrArg₂ List.cons (ta.1.symm.trans ((congrArg OrderTree.original t).trans tb.1)) v

end
end AscentAvoidance.Growth
