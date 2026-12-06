import AscentSeries.RecordNumbers
import AscentSeries.Transfer

namespace AscentAvoidance.Records
open Finset Blocks
open scoped Matrix BigOperators
noncomputable section

abbrev BiSeries := PowerSeries (PowerSeries ℚ)
def bi (f : ℕ→ℕ→ℚ) : BiSeries := PowerSeries.mk (fun p => PowerSeries.mk (f p))
def atDegree (p z : ℕ) (F : BiSeries) := PowerSeries.coeff ℚ z (PowerSeries.coeff (PowerSeries ℚ) p F)
@[simp] theorem at_bi (f : ℕ→ℕ→ℚ) (p z : ℕ) : atDegree p z (bi f)=f p z := by simp [atDegree,bi]

theorem cauchy (F G : BiSeries) (p z : ℕ) :
    atDegree p z (F*G) = ∑ a∈range (p+1), ∑ e∈range (z+1),
      atDegree a e F * atDegree (p-a) (z-e) G := by
  unfold atDegree
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum]
  apply sum_congr rfl; intro a _
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

abbrev Index (K : ℕ) := {i : Fin (K+1) × Fin (K+1) // i.2.val < i.1.val}
def st {K} (i : Index K) := i.val.1.val
def low {K} (i : Index K) := i.val.2.val
def index {K s b : ℕ} (hs : s≤K) (hb : b<s) : Index K :=
  ⟨(⟨s,by omega⟩,⟨b,by omega⟩),hb⟩
theorem low_lt {K} (i : Index K) : low i<st i := i.property

def terminal (b a e : ℕ) : ℚ :=
  ∑ j∈range (b+1), b.choose j • ∑ _v∈atoms j a e, (1:ℚ)
def move (s b t c a e : ℕ) : ℚ :=
  ∑ j∈range (b+1), b.choose j • ∑ v∈atoms j a e,
      if t=s-j+asc v ∧ b-j≤c then (1:ℚ) else 0

def matrix (K : ℕ) : Matrix (Index K) (Index K) BiSeries :=
  fun i u => bi (move (st i) (low i) (st u) (low u))
def ends (K : ℕ) (i : Index K) : BiSeries := bi (terminal (low i))
def V (K : ℕ) : Index K → BiSeries := (1-matrix K)⁻¹ *ᵥ ends K

theorem atom_positive {j p z w} (hw : w∈atoms j p z) : 0<p := by
  obtain ⟨_,hv,_⟩ := (atom_spec ..).mp hw
  obtain ⟨hl,head,_⟩ := (blockWords_spec ..).mp hv
  cases h : strip w with
  | nil => simp [h] at head
  | cons a v => simp only [h,List.length_cons] at hl; omega
theorem matrix_proper (K : ℕ) (i u : Index K) :
    PowerSeries.constantCoeff (PowerSeries ℚ) (matrix K i u)=0 := by
  apply PowerSeries.ext; intro e
  simp only [matrix,bi,← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_mk,map_zero,move]
  apply sum_eq_zero; intro j _
  rw [sum_eq_zero (fun v hv => False.elim ((Nat.lt_irrefl 0) (atom_positive hv))),smul_zero]

theorem V_equation (K : ℕ) : V K=ends K+matrix K *ᵥ V K := by
  have h : (1-matrix K) *ᵥ V K=ends K := by
    rw [V,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (Transfer.unit_det (matrix_proper K)),Matrix.one_mulVec]
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at h
  exact sub_eq_iff_eq_add.mp h

theorem matrix_row {K : ℕ} (i : Index K) (a e : ℕ) (f : Index K → ℚ) :
    ∑ u, move (st i) (low i) (st u) (low u) a e * f u =
    ∑ j∈range (low i+1), (low i).choose j • ∑ v∈atoms j a e,
      ∑ u, if st u=st i-j+asc v ∧ low i-j≤low u then f u else 0 := by
  simp only [move,nsmul_eq_mul,sum_mul,mul_assoc,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  rw [← mul_sum]
  congr 1
  rw [sum_comm]

private theorem sum_terminal (b p z : ℕ) :
    (∑ a∈range (p+1), ∑ e∈range (z+1), ∑ j∈range (b+1),
      b.choose j • ∑ _v∈atoms j a e, (if a=p ∧ e=z then (1:ℚ) else 0))=terminal b p z := by
  calc
    _ = ∑ a∈range (p+1), ∑ e∈range (z+1), if a=p ∧ e=z then terminal b a e else 0 := by
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro e _
      by_cases h : a=p ∧ e=z <;> simp [h,terminal]
    _ = _ := by simp [ite_and]

theorem V_coeff {K} (i : Index K) (p z : ℕ) :
    atDegree p z (V K i) =
    ∑ a∈range (p+1), ∑ e∈range (z+1), ∑ j∈range (low i+1),
      (low i).choose j • ∑ v∈atoms j a e,
        ((if a=p ∧ e=z then (1:ℚ) else 0) +
          ∑ u, if st u=st i-j+asc v ∧ low i-j≤low u then atDegree (p-a) (z-e) (V K u) else 0) := by
  have eq := congrFun (V_equation K) i
  calc
    _ = terminal (low i) p z + ∑ u, atDegree p z (matrix K i u*V K u) := by
      conv_lhs => rw [eq]
      simp [atDegree,ends,bi,Matrix.mulVec,dotProduct]
    _ = terminal (low i) p z + ∑ a∈range (p+1), ∑ e∈range (z+1),
          ∑ u, move (st i) (low i) (st u) (low u) a e * atDegree (p-a) (z-e) (V K u) := by
      simp_rw [cauchy,matrix,at_bi]
      congr 1
      rw [sum_comm]
      apply sum_congr rfl; intro a _; rw [sum_comm]
    _ = _ := by
      simp_rw [matrix_row]
      rw [← sum_terminal (low i) p z]
      simp only [sum_add_distrib,smul_add]

theorem sum_endpoints {K t b : ℕ} (ht : t≤K) (f : Index K→ℚ) (g : ℕ→ℚ)
    (hg : ∀ (u : Index K), st u=t → b≤low u → f u=g (low u)) :
    (∑ u : Index K, if st u=t ∧ b≤low u then f u else 0) = ∑ c∈Ico b t,g c := by
  rw [← sum_filter]
  apply sum_bij (fun u _ => low u)
  · intro u hu
    obtain ⟨he,lo⟩ := (mem_filter.mp hu).2
    exact mem_Ico.mpr ⟨lo,(low_lt u).trans_eq he⟩
  · intro i hi j hj eq
    obtain ⟨hi,_⟩ := (mem_filter.mp hi).2
    obtain ⟨hj,_⟩ := (mem_filter.mp hj).2
    exact Subtype.ext (Prod.ext (Fin.ext (hi.trans hj.symm)) (Fin.ext eq))
  · intro c hc
    obtain ⟨bc,ct⟩ := mem_Ico.mp hc
    exact ⟨index ht ct,mem_filter.mpr ⟨mem_univ _,rfl,bc⟩,rfl⟩
  · intro u hu; obtain ⟨he,lo⟩ := (mem_filter.mp hu).2; exact hg u he lo

/-- The finite inverse in (3), evaluated at exact positive-length and zero
degrees, counts literal suffixes whenever the remaining zero budget fits. -/
theorem record_matrix {K} (i : Index K) (p z : ℕ) (hz : st i+z≤K) :
    atDegree p z (V K i)=number (st i) (low i) p z := by
  induction p using Nat.strong_induction_on generalizing i z with
  | h p ih =>
    rw [V_coeff,number_rec (low_lt i)]
    apply sum_congr rfl; intro a ha; have ap := mem_range.mp ha
    apply sum_congr rfl; intro e he; have ez := mem_range.mp he
    apply sum_congr rfl; intro j hj; have jb := mem_range.mp hj
    congr 1
    apply sum_congr rfl; intro v hv
    congr 1
    have apos := atom_positive hv
    have ascBound := atom_asc_le hv
    have bs := low_lt i
    apply sum_endpoints (by omega)
    intro u hu _
    rw [ih (p-a) (by omega) u (z-e) (by omega),hu]

end
end AscentAvoidance.Records
