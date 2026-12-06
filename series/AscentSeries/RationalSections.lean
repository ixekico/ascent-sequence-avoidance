import AscentSeries.RationalRings
namespace AscentAvoidance.Records
open Finset
noncomputable section

def flipSeries (F : BiSeries) : BiSeries := bi (fun z p => atDegree p z F)
@[simp] theorem at_flip (F : BiSeries) (p z : ℕ) :
    atDegree p z (flipSeries F)=atDegree z p F := at_bi ..

theorem bi_ext {F G : BiSeries} (eq : ∀ p z, atDegree p z F=atDegree p z G) : F=G :=
  PowerSeries.ext fun p => PowerSeries.ext fun z => eq p z

def flipHom : BiSeries →+* BiSeries where
  toFun := flipSeries
  map_zero' := bi_ext (fun p z => by simp [atDegree,flipSeries,bi])
  map_one' := bi_ext (fun p z => by cases p <;> cases z <;> simp [atDegree,flipSeries,bi,PowerSeries.coeff_one])
  map_add' := fun F G => bi_ext (fun p z => by simp [atDegree,flipSeries,bi])
  map_mul' := fun F G => bi_ext (fun p z => by simp only [at_flip,cauchy,at_flip]; rw [sum_comm])

def coefficientRing {R : Type*} [CommRing R] (S : Subring R) : Subring (PowerSeries R) where
  carrier := {F | ∀ p, PowerSeries.coeff R p F∈S}
  zero_mem' := fun p => by simp [S.zero_mem]
  one_mem' := fun p => by cases p <;> simp [PowerSeries.coeff_one,S.zero_mem,S.one_mem]
  add_mem' := fun h₁ h₂ p => by rw [map_add]; exact S.add_mem (h₁ p) (h₂ p)
  neg_mem' := fun h p => by rw [map_neg]; exact S.neg_mem (h p)
  mul_mem' := fun h₁ h₂ p => by
    rw [PowerSeries.coeff_mul]; exact S.sum_mem fun i _ => S.mul_mem (h₁ _) (h₂ _)

theorem coefficientRing_closed {R : Type*} [CommRing R] (S : Subring R) (hc : inverseClosed S) :
    inverseClosed (coefficientRing S) := by
  intro f g hf prod
  let F : PowerSeries S := PowerSeries.mk fun n => ⟨PowerSeries.coeff R n f,hf n⟩
  have emb : PowerSeries.map S.subtype F=f := by ext n; simp [F,PowerSeries.coeff_map]
  let x := PowerSeries.constantCoeff R f
  let y := PowerSeries.constantCoeff R g
  have xy : x*y=1 := by simpa [x,y] using congrArg (PowerSeries.constantCoeff R) prod
  have hx : x∈S := by simpa [x,PowerSeries.coeff_zero_eq_constantCoeff] using hf 0
  have hy := hc x y hx xy
  have unit : IsUnit F := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    apply isUnit_of_mul_eq_one _ (⟨y,hy⟩:S)
    apply Subtype.ext
    change PowerSeries.coeff R 0 f*y=1
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using xy
  have cancel : f * PowerSeries.map S.subtype (↑unit.unit⁻¹)=1 := by
    rw [← emb,← map_mul]; simp
  have eq : g=PowerSeries.map S.subtype (↑unit.unit⁻¹) := by
    calc
      g = g*(f*PowerSeries.map S.subtype (↑unit.unit⁻¹)) := by rw [cancel,mul_one]
      _ = _ := by rw [mul_left_comm,← mul_assoc,prod,one_mul]
  intro n
  rw [eq,PowerSeries.coeff_map]; exact (PowerSeries.coeff S n (↑unit.unit⁻¹)).property

theorem flip_generators {v : BiSeries} (h : v∈generators) :
    flipHom v ∈ coefficientRing ratOne := by
  have polynomial (p : Polynomial ℚ) : (p:PowerSeries ℚ)∈ratOne :=
    into_fractions polyOne ⟨p,rfl⟩
  have Xr : (PowerSeries.X:PowerSeries ℚ)∈ratOne := by simpa using polynomial Polynomial.X
  have Cr (q : ℚ) : PowerSeries.C ℚ q∈ratOne := by simpa using polynomial (Polynomial.C q)
  intro n
  change PowerSeries.coeff _ n (flipSeries v)∈ratOne
  rcases h with rfl | rfl | ⟨q,rfl⟩
  · have eq : flipSeries bx=byZero := by
      apply bi_ext; intro p z; cases p <;> cases z <;>
        simp [flipSeries,bi,byZero,bx,atDegree,PowerSeries.coeff_X,PowerSeries.coeff_C,PowerSeries.coeff_one,apply_ite]
    rw [eq]; cases n <;> simp [byZero,PowerSeries.coeff_C,Xr,ratOne.zero_mem]
  · have eq : flipSeries byZero=bx := by
      apply bi_ext; intro p z; cases p <;> cases z <;>
        simp [flipSeries,bi,byZero,bx,atDegree,PowerSeries.coeff_X,PowerSeries.coeff_C,PowerSeries.coeff_one,apply_ite]
    rw [eq]
    cases n with
    | zero => simp [bx,PowerSeries.coeff_X,ratOne.zero_mem]
    | succ n => by_cases h : n=0 <;> simp [bx,PowerSeries.coeff_X,h,ratOne.zero_mem,ratOne.one_mem]
  · have eq : flipSeries (scalar q)=scalar q := by
      apply bi_ext; intro p z; cases p <;> cases z <;>
        simp [flipSeries,bi,scalar,atDegree,PowerSeries.coeff_C]
    rw [eq]; cases n <;> simp [scalar,PowerSeries.coeff_C,Cr,ratOne.zero_mem]

/-- Extracting a fixed zero coefficient of a rational bivariate germ gives
a rational function of the positive-length variable. -/
theorem section_rational {F : BiSeries} (hf : F∈ratTwo) (z : ℕ) :
    PowerSeries.mk (fun p => atDegree p z F) ∈ ratOne := by
  let S := (coefficientRing ratOne).comap flipHom
  have inc : polyTwo≤S := Subring.closure_le.mpr (fun _ h => flip_generators h)
  have closed : inverseClosed S := by
    intro a b ha eq
    exact coefficientRing_closed _ (fractions_closed _) (flipHom a) (flipHom b) ha
      (by rw [← map_mul,eq,map_one])
  have mem := fractions_le inc closed hf
  change flipSeries F∈coefficientRing ratOne at mem
  simpa [flipSeries,bi] using mem z

end
end AscentAvoidance.Records
