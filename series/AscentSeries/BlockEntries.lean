import AscentSeries.RecordMatrix
namespace AscentAvoidance.Records
open Finset Blocks
noncomputable section

private theorem sum_list {A D : Type*} [DecidableEq A] [AddCommMonoid D]
    (f : A→D) {l : List A} (hl : l.Nodup) : ∑ a∈l.toFinset,f a=(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    simp [hn,ih hd]

def Cpoly (j p z : ℕ) : Coeff := ∑ w∈atoms j p z, u^(asc w)

/-- The polynomial used in the record matrix is exactly the decorated
block coefficient from (2), including multiplicity of every zero vector. -/
theorem Cpoly_closed (j p z : ℕ) :
    Cpoly j p z = PowerSeries.coeff Coeff z
    ((blockWords j p).map (fun w => ones * upGap^(asc w) * lowGap^(p-1-asc w))).sum := by
  rw [← decorated_blocks]
  have eq : ∀ u₁∈blockWords j p, ∀ d∈vectors p z, u₁.length=d.length := by
    intro u₁ hu d hd
    exact ((blockWords_spec ..).mp hu).1.trans ((mem_vectors ..).mp hd).1.symm
  have inj : ∀ a∈(blockWords j p).toFinset ×ˢ (vectors p z).toFinset,
      ∀ b∈(blockWords j p).toFinset ×ˢ (vectors p z).toFinset,
      decorated a.1 a.2=decorated b.1 b.2 → a=b := by
    rintro ⟨a,d⟩ ha ⟨b,e⟩ hb h
    obtain ⟨ha,hd⟩ := mem_product.mp ha
    obtain ⟨hb,he⟩ := mem_product.mp hb
    have heq := expand_inj h
    have hl₁ := eq a (List.mem_toFinset.mp ha) d (List.mem_toFinset.mp hd)
    have hl₂ := eq b (List.mem_toFinset.mp hb) e (List.mem_toFinset.mp he)
    have q₁ := zip_proj a d hl₁
    have q₂ := zip_proj b e hl₂
    exact Prod.ext (q₁.1.symm.trans ((congrArg (List.map Prod.fst) heq).trans q₂.1))
      (q₁.2.symm.trans ((congrArg (List.map Prod.snd) heq).trans q₂.2))
  rw [Cpoly,atoms,sum_image inj,sum_product]
  calc
    _ = ∑ w∈(blockWords j p).toFinset, decoratedRow w z := by
      apply sum_congr rfl; intro w hw
      have hl := ((blockWords_spec ..).mp (List.mem_toFinset.mp hw)).1
      rw [decoratedRow,hl]; exact sum_list _ (vectors_nodup ..)
    _ = _ := by
      rw [sum_list _ (blockWords_nodup ..),map_list_sum]
      simp [List.map_map,Function.comp_def,decorations]

theorem terminal_closed (b p z : ℕ) : terminal b p z =
    ∑ j∈range (b+1), b.choose j • (((Cpoly j p z).eval (1:ℤ):ℤ):ℚ) := by
  unfold terminal; apply sum_congr rfl; intro j _
  simp [Cpoly,u,Polynomial.eval_finset_sum]

/-- The negative-index convention in (3) is explicit. -/
theorem move_closed (s b t c p z : ℕ) : move s b t c p z =
    ∑ j∈range (b+1), b.choose j • (if b-j≤c ∧ s-j≤t then
      (((Cpoly j p z).coeff (t-(s-j))):ℚ) else 0) := by
  unfold move; apply sum_congr rfl; intro j hj
  congr 1
  by_cases hh : b-j≤c ∧ s-j≤t
  · rw [if_pos hh,Cpoly,Polynomial.finset_sum_coeff,Int.cast_sum]
    apply sum_congr rfl; intro w _
    simp only [u,Polynomial.coeff_X_pow,Int.cast_ite,Int.cast_one,Int.cast_zero]
    apply if_congr _ rfl rfl; omega
  · rw [if_neg hh]; apply sum_eq_zero; intro w _
    exact if_neg (by omega)

end
end AscentAvoidance.Records
