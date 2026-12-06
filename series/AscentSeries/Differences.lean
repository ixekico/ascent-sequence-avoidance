import Mathlib.Tactic.Ring

/-! Forward differences and the diagonal of repeated binomial averaging. -/
namespace AscentAvoidance.Series

variable {R : Type*} [CommRing R]

def delta (f : ℕ → R) (m : ℕ) := f (m+1) - f m
def differences : ℕ → (ℕ → R) → ℕ → R
  | 0, f => f
  | k+1, f => differences k (delta f)

theorem differences_add (k : ℕ) (f g : ℕ → R) (m : ℕ) :
    differences k (fun j => f j + g j) m = differences k f m + differences k g m := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have h : delta (fun j => f j + g j) = fun j => delta f j + delta g j := by
      funext j; simp only [delta]; ring
    simp only [differences,h,ih]

theorem differences_sub (k : ℕ) (f g : ℕ → R) (m : ℕ) :
    differences k (fun j => f j - g j) m = differences k f m - differences k g m := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have h : delta (fun j => f j - g j) = fun j => delta f j - delta g j := by
      funext j; simp only [delta]; ring
    simp only [differences,h,ih]

theorem differences_scale (k : ℕ) (a : R) (f : ℕ → R) (m : ℕ) :
    differences k (fun j => a * f j) m = a * differences k f m := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have h : delta (fun j => a * f j) = fun j => a * delta f j := by
      funext j; simp only [delta]; ring
    simp only [differences,h,ih]

theorem differences_shift (k : ℕ) (f : ℕ → R) (m : ℕ) :
    differences k (fun j => f (j+1)) m = differences k f (m+1) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih (delta f)

theorem differences_step (k : ℕ) (f : ℕ → R) (m : ℕ) :
    differences k f (m+1) = differences k f m + differences (k+1) f m := by
  change _ = _ + differences k (fun j => f (j+1) - f j) m
  rw [differences_sub, differences_shift]
  ring

def averageRows (q : R) : ℕ → (ℕ → R) → ℕ → R
  | 0, f => f
  | i+1, f => fun m => q * averageRows q i f (m+1) + (1-q) * averageRows q i f m

def diagonal (q : R) (f : ℕ → R) (i : ℕ) := averageRows q i f 0

theorem row_difference (q : R) (i : ℕ) (f : ℕ → R) (m : ℕ) :
    averageRows q i (delta f) m = delta (averageRows q i f) m := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih => simp only [delta,averageRows,ih]; ring

theorem diagonal_difference (q : R) (f : ℕ → R) :
    delta (diagonal q f) = fun j => q * diagonal q (delta f) j := by
  funext j
  simp only [delta,diagonal,averageRows,row_difference]
  ring

theorem differences_diagonal (q : R) (k : ℕ) (f : ℕ → R) (m : ℕ) :
    differences k (diagonal q f) m = q^k * diagonal q (differences k f) m := by
  induction k generalizing f with
  | zero => simp [differences]
  | succ k ih =>
    simp only [differences,diagonal_difference,differences_scale,ih,pow_succ]
    ring

end AscentAvoidance.Series
