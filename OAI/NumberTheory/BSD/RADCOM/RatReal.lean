/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Rationality predicate on real numbers
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A real number belonging to the rational numbers. -/
def RatReal (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

namespace RatReal

@[simp] theorem cast (q : ℚ) : RatReal (q : ℝ) := ⟨q, rfl⟩

@[simp] theorem intCast (n : ℤ) : RatReal (n : ℝ) := ⟨n, Rat.cast_intCast n⟩

@[simp] theorem natCast (n : ℕ) : RatReal (n : ℝ) := ⟨n, Rat.cast_natCast n⟩

@[simp] theorem zero : RatReal 0 := ⟨0, Rat.cast_zero⟩

@[simp] theorem one : RatReal 1 := ⟨1, Rat.cast_one⟩

@[simp] theorem ofNat (n : ℕ) [n.AtLeastTwo] : RatReal ofNat(n) := natCast n

variable {x y : ℝ}

theorem neg (hx : RatReal x) : RatReal (-x) :=
  let ⟨a, ha⟩ := hx
  ⟨-a, by rw [Rat.cast_neg, ha]⟩

@[simp] theorem neg_iff : RatReal (-x) ↔ RatReal x := by
  exact ⟨fun h => neg_neg x ▸ h.neg, neg⟩

theorem inv (hx : RatReal x) : RatReal x⁻¹ :=
  let ⟨a, ha⟩ := hx
  ⟨a⁻¹, by rw [Rat.cast_inv, ha]⟩

@[simp] theorem inv_iff : RatReal x⁻¹ ↔ RatReal x := by
  exact ⟨fun h => inv_inv x ▸ h.inv, inv⟩

@[simp] theorem add (hx : RatReal x) (hy : RatReal y) : RatReal (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, Rat.cast_add a b⟩

@[simp] theorem sub (hx : RatReal x) (hy : RatReal y) : RatReal (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, Rat.cast_sub a b⟩

@[simp] theorem mul (hx : RatReal x) (hy : RatReal y) : RatReal (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, Rat.cast_mul a b⟩

@[simp] theorem div (hx : RatReal x) (hy : RatReal y) : RatReal (x / y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a / b, Rat.cast_div a b⟩

@[simp] theorem pow (hx : RatReal x) (n : ℕ) : RatReal (x ^ n) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a ^ n, Rat.cast_pow a n⟩

@[simp] theorem max (hx : RatReal x) (hy : RatReal y) : RatReal (max x y) :=
  max_rec' _ hx hy

@[simp] theorem min (hx : RatReal x) (hy : RatReal y) : RatReal (min x y) :=
  min_rec' _ hx hy

theorem abs (hx : RatReal x) : RatReal |x| := hx.max hx.neg

@[simp] theorem abs_iff : RatReal |x| ↔ RatReal x := by
  rcases le_total x 0 with h | h
  · simp only [abs_of_nonpos h, neg_iff]
  · simp only [abs_of_nonneg h]

end RatReal

end OAI.NumberTheory.BSD.RADCOM
