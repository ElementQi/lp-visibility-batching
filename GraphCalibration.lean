import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace P1.GraphCalibration

open scoped BigOperators

abbrev Slot (ι : Type*) := ι × Bool

def mirror {ι : Type*} (s : Slot ι) : Slot ι := (s.1, !s.2)

def signed {ι : Type*} (p : ι → ℝ) (s : Slot ι) : ℝ :=
  if s.2 then p s.1 else -p s.1

noncomputable def antisym {ι : Type*} (v : Slot ι → ℝ) (i : ι) : ℝ :=
  (v (i, true) - v (i, false)) / 2

theorem signed_antisym {ι : Type*} (v : Slot ι → ℝ) (s : Slot ι) :
    signed (antisym v) s = (v s - v (mirror s)) / 2 := by
  rcases s with ⟨i, h⟩
  cases h
  · simp [mirror, signed, antisym]
    ring
  · simp [mirror, signed, antisym]

theorem signed_mirror {ι : Type*} (p : ι → ℝ) (s : Slot ι) :
    signed p (mirror s) = -signed p s := by
  rcases s with ⟨i,h⟩
  cases h <;> simp [signed,mirror]

/-- A system of signed differences is feasible exactly when its doubled,
mirror-closed difference constraints have feasible potentials. -/
theorem signed_price_iff {ι E : Type*} (src dst : E → Slot ι) (cost : E → ℝ) :
    (∃ p : ι → ℝ, ∀ e, signed p (dst e) - signed p (src e) ≤ cost e) ↔
    (∃ v : Slot ι → ℝ, ∀ e, v (dst e) - v (src e) ≤ cost e ∧
      v (mirror (src e)) - v (mirror (dst e)) ≤ cost e) := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨signed p, fun e => ⟨h e, ?_⟩⟩
    rw [signed_mirror, signed_mirror]
    linarith [h e]
  · rintro ⟨v,h⟩
    refine ⟨antisym v, fun e => ?_⟩
    rw [signed_antisym, signed_antisym]
    linarith [(h e).1, (h e).2]

abbrev Form (d : ℕ) := Fin d → ℤ

def weight {d : ℕ} (a : Form d) : ℤ := ∑ i, |a i|

def eval {d : ℕ} (a : Form d) (x : Fin d → ℝ) : ℝ := ∑ i, (a i : ℝ) * x i

/-- A constant coordinate of value one can be included in x. Each cycle sum
of m integer affine edge forms is itself a test of weight at most m*A. -/
theorem cycle_type_transfer {d m : ℕ} {A : ℤ} (a : Fin m → Form d)
    (x y : Fin d → ℝ) (edges : ∀ j, weight (a j) ≤ A)
    (same : ∀ u : Form d, weight u ≤ (m:ℤ)*A → 0 ≤ eval u x → 0 ≤ eval u y)
    (cycle : 0 ≤ ∑ j, eval (a j) x) :
    0 ≤ ∑ j, eval (a j) y := by
  let u : Form d := fun i => ∑ j, a j i
  have hw : weight u ≤ (m:ℤ)*A := by
    calc
      weight u ≤ ∑ i, ∑ j, |a j i| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs (fun j => a j i) _)
      _ = ∑ j, weight (a j) := Finset.sum_comm
      _ ≤ ∑ _j : Fin m, A := Finset.sum_le_sum (fun j _ => edges j)
      _ = (m:ℤ)*A := by simp
  have he (v : Fin d → ℝ) : eval u v = ∑ j, eval (a j) v := by
    simp only [eval,u,Int.cast_sum,Finset.sum_mul]
    exact Finset.sum_comm
  rw [← he]
  exact same u hw ((he x).symm ▸ cycle)

/-- A pivot selected by a proxy log gap larger than one increases physical
volume by at least 3/2 if the old-to-new normalized ratio has error ≤1/6. -/
theorem exchange_gain {old new proxy : ℝ} (hn : 0 < new)
    (gap : proxy ≤ 1/2) (close : old/new ≤ proxy+1/6) :
    3*old ≤ 2*new := by
  have h : old / new ≤ 2/3 := by linarith
  have := (div_le_iff₀ hn).mp h
  linarith


/-- Propagation of an entrywise error through one product in the Schur block.
The first approximate factor can have magnitude four and the second true
factor has magnitude at most three. -/
theorem product_error {x x' z z' h : ℝ} (hx : |x - x'| ≤ h)
    (hz : |z - z'| ≤ h) (a : |x'| ≤ 4) (b : |z| ≤ 3) :
    |x*z - x'*z'| ≤ 7*h := by
  calc
    |x*z - x'*z'| = |(x-x')*z + x'*(z-z')| := by ring_nf
    _ ≤ |x-x'| * |z| + |x'| * |z-z'| := by simpa only [abs_mul] using
      (abs_add_le ((x-x')*z) (x'*(z-z')))
    _ ≤ h*3 + 4*h :=
      add_le_add (mul_le_mul hx b (abs_nonneg _) (le_trans (abs_nonneg _) hx))
        (mul_le_mul a hz (abs_nonneg _) (by norm_num))
    _ = 7*h := by ring

theorem schur_error {k : ℕ} {y y' h : ℝ} (x x' z z' : Fin k → ℝ)
    (hy : |y-y'| ≤ h) (hx : ∀ i, |x i - x' i| ≤ h)
    (hz : ∀ i, |z i - z' i| ≤ h) (a : ∀ i, |x' i| ≤ 4) (b : ∀ i, |z i| ≤ 3) :
    |(y - ∑ i, x i*z i) - (y' - ∑ i, x' i*z' i)| ≤ (1+7*(k:ℝ))*h := by
  have hs : |∑ i, (x i*z i-x' i*z' i)| ≤ (k:ℝ)*(7*h) := by
    calc
      _ ≤ ∑ i, |x i*z i-x' i*z' i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (7*h) :=
        Finset.sum_le_sum (fun i _ => product_error (hx i) (hz i) (a i) (b i))
      _ = _ := by simp
  rw [Finset.sum_sub_distrib] at hs
  calc
    _ = |(y-y')-((∑ i, x i*z i)-(∑ i, x' i*z' i))| := by ring_nf
    _ ≤ |y-y'|+|((∑ i, x i*z i)-(∑ i, x' i*z' i))| := abs_sub _ _
    _ ≤ h + (k:ℝ)*(7*h) := add_le_add hy hs
    _ = _ := by ring

/-- Rowwise control of a perturbed identity solve, sufficient both for
injectivity (take b=0) and for controlling each recharted column. -/
theorem near_identity_solve {k : ℕ} (x : Fin k → ℝ) (f : Fin k → Fin k → ℝ)
    {b : ℝ} (hr : ∀ i, (∑ j, |f i j|) ≤ 1/2)
    (rhs : ∀ i, |x i + ∑ j, f i j*x j| ≤ b) (i : Fin k) : |x i| ≤ 2*b := by
  classical
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
    ⟨i, Finset.mem_univ _⟩
  have hsum : |∑ j, f m j*x j| ≤ 1/2 * |x m| := by
    calc
      _ ≤ ∑ j, |f m j*x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |f m j| * |x j| := by simp only [abs_mul]
      _ ≤ ∑ j, |f m j| * |x m| := Finset.sum_le_sum (fun j hj =>
        mul_le_mul_of_nonneg_left (hm j hj) (abs_nonneg _))
      _ = (∑ j, |f m j|) * |x m| := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr m) (abs_nonneg _)
  have ht := abs_sub (x m + ∑ j, f m j*x j) (∑ j, f m j*x j)
  rw [add_sub_cancel_right] at ht
  have hi := hm i (Finset.mem_univ _)
  linarith [rhs m]

/-- Multiplying an inverse factor bounded by 2 against an entrywise perturbation δ
yields entries bounded by 2kδ. -/
theorem rechart_factor_bound {k n : ℕ} (Ginv : Fin k → Fin k → ℝ)
    (Delta : Fin k → Fin n → ℝ) {δ : ℝ}
    (hG : ∀ i l, |Ginv i l| ≤ 2) (hD : ∀ l j, |Delta l j| ≤ δ) (i : Fin k) (j : Fin n) :
    |∑ l, Ginv i l * Delta l j| ≤ 2 * (k : ℝ) * δ := by
  calc
    |∑ l, Ginv i l * Delta l j| ≤ ∑ l, |Ginv i l * Delta l j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l, |Ginv i l| * |Delta l j| := by simp only [abs_mul]
    _ ≤ ∑ _l : Fin k, 2 * δ :=
      Finset.sum_le_sum (fun l _ => mul_le_mul (hG i l) (hD l j) (abs_nonneg _) (by norm_num))
    _ = 2 * (k : ℝ) * δ := by simp [mul_comm, mul_left_comm]

/-- Injectivity of the perturbed basis factor I + F_B under 2k²δ ≤ 1/2. -/
theorem rechart_injective {k : ℕ} (FB : Fin k → Fin k → ℝ) (x : Fin k → ℝ) {δ : ℝ}
    (hFB : ∀ i l, |FB i l| ≤ 2 * (k : ℝ) * δ) (hsmall : 2 * (k : ℝ)^2 * δ ≤ 1/2)
    (hzero : ∀ i, x i + ∑ l, FB i l * x l = 0) (i : Fin k) : x i = 0 := by
  have hr : ∀ r, ∑ l, |FB r l| ≤ 1/2 := fun r => by
    calc
      ∑ l, |FB r l| ≤ ∑ _l : Fin k, 2 * (k : ℝ) * δ := Finset.sum_le_sum (fun l _ => hFB r l)
      _ = 2 * (k : ℝ)^2 * δ := by simp [sq, mul_assoc, mul_left_comm]
      _ ≤ 1/2 := hsmall
  have h := near_identity_solve x FB hr (fun r => by rw [hzero r, abs_zero]) i
  have : |x i| ≤ 0 := by linarith
  exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))

/-- Complete recharting error transfer for balanced elimination:
‖(G⋆)_B⁻¹ G⋆ - H‖_max ≤ 4k(1+2k)δ whenever ‖H‖_max ≤ 2, ‖F‖_max ≤ 2kδ, and 2k²δ ≤ 1/2. -/
theorem rechart_error_bound {k n : ℕ} (H X F : Fin k → Fin n → ℝ) (FB : Fin k → Fin k → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hH : ∀ i j, |H i j| ≤ 2)
    (hF : ∀ i j, |F i j| ≤ 2 * (k : ℝ) * δ) (hFB : ∀ i l, |FB i l| ≤ 2 * (k : ℝ) * δ)
    (hsmall : 2 * (k : ℝ)^2 * δ ≤ 1/2)
    (heq : ∀ i j, (X i j - H i j) + ∑ l, FB i l * (X l j - H l j) = F i j - ∑ l, FB i l * H l j)
    (i : Fin k) (j : Fin n) : |X i j - H i j| ≤ 4 * (k : ℝ) * (1 + 2 * (k : ℝ)) * δ := by
  have hr : ∀ r, ∑ l, |FB r l| ≤ 1/2 := fun r => by
    calc
      ∑ l, |FB r l| ≤ ∑ _l : Fin k, 2 * (k : ℝ) * δ := Finset.sum_le_sum (fun l _ => hFB r l)
      _ = 2 * (k : ℝ)^2 * δ := by simp [sq, mul_assoc, mul_left_comm]
      _ ≤ 1/2 := hsmall
  have hrhs : ∀ r, |(X r j - H r j) + ∑ l, FB r l * (X l j - H l j)| ≤
      2 * (k : ℝ) * (1 + 2 * (k : ℝ)) * δ := fun r => by
    rw [heq r j]
    have hprod : |∑ l, FB r l * H l j| ≤ 4 * (k : ℝ)^2 * δ := by
      calc
        |∑ l, FB r l * H l j| ≤ ∑ l, |FB r l * H l j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l, |FB r l| * |H l j| := by simp only [abs_mul]
        _ ≤ ∑ _l : Fin k, (2 * (k : ℝ) * δ) * 2 :=
          Finset.sum_le_sum (fun l _ =>
            mul_le_mul (hFB r l) (hH l j) (abs_nonneg _) (by positivity))
        _ = 4 * (k : ℝ)^2 * δ := by simp; ring
    calc
      |F r j - ∑ l, FB r l * H l j| ≤ |F r j| + |∑ l, FB r l * H l j| := abs_sub _ _
      _ ≤ 2 * (k : ℝ) * δ + 4 * (k : ℝ)^2 * δ := add_le_add (hF r j) hprod
      _ = 2 * (k : ℝ) * (1 + 2 * (k : ℝ)) * δ := by ring
  have h := near_identity_solve (fun r => X r j - H r j) FB hr hrhs i
  linarith

/-! ### Balanced row elimination: merge amplification, refresh closure, and binary tree induction -/

/-- One balanced merge step amplifies entry error by at most 4k(1+2k)(1+7k),
which (even after adding 1 for final dyadic rounding) is bounded by B₀ = 128(N+1)³. -/
theorem merge_amplification_le {k N : ℕ} (hkN : k ≤ N) :
    4 * (k : ℝ) * (1 + 2 * (k : ℝ)) * (1 + 7 * (k : ℝ)) + 1 ≤
      128 * (((N : ℝ) + 1) ^ 3) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
  have h1 : (k : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have h2 : 1 + 2 * (k : ℝ) ≤ 2 * ((N : ℝ) + 1) := by linarith
  have h3 : 1 + 7 * (k : ℝ) ≤ 7 * ((N : ℝ) + 1) := by linarith
  have hprod : 4 * (k : ℝ) * (1 + 2 * (k : ℝ)) * (1 + 7 * (k : ℝ)) ≤
      56 * ((N : ℝ) + 1) ^ 3 := by
    calc
      4 * (k : ℝ) * (1 + 2 * (k : ℝ)) * (1 + 7 * (k : ℝ))
          ≤ 4 * ((N : ℝ) + 1) * (2 * ((N : ℝ) + 1)) * (7 * ((N : ℝ) + 1)) := by gcongr
      _ = 56 * ((N : ℝ) + 1) ^ 3 := by ring
  have hcube : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  linarith

/-- One internal node refresh step: given a true normalized row ratio a/p with |a/p| ≤ 3
and true normalized pivot p ≥ 4/9 (since true stabilized entries are bounded by 9/4),
dividing 9e-accurate normalized numerator and denominator and rounding to the e-grid
yields error at most 160e. -/
theorem refresh_quotient_error {a a' p p' q e : ℝ}
    (he0 : 0 ≤ e) (hetiny : 9 * e ≤ 1 / 6)
    (hp : 4 / 9 ≤ p) (hratio : |a / p| ≤ 3)
    (ha : |a - a'| ≤ 9 * e) (hp' : |p - p'| ≤ 9 * e)
    (hround : |q - a' / p'| ≤ e) :
    |q - a / p| ≤ 160 * e := by
  have hp_pos : 0 < p := by linarith
  have hp'_ge : 1 / 4 ≤ p' := by
    have := (abs_le.mp hp').2
    linarith
  have hp'_pos : 0 < p' := by linarith
  have hquot : |a' / p' - a / p| ≤ 144 * e := by
    have hid : a' / p' - a / p = ((a' - a) - (a / p) * (p' - p)) / p' := by
      field_simp
      ring
    rw [hid, abs_div, abs_of_pos hp'_pos]
    have hnum : |(a' - a) - (a / p) * (p' - p)| ≤ 36 * e := by
      calc
        |(a' - a) - (a / p) * (p' - p)|
            ≤ |a' - a| + |(a / p) * (p' - p)| := abs_sub _ _
        _ = |a - a'| + |a / p| * |p - p'| := by rw [abs_sub_comm a' a, abs_mul, abs_sub_comm p' p]
        _ ≤ 9 * e + 3 * (9 * e) :=
          add_le_add ha (mul_le_mul hratio hp' (abs_nonneg _) (by norm_num))
        _ = 36 * e := by ring
    exact (div_le_iff₀ hp'_pos).mpr (by nlinarith)
  calc
    |q - a / p| = |(q - a' / p') + (a' / p' - a / p)| := by ring_nf
    _ ≤ |q - a' / p'| + |a' / p' - a / p| := abs_add_le _ _
    _ ≤ e + 144 * e := add_le_add hround hquot
    _ ≤ 160 * e := by linarith

/-- Under the refreshed working precision 2^E ≥ 10^8 (N+1)³, child errors h ≤ 160·2⁻ᴱ
satisfy all merge and recharting preconditions (2k²δ ≤ 1/2, rechart error < 1/4,
and 9·2⁻ᴱ ≤ 1/6), closing the refreshed induction at constant error 160·2⁻ᴱ. -/
theorem refreshed_merge_closes {k N E : ℕ} (hkN : k ≤ N)
    (hE : (10 ^ 8 : ℝ) * (((N : ℝ) + 1) ^ 3) ≤ (2 : ℝ) ^ E) :
    let e : ℝ := 1 / (2 : ℝ) ^ E
    let δ : ℝ := (1 + 7 * (k : ℝ)) * (160 * e)
    2 * (k : ℝ) ^ 2 * δ ≤ 1 / 2 ∧
    4 * (k : ℝ) * (1 + 2 * (k : ℝ)) * δ < 1 / 4 ∧
    9 * e ≤ 1 / 6 ∧
    6 * (N : ℝ) ^ 2 * (160 * e) < (1 / (32 * (N : ℝ))) / 2 ∨ N = 0 := by
  dsimp only
  by_cases hN0 : N = 0
  · exact Or.inr hN0
  · left
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have hNpos : 0 < (N : ℝ) := by linarith
    have h2Epos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
    have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by
      have : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hM1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have hM3 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 3 := one_le_pow₀ hM1
    have he_tiny : 1 / (2 : ℝ) ^ E * ((10 ^ 8 : ℝ) * ((N : ℝ) + 1) ^ 3) ≤ 1 := by
      rw [one_div_mul_eq_div]
      exact (div_le_one h2Epos).mpr hE
    have h17 : 1 + 7 * (k : ℝ) ≤ 8 * ((N : ℝ) + 1) := by linarith
    have h12 : 1 + 2 * (k : ℝ) ≤ 3 * ((N : ℝ) + 1) := by linarith
    have he0 : 0 ≤ 1 / (2 : ℝ) ^ E := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hpoly : 2 * (k : ℝ) ^ 2 * (1 + 7 * (k : ℝ)) ≤ 16 * ((N : ℝ) + 1) ^ 3 := by
        calc
          2 * (k : ℝ) ^ 2 * (1 + 7 * (k : ℝ))
              ≤ 2 * ((N : ℝ) + 1) ^ 2 * (8 * ((N : ℝ) + 1)) := by gcongr
          _ = 16 * ((N : ℝ) + 1) ^ 3 := by ring
      have hbound : 2 * (k : ℝ) ^ 2 * ((1 + 7 * (k : ℝ)) * (160 * (1 / (2 : ℝ) ^ E))) ≤
          2560 * (((N : ℝ) + 1) ^ 3 * (1 / (2 : ℝ) ^ E)) := by nlinarith
      nlinarith
    · have hpoly : 4 * (k : ℝ) * (1 + 2 * (k : ℝ)) * (1 + 7 * (k : ℝ)) ≤
          96 * ((N : ℝ) + 1) ^ 3 := by
        calc
          4 * (k : ℝ) * (1 + 2 * (k : ℝ)) * (1 + 7 * (k : ℝ))
              ≤ 4 * ((N : ℝ) + 1) * (3 * ((N : ℝ) + 1)) * (8 * ((N : ℝ) + 1)) := by gcongr
          _ = 96 * ((N : ℝ) + 1) ^ 3 := by ring
      have hbound : 4 * (k : ℝ) * (1 + 2 * (k : ℝ)) *
            ((1 + 7 * (k : ℝ)) * (160 * (1 / (2 : ℝ) ^ E))) ≤
          15360 * (((N : ℝ) + 1) ^ 3 * (1 / (2 : ℝ) ^ E)) := by nlinarith
      nlinarith
    · nlinarith
    · have hN3 : (N : ℝ) ^ 3 ≤ ((N : ℝ) + 1) ^ 3 := by gcongr; linarith
      rw [div_div, lt_div_iff₀ (by positivity)]
      nlinarith

/-- Binary elimination tree for balanced row elimination. -/
inductive ElimTree where
  | leaf : ElimTree
  | merge : ElimTree → ElimTree → ElimTree

namespace ElimTree

def rank : ElimTree → ℕ
  | leaf => 1
  | merge l r => l.rank + r.rank

def height : ElimTree → ℕ
  | leaf => 0
  | merge l r => 1 + max l.height r.height

/-- Prefix-minor lookups in the leaf-only schedule (at most N per leaf). -/
def leafLookups (N : ℕ) : ElimTree → ℕ
  | leaf => N
  | merge l r => l.leafLookups N + r.leafLookups N

/-- Prefix-minor lookups in the refreshed schedule (at most k·N per node of rank k). -/
def refreshLookups (N : ℕ) : ElimTree → ℕ
  | leaf => N
  | merge l r => l.refreshLookups N + r.refreshLookups N + (l.rank + r.rank) * N

/-- Propagated entry-error bound in the leaf-only schedule with amplification factor B₀. -/
noncomputable def leafError (e B₀ : ℝ) : ElimTree → ℝ
  | leaf => 9 * e
  | merge l r => B₀ * max (l.leafError e B₀) (r.leafError e B₀)

theorem rank_pos : ∀ T : ElimTree, 0 < T.rank
  | leaf => by simp [rank]
  | merge l r => by simp [rank]; have := l.rank_pos; omega

/-- Exact leaf-only minor lookup count: r·N lookups for a tree of rank r. -/
theorem leafLookups_eq (N : ℕ) : ∀ T : ElimTree, T.leafLookups N = T.rank * N
  | leaf => by simp [leafLookups, rank]
  | merge l r => by
    simp [leafLookups, rank, l.leafLookups_eq N, r.leafLookups_eq N, Nat.add_mul]

/-- Refreshed minor lookup upper bound: at most r·N·(1 + height) lookups. -/
theorem refreshLookups_le (N : ℕ) :
    ∀ T : ElimTree, T.refreshLookups N ≤ T.rank * N * (1 + T.height)
  | leaf => by simp [refreshLookups, rank, height]
  | merge l r => by
    have hl := l.refreshLookups_le N
    have hr := r.refreshLookups_le N
    have hml : 1 + l.height ≤ 1 + max l.height r.height := Nat.add_le_add_left (le_max_left _ _) 1
    have hmr : 1 + r.height ≤ 1 + max l.height r.height := Nat.add_le_add_left (le_max_right _ _) 1
    have hl' : l.refreshLookups N ≤ l.rank * N * (1 + max l.height r.height) :=
      hl.trans (Nat.mul_le_mul_left _ hml)
    have hr' : r.refreshLookups N ≤ r.rank * N * (1 + max l.height r.height) :=
      hr.trans (Nat.mul_le_mul_left _ hmr)
    simp only [refreshLookups, rank, height]
    calc
      l.refreshLookups N + r.refreshLookups N + (l.rank + r.rank) * N
          ≤ l.rank * N * (1 + max l.height r.height) +
            r.rank * N * (1 + max l.height r.height) + (l.rank + r.rank) * N := by omega
      _ = (l.rank + r.rank) * N * (1 + (1 + max l.height r.height)) := by ring

/-- Exact height-exponential error bound for leaf-only balanced elimination:
at any tree of height h, the propagated error is at most 9·e·B₀^h and at least 9·e. -/
theorem leafError_bounds {e B₀ : ℝ} (he : 0 ≤ e) (hB : 1 ≤ B₀) :
    ∀ T : ElimTree, 9 * e ≤ T.leafError e B₀ ∧ T.leafError e B₀ ≤ 9 * e * B₀ ^ T.height
  | leaf => by simp [leafError, height]
  | merge l r => by
    have hl := l.leafError_bounds he hB
    have hr := r.leafError_bounds he hB
    have hB0 : 0 ≤ B₀ := by linarith
    have hmax_lo : 9 * e ≤ max (l.leafError e B₀) (r.leafError e B₀) :=
      hl.1.trans (le_max_left _ _)
    have hmax_hi : max (l.leafError e B₀) (r.leafError e B₀) ≤
        9 * e * B₀ ^ max l.height r.height := by
      apply max_le
      · exact hl.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB (le_max_left _ _)) (by linarith))
      · exact hr.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB (le_max_right _ _)) (by linarith))
    simp only [leafError, height]
    constructor
    · calc
        9 * e = 1 * (9 * e) := by ring
        _ ≤ B₀ * max (l.leafError e B₀) (r.leafError e B₀) :=
          mul_le_mul hB hmax_lo (by linarith) hB0
    · calc
        B₀ * max (l.leafError e B₀) (r.leafError e B₀)
            ≤ B₀ * (9 * e * B₀ ^ max l.height r.height) :=
          mul_le_mul_of_nonneg_left hmax_hi hB0
        _ = 9 * e * B₀ ^ (1 + max l.height r.height) := by
          rw [add_comm, pow_succ]; ring

/-- End-to-end leaf-only precision theorem: with B₀ = 128(N+1)³ and
2^E ≥ 10^8 (N+1)³ B₀^L, every internal node of height ≤ L satisfies the recharting
precondition 2k²δ ≤ 1/2, the post-rounding error obeys the recurrence (≤ B₀·max child),
and the root error satisfies the logarithmic graph-decoder margin 6N²d < τ/2. -/
theorem leaf_only_tree_sound {N L E : ℕ} (hN : 0 < N) (T : ElimTree)
    (hrank : T.rank ≤ N) (hheight : T.height ≤ L)
    (hE : (10 ^ 8 : ℝ) * (((N : ℝ) + 1) ^ 3) * (128 * (((N : ℝ) + 1) ^ 3)) ^ L ≤ (2 : ℝ) ^ E) :
    let e : ℝ := 1 / (2 : ℝ) ^ E
    let B₀ : ℝ := 128 * (((N : ℝ) + 1) ^ 3)
    let d : ℝ := T.leafError e B₀
    let δ : ℝ := (1 + 7 * (T.rank : ℝ)) * d
    2 * (T.rank : ℝ) ^ 2 * δ ≤ 1 / 2 ∧
    4 * (T.rank : ℝ) * (1 + 2 * (T.rank : ℝ)) * δ + e ≤ B₀ * d ∧
    d ≤ 9 / ((10 ^ 8 : ℝ) * (((N : ℝ) + 1) ^ 3)) ∧
    6 * (N : ℝ) ^ 2 * d < (1 / (32 * (N : ℝ))) / 2 := by
  dsimp only
  set e : ℝ := 1 / (2 : ℝ) ^ E
  set B₀ : ℝ := 128 * (((N : ℝ) + 1) ^ 3)
  set d : ℝ := T.leafError e B₀
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hM3 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 3 := one_le_pow₀ hM1
  have hB1 : (1 : ℝ) ≤ B₀ := by dsimp [B₀]; linarith
  have h2Epos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hbounds := T.leafError_bounds he0 hB1
  have hBL : B₀ ^ T.height ≤ B₀ ^ L := pow_le_pow_right₀ hB1 hheight
  have hbase : 10 ^ 8 * ((N : ℝ) + 1) ^ 3 * B₀ ^ T.height ≤ (2 : ℝ) ^ E := by
    calc
      10 ^ 8 * ((N : ℝ) + 1) ^ 3 * B₀ ^ T.height
          ≤ 10 ^ 8 * ((N : ℝ) + 1) ^ 3 * B₀ ^ L :=
        mul_le_mul_of_nonneg_left hBL (by positivity)
      _ ≤ (2 : ℝ) ^ E := hE
  have hd_le : d ≤ 9 / ((10 ^ 8 : ℝ) * ((N : ℝ) + 1) ^ 3) := by
    have hmul : e * B₀ ^ T.height ≤ 1 / ((10 ^ 8 : ℝ) * ((N : ℝ) + 1) ^ 3) := by
      dsimp [e]
      rw [one_div_mul_eq_div, div_le_div_iff₀ h2Epos (by positivity)]
      linarith
    calc
      d ≤ 9 * e * B₀ ^ T.height := hbounds.2
      _ = 9 * (e * B₀ ^ T.height) := by ring
      _ ≤ 9 * (1 / ((10 ^ 8 : ℝ) * ((N : ℝ) + 1) ^ 3)) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 9 / ((10 ^ 8 : ℝ) * ((N : ℝ) + 1) ^ 3) := by ring
  have hd_prod : d * ((10 ^ 8 : ℝ) * ((N : ℝ) + 1) ^ 3) ≤ 9 :=
    (le_div_iff₀ (by positivity)).mp hd_le
  have hk_le : (T.rank : ℝ) ≤ (N : ℝ) + 1 := by
    have : (T.rank : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrank
    linarith
  have hk0 : (0 : ℝ) ≤ (T.rank : ℝ) := Nat.cast_nonneg _
  have hd0 : 0 ≤ d := (by linarith : 0 ≤ 9 * e).trans hbounds.1
  refine ⟨?_, ?_, hd_le, ?_⟩
  · have hpoly : 2 * (T.rank : ℝ) ^ 2 * (1 + 7 * (T.rank : ℝ)) ≤ 16 * ((N : ℝ) + 1) ^ 3 := by
      have h17 : 1 + 7 * (T.rank : ℝ) ≤ 8 * ((N : ℝ) + 1) := by linarith
      calc
        2 * (T.rank : ℝ) ^ 2 * (1 + 7 * (T.rank : ℝ))
            ≤ 2 * ((N : ℝ) + 1) ^ 2 * (8 * ((N : ℝ) + 1)) := by gcongr
        _ = 16 * ((N : ℝ) + 1) ^ 3 := by ring
    have : 2 * (T.rank : ℝ) ^ 2 * ((1 + 7 * (T.rank : ℝ)) * d) ≤
        16 * (((N : ℝ) + 1) ^ 3 * d) := by nlinarith
    nlinarith
  · have hamp := merge_amplification_le hrank
    have he_le_d : e ≤ d := by linarith [hbounds.1]
    calc
      4 * (T.rank : ℝ) * (1 + 2 * (T.rank : ℝ)) * ((1 + 7 * (T.rank : ℝ)) * d) + e
          ≤ 4 * (T.rank : ℝ) * (1 + 2 * (T.rank : ℝ)) * (1 + 7 * (T.rank : ℝ)) * d + d := by
        linarith
      _ = (4 * (T.rank : ℝ) * (1 + 2 * (T.rank : ℝ)) * (1 + 7 * (T.rank : ℝ)) + 1) * d := by ring
      _ ≤ B₀ * d := mul_le_mul_of_nonneg_right hamp hd0
  · have hN3 : (N : ℝ) ^ 3 ≤ ((N : ℝ) + 1) ^ 3 := by gcongr; linarith
    rw [div_div, lt_div_iff₀ (by positivity)]
    nlinarith

end ElimTree

end P1.GraphCalibration

#print axioms P1.GraphCalibration.signed_price_iff
#print axioms P1.GraphCalibration.cycle_type_transfer
#print axioms P1.GraphCalibration.exchange_gain

#print axioms P1.GraphCalibration.schur_error
#print axioms P1.GraphCalibration.near_identity_solve
#print axioms P1.GraphCalibration.rechart_factor_bound
#print axioms P1.GraphCalibration.rechart_injective
#print axioms P1.GraphCalibration.rechart_error_bound
#print axioms P1.GraphCalibration.merge_amplification_le
#print axioms P1.GraphCalibration.refresh_quotient_error
#print axioms P1.GraphCalibration.refreshed_merge_closes
#print axioms P1.GraphCalibration.ElimTree.leafLookups_eq
#print axioms P1.GraphCalibration.ElimTree.refreshLookups_le
#print axioms P1.GraphCalibration.ElimTree.leaf_only_tree_sound
