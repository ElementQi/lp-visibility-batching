import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Linear-in-U height bounds for parametric affine extensions:
proves the ℓ₁-row determinant bound, linear-in-U Cramer solution height for
W x = b / q, the unqueried affine extension bound F_new = (D+2)²(A+1)^D U η⁻¹,
and the resulting O(D³ J) global range exponent (saving a factor Θ(D) over Θ(D⁴ J)). -/
namespace P1.ExtensionHeight

open scoped BigOperators Matrix

/-- Every integer determinant is bounded in absolute value by the product of its
row ℓ₁-norms (an elementary Leibniz-expansion form of Hadamard's inequality). -/
theorem det_abs_le_prod_row_l1 {m : ℕ} (W : Matrix (Fin m) (Fin m) ℤ) :
    |W.det| ≤ ∏ i : Fin m, ∑ j : Fin m, |W i j| := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hsum :
      |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, W i (σ i)| ≤
      ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, |W i (σ i)| := by
    calc
      |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, W i (σ i)|
          ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, W i (σ i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, |W i (σ i)| := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, Int.cast_id]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
  refine hsum.trans ?_
  rw [Fintype.prod_sum]
  let f : Equiv.Perm (Fin m) → (Fin m → Fin m) := fun σ => (σ : Fin m → Fin m)
  have hf : Function.Injective f := fun _ _ h => DFunLike.coe_injective h
  have himg :
      (∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, |W i (σ i)|) =
      ∑ g ∈ Finset.univ.image f, ∏ i : Fin m, |W i (g i)| := by
    rw [Finset.sum_image (fun a _ b _ h => hf h)]
  rw [himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))

private theorem int_prod_le_pow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℤ) {B : ℤ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfB : ∀ i ∈ s, f i ≤ B) :
    ∏ i ∈ s, f i ≤ B ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have haB : f a ≤ B := hfB a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
    have hsB : ∏ i ∈ s, f i ≤ B ^ s.card :=
      ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfB i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul haB hsB hs0 (ha0.trans haB)

/-- If every row of W has ℓ₁-norm at most B, then |det W| ≤ B^m. -/
theorem det_abs_le_pow_row_l1 {m : ℕ} (W : Matrix (Fin m) (Fin m) ℤ) {B : ℤ}
    (hrows : ∀ i : Fin m, ∑ j : Fin m, |W i j| ≤ B) :
    |W.det| ≤ B ^ m := by
  calc
    |W.det| ≤ ∏ i : Fin m, ∑ j : Fin m, |W i j| := det_abs_le_prod_row_l1 W
    _ ≤ B ^ (Finset.univ : Finset (Fin m)).card :=
      int_prod_le_pow Finset.univ (fun i => ∑ j, |W i j|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (fun i _ => hrows i)
    _ = B ^ m := by simp

/-- Every cofactor entry of W.adjugate has magnitude at most B^k when every row of W
has ℓ₁-norm at most B. -/
theorem adjugate_abs_le_pow {k : ℕ} (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) {B : ℤ}
    (hrows : ∀ i, ∑ j, |W i j| ≤ B) (j i : Fin (k + 1)) :
    |W.adjugate j i| ≤ B ^ k := by
  rw [Matrix.adjugate_apply]
  have hsingle : (Pi.single j (1 : ℤ) : Fin (k + 1) → ℤ) = fun l => if l = j then 1 else 0 := by
    ext l
    by_cases h : l = j
    · subst h; simp
    · simp [h]
  rw [hsingle]
  let u : Fin (k + 1) → ℤ := fun l => if l = j then 1 else 0
  have hdet := det_abs_le_prod_row_l1 (W.updateRow i u)
  have hrow_i : ∑ l : Fin (k + 1), |(W.updateRow i u) i l| = 1 := by
    simp only [Matrix.updateRow_self, u]
    have hterm : ∀ l : Fin (k + 1), |(if l = j then (1 : ℤ) else 0)| = if l = j then 1 else 0 := by
      intro l; split_ifs <;> norm_num
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    |(W.updateRow i u).det|
        ≤ ∏ r : Fin (k + 1), ∑ l : Fin (k + 1), |(W.updateRow i u) r l| := hdet
    _ = (∑ l : Fin (k + 1), |(W.updateRow i u) i l|) *
        ∏ r ∈ Finset.univ.erase i, ∑ l : Fin (k + 1), |(W.updateRow i u) r l| :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    _ = ∏ r ∈ Finset.univ.erase i, ∑ l : Fin (k + 1), |W r l| := by
      rw [hrow_i, one_mul]
      apply Finset.prod_congr rfl
      intro r hr
      have hne : r ≠ i := Finset.ne_of_mem_erase hr
      simp [Matrix.updateRow_ne hne]
    _ ≤ B ^ (Finset.univ.erase i).card :=
      int_prod_le_pow (Finset.univ.erase i) (fun r => ∑ l, |W r l|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (fun r _ => hrows r)
    _ = B ^ k := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      simp

/-- Cramer's rule numerator bound: replacing one column of W by an RHS bounded by A·U
keeps every numerator linear in U: |W.cramer b j| ≤ (k+1) A U (A+1)^k. -/
theorem cramer_abs_le {k : ℕ} (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (b : Fin (k + 1) → ℤ) {A U : ℤ} (hA : 0 ≤ A)
    (hrows : ∀ i, ∑ j, |W i j| ≤ A + 1) (hb : ∀ i, |b i| ≤ A * U) (j : Fin (k + 1)) :
    |W.cramer b j| ≤ ((k + 1 : ℕ) : ℤ) * A * U * (A + 1) ^ k := by
  rw [Matrix.cramer_eq_adjugate_mulVec]
  change |∑ i : Fin (k + 1), W.adjugate j i * b i| ≤ _
  calc
    |∑ i : Fin (k + 1), W.adjugate j i * b i|
        ≤ ∑ i : Fin (k + 1), |W.adjugate j i * b i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (k + 1), |W.adjugate j i| * |b i| := by simp only [abs_mul]
    _ ≤ ∑ _i : Fin (k + 1), (A + 1) ^ k * (A * U) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (adjugate_abs_le_pow W hrows j i) (hb i)
        (abs_nonneg _) (by positivity)
    _ = ((k + 1 : ℕ) : ℤ) * A * U * (A + 1) ^ k := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Right-hand-side height lemma for parametric linear systems:
if W is an invertible (k+1)×(k+1) integer matrix with row ℓ₁-norms ≤ A+1,
q ∈ [1, U], and |b_i| ≤ A·U, then W x = b/q has an exact rational solution
with common positive integer denominator Q = q·|det W| ≤ U·(A+1)^(k+1)
and integer numerators |p_j| ≤ (k+1)·A·U·(A+1)^k (linear in U). -/
theorem rational_system_linear_height {k : ℕ}
    (W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) (b : Fin (k + 1) → ℤ)
    {q A U : ℤ} (hdet : W.det ≠ 0) (hq0 : 0 < q) (hqU : q ≤ U) (hA : 0 ≤ A)
    (hrows : ∀ i, ∑ j, |W i j| ≤ A + 1) (hb : ∀ i, |b i| ≤ A * U) :
    ∃ (Q : ℤ) (p : Fin (k + 1) → ℤ),
      Q = q * |W.det| ∧
      0 < Q ∧
      Q ≤ U * (A + 1) ^ (k + 1) ∧
      (∀ j, |p j| ≤ ((k + 1 : ℕ) : ℤ) * A * U * (A + 1) ^ k) ∧
      (∀ i, ∑ j : Fin (k + 1), (W i j : ℚ) * ((p j : ℚ) / (Q : ℚ)) = (b i : ℚ) / (q : ℚ)) := by
  have hU0 : 0 ≤ U := by linarith
  let sgn : ℤ := if 0 < W.det then 1 else -1
  have hsgn_mul : sgn * W.det = |W.det| := by
    dsimp [sgn]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hdet)]
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  refine ⟨q * |W.det|, fun j => sgn * W.cramer b j, rfl, ?_, ?_, ?_, ?_⟩
  · exact mul_pos hq0 (abs_pos.mpr hdet)
  · exact mul_le_mul hqU (det_abs_le_pow_row_l1 W hrows) (abs_nonneg _) hU0
  · intro j
    rw [abs_mul, hsgn_abs, one_mul]
    exact cramer_abs_le W b hA hrows hb j
  · intro i
    have hcramer := congrFun (Matrix.mulVec_cramer W b) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcramer
    have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
    have hdet_ne : (|W.det| : ℚ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hdet).ne'
    have hcast :
        (∑ j : Fin (k + 1), (W i j : ℚ) * ((sgn * W.cramer b j : ℤ) : ℚ)) =
        (|W.det| : ℚ) * (b i : ℚ) := by
      have h1 : (∑ j : Fin (k + 1), W i j * (sgn * W.cramer b j)) = |W.det| * b i := by
        calc
          ∑ j : Fin (k + 1), W i j * (sgn * W.cramer b j)
              = sgn * ∑ j : Fin (k + 1), W i j * W.cramer b j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          _ = sgn * (W.det * b i) := by rw [hcramer]
          _ = (sgn * W.det) * b i := by ring
          _ = |W.det| * b i := by rw [hsgn_mul]
      exact_mod_cast h1
    calc
      ∑ j : Fin (k + 1), (W i j : ℚ) * (((sgn * W.cramer b j : ℤ) : ℚ) / ((q * |W.det| : ℤ) : ℚ))
          = (∑ j : Fin (k + 1), (W i j : ℚ) * ((sgn * W.cramer b j : ℤ) : ℚ)) /
              ((q * |W.det| : ℤ) : ℚ) := by
        simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
      _ = ((|W.det| : ℚ) * (b i : ℚ)) / ((q : ℚ) * (|W.det| : ℚ)) := by
        rw [hcast]; push_cast; rfl
      _ = (b i : ℚ) / (q : ℚ) := by field_simp

/-- Substitution into the upstream online compressor:
with k + 1 ≤ D dissociated coordinates, common denominator Q_all = η_inv · q · |det W|
simultaneously bounds the denominator, every queried coordinate, every extended coordinate,
and every unqueried affine coordinate h_u(x) = m/η_inv + ∑ s_j x_j (|s_j| ≤ 1, |m| ≤ 3 η_inv)
by F_new = (D + 2)² (A + 1)^D U η_inv. -/
theorem affine_extension_height {k D : ℕ} (hkD : k + 1 ≤ D)
    {Q A U η_inv : ℤ} {p : Fin (k + 1) → ℤ}
    (hA : 2 ≤ A) (hU : 1 ≤ U) (hη : 1 ≤ η_inv)
    (hQ0 : 0 < Q) (hQ_le : Q ≤ U * (A + 1) ^ (k + 1))
    (hp_le : ∀ j, |p j| ≤ ((k + 1 : ℕ) : ℤ) * A * U * (A + 1) ^ k)
    (s : Fin (k + 1) → ℤ) (hs : ∀ j, |s j| ≤ 1)
    (m : ℤ) (hm : |m| ≤ 3 * η_inv) :
    let F_new : ℤ := ((D + 2 : ℕ) : ℤ) ^ 2 * (A + 1) ^ D * U * η_inv
    let Q_all : ℤ := η_inv * Q
    let num : ℤ := m * Q + η_inv * ∑ j : Fin (k + 1), s j * p j
    0 < Q_all ∧
    Q_all ≤ F_new ∧
    |num| ≤ F_new ∧
    (num : ℚ) / (Q_all : ℚ) =
      (m : ℚ) / (η_inv : ℚ) + ∑ j : Fin (k + 1), (s j : ℚ) * ((p j : ℚ) / (Q : ℚ)) := by
  dsimp only
  have hA1 : 1 ≤ A + 1 := by linarith
  have hpow_le : (A + 1) ^ (k + 1) ≤ (A + 1) ^ D := pow_le_pow_right₀ hA1 hkD
  have hpow_step : A * (A + 1) ^ k ≤ (A + 1) ^ D := by
    calc
      A * (A + 1) ^ k ≤ (A + 1) * (A + 1) ^ k := by gcongr; linarith
      _ = (A + 1) ^ (k + 1) := by rw [pow_succ']
      _ ≤ (A + 1) ^ D := hpow_le
  have hQ_D : Q ≤ U * (A + 1) ^ D := hQ_le.trans (mul_le_mul_of_nonneg_left hpow_le (by linarith))
  have hD_cast : ((k + 1 : ℕ) : ℤ) ≤ (D : ℤ) := by exact_mod_cast hkD
  have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
  have hD2_ge : (1 : ℤ) ≤ ((D + 2 : ℕ) : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ ((D + 2 : ℕ) : ℤ) := by omega
    nlinarith
  refine ⟨mul_pos (by linarith) hQ0, ?_, ?_, ?_⟩
  · calc
      η_inv * Q ≤ η_inv * (U * (A + 1) ^ D) := mul_le_mul_of_nonneg_left hQ_D (by linarith)
      _ = 1 * ((A + 1) ^ D * U * η_inv) := by ring
      _ ≤ ((D + 2 : ℕ) : ℤ) ^ 2 * ((A + 1) ^ D * U * η_inv) :=
        mul_le_mul_of_nonneg_right hD2_ge (by positivity)
      _ = ((D + 2 : ℕ) : ℤ) ^ 2 * (A + 1) ^ D * U * η_inv := by ring
  · have hsum_p : |∑ j : Fin (k + 1), s j * p j| ≤ (D : ℤ) ^ 2 * (A + 1) ^ D * U := by
      calc
        |∑ j : Fin (k + 1), s j * p j|
            ≤ ∑ j : Fin (k + 1), |s j * p j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin (k + 1), |s j| * |p j| := by simp only [abs_mul]
        _ ≤ ∑ _j : Fin (k + 1), (D : ℤ) * (A + 1) ^ D * U := by
          apply Finset.sum_le_sum
          intro j _
          have hpj : |p j| ≤ (D : ℤ) * (A + 1) ^ D * U := by
            calc
              |p j| ≤ ((k + 1 : ℕ) : ℤ) * A * U * (A + 1) ^ k := hp_le j
              _ = ((k + 1 : ℕ) : ℤ) * (A * (A + 1) ^ k) * U := by ring
              _ ≤ (D : ℤ) * (A + 1) ^ D * U := by gcongr
          calc
            |s j| * |p j| ≤ 1 * ((D : ℤ) * (A + 1) ^ D * U) :=
              mul_le_mul (hs j) hpj (abs_nonneg _) (by positivity)
            _ = (D : ℤ) * (A + 1) ^ D * U := one_mul _
        _ = ((k + 1 : ℕ) : ℤ) * ((D : ℤ) * (A + 1) ^ D * U) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (D : ℤ) * ((D : ℤ) * (A + 1) ^ D * U) :=
          mul_le_mul_of_nonneg_right hD_cast (by positivity)
        _ = (D : ℤ) ^ 2 * (A + 1) ^ D * U := by ring
    have hD2_poly : (D : ℤ) ^ 2 + 3 ≤ ((D + 2 : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
    have hη_pos : 0 < η_inv := by linarith
    calc
      |m * Q + η_inv * ∑ j : Fin (k + 1), s j * p j|
          ≤ |m * Q| + |η_inv * ∑ j : Fin (k + 1), s j * p j| := abs_add_le _ _
      _ = |m| * Q + η_inv * |∑ j : Fin (k + 1), s j * p j| := by
        rw [abs_mul, abs_mul, abs_of_pos hQ0, abs_of_pos hη_pos]
      _ ≤ (3 * η_inv) * (U * (A + 1) ^ D) + η_inv * ((D : ℤ) ^ 2 * (A + 1) ^ D * U) :=
        add_le_add (mul_le_mul hm hQ_D hQ0.le (by linarith))
          (mul_le_mul_of_nonneg_left hsum_p (by linarith))
      _ = ((D : ℤ) ^ 2 + 3) * ((A + 1) ^ D * U * η_inv) := by ring
      _ ≤ ((D + 2 : ℕ) : ℤ) ^ 2 * ((A + 1) ^ D * U * η_inv) :=
        mul_le_mul_of_nonneg_right hD2_poly (by positivity)
      _ = ((D + 2 : ℕ) : ℤ) ^ 2 * (A + 1) ^ D * U * η_inv := by ring
  · have hη_ne : (η_inv : ℚ) ≠ 0 := by exact_mod_cast (show η_inv ≠ 0 by linarith)
    have hQ_ne : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ0.ne'
    have hsum_cast :
        ((∑ j : Fin (k + 1), s j * p j : ℤ) : ℚ) / (Q : ℚ) =
        ∑ j : Fin (k + 1), (s j : ℚ) * ((p j : ℚ) / (Q : ℚ)) := by
      push_cast
      simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [← hsum_cast]
    push_cast
    field_simp

/-- Cubic-in-D global range exponent: substituting the compressor schedule
η_inv ≤ 2^(c₁ J), A + 1 ≤ 2^(c₂ J), U ≤ 2^(c₃ D³ J) into F_new = (D+2)²(A+1)^D U η_inv
yields F_new ≤ 2^((c₁ + c₂ + c₃ + 6) D³ J), establishing log F_new = O(D³ J)
instead of the published Θ(D⁴ J). -/
theorem extension_range_cubic_exponent {D J c₁ c₂ c₃ : ℕ}
    (hD : 1 ≤ D) (hJ : 1 ≤ J)
    {A U η_inv : ℕ}
    (hη : η_inv ≤ 2 ^ (c₁ * J))
    (hA : A + 1 ≤ 2 ^ (c₂ * J))
    (hU : U ≤ 2 ^ (c₃ * D ^ 3 * J)) :
    (D + 2) ^ 2 * (A + 1) ^ D * U * η_inv ≤ 2 ^ ((c₁ + c₂ + c₃ + 6) * D ^ 3 * J) := by
  have hD2 : (D + 2) ^ 2 ≤ 2 ^ (6 * D) := by
    have hlin : D + 2 ≤ 2 ^ (3 * D) := by
      calc
        D + 2 ≤ 3 * D := by omega
        _ ≤ 2 ^ (3 * D) := (Nat.lt_two_pow_self (n := 3 * D)).le
    calc
      (D + 2) ^ 2 ≤ (2 ^ (3 * D)) ^ 2 := Nat.pow_le_pow_left hlin 2
      _ = 2 ^ (6 * D) := by rw [← pow_mul]; ring_nf
  have hAD : (A + 1) ^ D ≤ 2 ^ (c₂ * J * D) := by
    calc
      (A + 1) ^ D ≤ (2 ^ (c₂ * J)) ^ D := Nat.pow_le_pow_left hA D
      _ = 2 ^ (c₂ * J * D) := by rw [← pow_mul]
  have hD_le_D3 : D ≤ D ^ 3 := by
    calc
      D = D ^ 1 := (pow_one D).symm
      _ ≤ D ^ 3 := Nat.pow_le_pow_right hD (by decide)
  have h1_le_D3 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD
  have hexp : 6 * D + c₂ * J * D + c₃ * D ^ 3 * J + c₁ * J ≤
      (c₁ + c₂ + c₃ + 6) * D ^ 3 * J := by
    have h1 : 6 * D ≤ 6 * D ^ 3 * J := by
      calc
        6 * D ≤ 6 * D ^ 3 := Nat.mul_le_mul_left 6 hD_le_D3
        _ = 6 * D ^ 3 * 1 := (mul_one _).symm
        _ ≤ 6 * D ^ 3 * J := Nat.mul_le_mul_left _ hJ
    have h2 : c₂ * J * D ≤ c₂ * D ^ 3 * J := by
      calc
        c₂ * J * D = c₂ * D * J := by ring
        _ ≤ c₂ * D ^ 3 * J := Nat.mul_le_mul_right J (Nat.mul_le_mul_left c₂ hD_le_D3)
    have h3 : c₁ * J ≤ c₁ * D ^ 3 * J := by
      calc
        c₁ * J = c₁ * 1 * J := by ring
        _ ≤ c₁ * D ^ 3 * J := Nat.mul_le_mul_right J (Nat.mul_le_mul_left c₁ h1_le_D3)
    have hrhs : (c₁ + c₂ + c₃ + 6) * D ^ 3 * J =
        6 * D ^ 3 * J + c₂ * D ^ 3 * J + c₃ * D ^ 3 * J + c₁ * D ^ 3 * J := by ring
    omega
  calc
    (D + 2) ^ 2 * (A + 1) ^ D * U * η_inv
        ≤ 2 ^ (6 * D) * 2 ^ (c₂ * J * D) * 2 ^ (c₃ * D ^ 3 * J) * 2 ^ (c₁ * J) := by
      gcongr
    _ = 2 ^ (6 * D + c₂ * J * D + c₃ * D ^ 3 * J + c₁ * J) := by
      simp only [pow_add]
    _ ≤ 2 ^ ((c₁ + c₂ + c₃ + 6) * D ^ 3 * J) := Nat.pow_le_pow_right (by decide) hexp

end P1.ExtensionHeight

#print axioms P1.ExtensionHeight.det_abs_le_prod_row_l1
#print axioms P1.ExtensionHeight.det_abs_le_pow_row_l1
#print axioms P1.ExtensionHeight.cramer_abs_le
#print axioms P1.ExtensionHeight.rational_system_linear_height
#print axioms P1.ExtensionHeight.affine_extension_height
#print axioms P1.ExtensionHeight.extension_range_cubic_exponent
