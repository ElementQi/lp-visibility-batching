import BatchedVisibility
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sharp precision lower bounds for visibility pricing representations:
1. Ω(log N) bits on bounded complementary graph charts.
2. Ω(N) bits on sign-identical ordered paired triangular arrays (exponential separation).
3. Ω(log² N) bits on the normalized leaf transcript of balanced elimination (staircase family). -/
namespace P1.PrecisionSeparation

noncomputable section

open scoped BigOperators
open P1.BatchedVisibility

/-- Exact agreement of signs, including zeros. -/
def SameSign (x y : ℝ) : Prop :=
  (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0)

theorem sameSign_refl (x : ℝ) : SameSign x x := ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem sameSign_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : SameSign x y :=
  ⟨⟨fun _ => hy, fun _ => hx⟩,
   ⟨fun h => absurd h (not_lt.mpr hx.le), fun h => absurd h (not_lt.mpr hy.le)⟩,
   ⟨fun h => absurd h hx.ne', fun h => absurd h hy.ne'⟩⟩

theorem sameSign_of_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) : SameSign x y :=
  ⟨⟨fun h => absurd h (not_lt.mpr hx.le), fun h => absurd h (not_lt.mpr hy.le)⟩,
   ⟨fun _ => hy, fun _ => hx⟩,
   ⟨fun h => absurd h hx.ne, fun h => absurd h hy.ne⟩⟩

/-! ### 1. Ω(log N) lower bound on bounded complementary graph charts -/

/-- The rank-2 graph block on d = k + k free columns with parameter h. -/
def sepGraph (k : ℕ) (h : ℝ) : Fin 2 → Fin (k + k) → ℝ :=
  fun i j =>
    Fin.addCases
      (fun _ => if i.val = 0 then -1 / (2 * (k : ℝ)) else h / (2 * (k : ℝ)))
      (fun _ => if i.val = 0 then h / (2 * (k : ℝ)) else -1 / (2 * (k : ℝ)))
      j

/-- Matching Ω(log N) precision lower bound for bounded complementary graphs:
for every even d = 2k ≥ 2 (N = d + 2), the charts at h = 5/4 and h = 1/4 are bounded
by 1, have identical entry signs, lie within 1/(2d) of their midpoint, yet demand
opposite mandatory labels at coordinate 0. -/
theorem graph_precision_lower_bound (k : ℕ) (hk : 0 < k) :
    let Mpos := sepGraph k (5 / 4)
    let Mneg := sepGraph k (1 / 4)
    let mid : Fin 2 → Fin (k + k) → ℝ := fun i j => (Mpos i j + Mneg i j) / 2
    (∀ i j, |Mpos i j| ≤ 1 ∧ |Mneg i j| ≤ 1) ∧
    (∀ i j, SameSign (Mpos i j) (Mneg i j)) ∧
    (∀ i j, |Mpos i j - mid i j| ≤ 1 / (4 * (k : ℝ)) ∧
            |Mneg i j - mid i j| ≤ 1 / (4 * (k : ℝ))) ∧
    (∃ a : Point 2, Boxed 0 1 (graphPoint Mpos a) ∧
      1 / 3 ≤ graphPoint Mpos a ⟨0, by omega⟩) ∧
    (∃ b : Point (k + k), Boxed 0 1 (polarPoint Mneg b) ∧
      1 / 3 ≤ polarPoint Mneg b ⟨0, by omega⟩) := by
  dsimp only
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2kpos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have hdiff_pos :
      |5 / 4 / (2 * (k : ℝ)) - (5 / 4 / (2 * (k : ℝ)) + 1 / 4 / (2 * (k : ℝ))) / 2| ≤
      1 / (4 * (k : ℝ)) := by
    have h : 5 / 4 / (2 * (k : ℝ)) - (5 / 4 / (2 * (k : ℝ)) + 1 / 4 / (2 * (k : ℝ))) / 2 =
        1 / (4 * (k : ℝ)) := by field_simp; ring
    rw [h, abs_of_pos (by positivity)]
  have hdiff_neg :
      |1 / 4 / (2 * (k : ℝ)) - (5 / 4 / (2 * (k : ℝ)) + 1 / 4 / (2 * (k : ℝ))) / 2| ≤
      1 / (4 * (k : ℝ)) := by
    have h : 1 / 4 / (2 * (k : ℝ)) - (5 / 4 / (2 * (k : ℝ)) + 1 / 4 / (2 * (k : ℝ))) / 2 =
        -(1 / (4 * (k : ℝ))) := by field_simp; ring
    rw [h, abs_neg, abs_of_pos (by positivity)]
  have hdiff_zero :
      |-1 / (2 * (k : ℝ)) - (-1 / (2 * (k : ℝ)) + -1 / (2 * (k : ℝ))) / 2| ≤
      1 / (4 * (k : ℝ)) := by
    have h : -1 / (2 * (k : ℝ)) - (-1 / (2 * (k : ℝ)) + -1 / (2 * (k : ℝ))) / 2 = 0 := by ring
    rw [h, abs_zero]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
    · simp only [sepGraph, Fin.addCases_left, Fin.addCases_right]
      split_ifs <;>
      · constructor <;>
        · rw [abs_le]
          constructor <;>
          · first
            | exact (le_div_iff₀ h2kpos).mpr (by linarith)
            | exact (div_le_iff₀ h2kpos).mpr (by linarith)
  · intro i j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · simp only [sepGraph, Fin.addCases_left]
      split_ifs
      · exact sameSign_refl _
      · exact sameSign_of_pos (by positivity) (by positivity)
    · simp only [sepGraph, Fin.addCases_right]
      split_ifs
      · exact sameSign_of_pos (by positivity) (by positivity)
      · exact sameSign_refl _
  · intro i j
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · simp only [sepGraph, Fin.addCases_left]
      split_ifs
      · exact ⟨hdiff_zero, hdiff_zero⟩
      · exact ⟨hdiff_pos, hdiff_neg⟩
    · simp only [sepGraph, Fin.addCases_right]
      split_ifs
      · exact ⟨hdiff_pos, hdiff_neg⟩
      · exact ⟨hdiff_zero, hdiff_zero⟩
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp [graphPoint]
      · simp only [graphPoint, Fin.addCases_right, Fin.sum_univ_two, one_mul]
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j <;>
        · simp only [sepGraph, Fin.addCases_left, Fin.addCases_right, Fin.val_zero, Fin.val_one,
            ite_true, one_ne_zero, ite_false]
          have hval : -1 / (2 * (k : ℝ)) + 5 / 4 / (2 * (k : ℝ)) = 1 / (8 * (k : ℝ)) := by
            field_simp; ring
          have hval' : 5 / 4 / (2 * (k : ℝ)) + -1 / (2 * (k : ℝ)) = 1 / (8 * (k : ℝ)) := by
            field_simp; ring
          first | rw [hval] | rw [hval']
          exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    · change 1 / 3 ≤ graphPoint (sepGraph k (5 / 4)) (fun _ => 1) (Fin.castAdd (k + k) ⟨0, by omega⟩)
      simp only [graphPoint, Fin.addCases_left]
      norm_num
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp only [polarPoint, Fin.addCases_left, mul_one, Fin.sum_univ_add]
        simp only [sepGraph, Fin.addCases_left, Fin.addCases_right, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        split_ifs
        · have hval : -((k : ℝ) * (-1 / (2 * (k : ℝ))) + (k : ℝ) * (1 / 4 / (2 * (k : ℝ)))) =
              3 / 8 := by field_simp; ring
          rw [hval]; norm_num
        · have hval : -((k : ℝ) * (1 / 4 / (2 * (k : ℝ))) + (k : ℝ) * (-1 / (2 * (k : ℝ)))) =
              3 / 8 := by field_simp; ring
          rw [hval]; norm_num
      · simp [polarPoint]
    · change 1 / 3 ≤ polarPoint (sepGraph k (1 / 4)) (fun _ => 1) (Fin.castAdd (k + k) ⟨0, by omega⟩)
      simp only [polarPoint, Fin.addCases_left, mul_one, Fin.sum_univ_add,
        sepGraph, Fin.addCases_right, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hval : -((k : ℝ) * (-1 / (2 * (k : ℝ))) + (k : ℝ) * (1 / 4 / (2 * (k : ℝ)))) =
          3 / 8 := by field_simp; ring
      rw [hval]; norm_num

/-! ### 2. Ω(N) exponential precision separation for ordered paired triangular arrays -/

/-- Dyadic weights a_i = 2^(-min(i, m-2)) for i ∈ Fin m. -/
def triWeight (m : ℕ) (i : Fin m) : ℝ :=
  (1 / 2 : ℝ) ^ (min i.val (m - 2))

/-- Unit upper triangular matrix with -1 strictly above the diagonal. -/
def triU (m : ℕ) (i j : Fin m) : ℝ :=
  if i.val = j.val then 1 else if i.val < j.val then -1 else 0

/-- Base offset matrix M₀ for the triangular separation family. -/
def triM0 (m : ℕ) (hm : 0 < m) (i j : Fin m) : ℝ :=
  if j.val = m - 1 then 2 * triWeight m i * triWeight m ⟨m - 1, by omega⟩
  else if i.val = m - 1 then -2 * triWeight m ⟨m - 1, by omega⟩ * triWeight m j
  else 0

/-- Complementary graph block M^± = M₀ ± a aᵀ (s = 1 or s = -1). -/
def triM (m : ℕ) (hm : 0 < m) (s : ℝ) (i j : Fin m) : ℝ :=
  triM0 m hm i j + s * triWeight m i * triWeight m j

/-- Positive nonpivot block U M^± of the ordered paired triangular array. -/
def triPosBlock (m : ℕ) (hm : 0 < m) (s : ℝ) (i j : Fin m) : ℝ :=
  ∑ k : Fin m, triU m i k * triM m hm s k j

/-- Polar nonpivot block U (-(M^±)ᵀ) of the ordered paired triangular array. -/
def triPolBlock (m : ℕ) (hm : 0 < m) (s : ℝ) (i j : Fin m) : ℝ :=
  ∑ k : Fin m, triU m i k * (-triM m hm s j k)

private theorem triWeight_pos (m : ℕ) (i : Fin m) : 0 < triWeight m i := by
  unfold triWeight; positivity

private theorem triWeight_le_one (m : ℕ) (i : Fin m) : triWeight m i ≤ 1 := by
  unfold triWeight
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem triWeight_last (m : ℕ) (hm : 2 ≤ m) :
    triWeight m ⟨m - 1, by omega⟩ = (1 / 2 : ℝ) ^ (m - 2) := by
  unfold triWeight
  have : min (m - 1) (m - 2) = m - 2 := by omega
  simp [this]

private theorem triWeight_tail_sum (m : ℕ) (hm : 2 ≤ m) :
    ∀ t : ℕ, t ≤ m - 1 →
      ∑ k : Fin m, (if m - 1 - t < k.val then triWeight m k else 0) =
        if t = 0 then 0 else (1 / 2 : ℝ) ^ (m - 1 - t) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.sub_zero, ite_true]
    apply Finset.sum_eq_zero
    intro k _
    have : ¬ m - 1 < k.val := by omega
    simp [this]
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    simp only [Nat.succ_ne_zero, ite_false]
    let piv : Fin m := ⟨m - 1 - t, by omega⟩
    have hsplit : ∀ k : Fin m,
        (if m - 1 - (t + 1) < k.val then triWeight m k else 0) =
        (if k = piv then triWeight m k else 0) +
        (if m - 1 - t < k.val then triWeight m k else 0) := by
      intro k
      by_cases h1 : k = piv
      · subst h1
        have ha : m - 1 - (t + 1) < piv.val := by dsimp [piv]; omega
        have hb : ¬ m - 1 - t < piv.val := by dsimp [piv]; omega
        simp [ha, hb]
      · have hne : k.val ≠ m - 1 - t := fun hv => h1 (Fin.ext hv)
        have hiff : m - 1 - (t + 1) < k.val ↔ m - 1 - t < k.val := by omega
        simp [h1, hiff]
    simp_rw [hsplit, Finset.sum_add_distrib, hprev]
    have hpiv_sum : (∑ k : Fin m, if k = piv then triWeight m k else 0) = triWeight m piv := by
      simp
    rw [hpiv_sum]
    cases t with
    | zero =>
      simp only [Nat.sub_zero, ite_true, add_zero]
      have : piv = ⟨m - 1, by omega⟩ := rfl
      rw [this, triWeight_last m hm]
      have hsub : m - 1 - 1 = m - 2 := by omega
      rw [hsub]
    | succ t' =>
      simp only [Nat.succ_ne_zero, ite_false]
      have hmin : min piv.val (m - 2) = m - 1 - (t' + 1) := by dsimp [piv]; omega
      have hpw : triWeight m piv = (1 / 2 : ℝ) ^ (m - 1 - (t' + 1)) := by
        unfold triWeight; rw [hmin]
      rw [hpw]
      have hexp : m - 1 - (t' + 1) = (m - 1 - (t' + 2)) + 1 := by omega
      rw [hexp, pow_succ]
      ring

private theorem triU_mul_triWeight (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    ∑ k : Fin m, triU m i k * triWeight m k =
      if i.val = m - 1 then (1 / 2 : ℝ) ^ (m - 2) else 0 := by
  have hsplit : ∀ k : Fin m,
      triU m i k * triWeight m k =
      (if k = i then triWeight m k else 0) -
      (if i.val < k.val then triWeight m k else 0) := by
    intro k
    unfold triU
    by_cases h1 : i.val = k.val
    · have heq : k = i := Fin.ext h1.symm
      simp [h1, heq]
    · have hne : k ≠ i := fun h => h1 (congrArg Fin.val h).symm
      by_cases h2 : i.val < k.val
      · simp [h1, hne, h2]
      · simp [h1, hne, h2]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hself : (∑ k : Fin m, if k = i then triWeight m k else 0) = triWeight m i := by simp
  rw [hself]
  have htail := triWeight_tail_sum m hm (m - 1 - i.val) (by omega)
  have hsub : m - 1 - (m - 1 - i.val) = i.val := by omega
  rw [hsub] at htail
  rw [htail]
  by_cases hi : i.val = m - 1
  · have hzero : m - 1 - i.val = 0 := by omega
    rw [hzero]
    simp only [hi, ite_true, sub_zero]
    have : i = ⟨m - 1, by omega⟩ := Fin.ext hi
    rw [this, triWeight_last m hm]
  · have hnz : m - 1 - i.val ≠ 0 := by omega
    simp only [hi, ite_false, hnz]
    unfold triWeight
    have hmin : min i.val (m - 2) = i.val := by omega
    rw [hmin, sub_self]

private theorem triU_mul_lastIndicator (m : ℕ) (hm : 2 ≤ m) (i : Fin m) (c : ℝ) :
    ∑ k : Fin m, triU m i k * (if k.val = m - 1 then c else 0) =
      if i.val = m - 1 then c else -c := by
  let last : Fin m := ⟨m - 1, by omega⟩
  have hterm : ∀ k : Fin m,
      triU m i k * (if k.val = m - 1 then c else 0) =
      if k = last then triU m i last * c else 0 := by
    intro k
    by_cases h : k = last
    · subst h; simp [last]
    · have hne : k.val ≠ m - 1 := fun hv => h (Fin.ext hv)
      simp [h, hne]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold triU
  dsimp [last]
  by_cases hi : i.val = m - 1
  · simp [hi]
  · have hlt : i.val < m - 1 := by omega
    simp [hi, hlt]

private theorem triPosBlock_eq (m : ℕ) (hm : 2 ≤ m) (s : ℝ) (i j : Fin m) :
    triPosBlock m (by omega) s i j =
      if i.val = m - 1 then
        if j.val = m - 1 then (2 + s) * ((1 / 2 : ℝ) ^ (m - 2)) ^ 2
        else (-2 + s) * (1 / 2 : ℝ) ^ (m - 2) * triWeight m j
      else
        if j.val = m - 1 then 0
        else 2 * (1 / 2 : ℝ) ^ (m - 2) * triWeight m j := by
  unfold triPosBlock triM triM0
  have h1 : ∀ k : Fin m,
      triU m i k * ((if j.val = m - 1 then 2 * triWeight m k * triWeight m ⟨m - 1, by omega⟩
        else if k.val = m - 1 then -2 * triWeight m ⟨m - 1, by omega⟩ * triWeight m j else 0) +
        s * triWeight m k * triWeight m j) =
      (if j.val = m - 1 then
        (2 * triWeight m ⟨m - 1, by omega⟩) * (triU m i k * triWeight m k)
      else
        triU m i k * (if k.val = m - 1 then
          -2 * triWeight m ⟨m - 1, by omega⟩ * triWeight m j else 0)) +
      (s * triWeight m j) * (triU m i k * triWeight m k) := by
    intro k
    by_cases hj : j.val = m - 1
    · simp only [hj, ite_true]; ring
    · by_cases hk : k.val = m - 1 <;> simp [hj, hk] <;> ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hj : j.val = m - 1
  · simp only [hj, ite_true, ← Finset.mul_sum, triU_mul_triWeight m hm i,
      triWeight_last m hm]
    by_cases hi : i.val = m - 1
    · simp only [hi, ite_true]
      have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext hj
      rw [hjeq, triWeight_last m hm]
      ring
    · simp [hi]
  · simp only [hj, ite_false, triU_mul_lastIndicator m hm i, triU_mul_triWeight m hm i,
      triWeight_last m hm]
    by_cases hi : i.val = m - 1
    · simp only [hi, ite_true]; ring
    · simp only [hi, ite_false]; ring

private theorem triPolBlock_eq (m : ℕ) (hm : 2 ≤ m) (s : ℝ) (i j : Fin m) :
    triPolBlock m (by omega) s i j =
      if i.val = m - 1 then
        (-2 - s) * (1 / 2 : ℝ) ^ (m - 2) * triWeight m j
      else
        if j.val = m - 1 then 4 * ((1 / 2 : ℝ) ^ (m - 2)) ^ 2
        else 2 * (1 / 2 : ℝ) ^ (m - 2) * triWeight m j := by
  unfold triPolBlock triM triM0
  by_cases hj : j.val = m - 1
  · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext hj
    have hterm : ∀ k : Fin m,
        triU m i k * -((if k.val = m - 1 then
          2 * triWeight m j * triWeight m ⟨m - 1, by omega⟩
          else if j.val = m - 1 then
            -2 * triWeight m ⟨m - 1, by omega⟩ * triWeight m k else 0) +
          s * triWeight m j * triWeight m k) =
        (2 * triWeight m ⟨m - 1, by omega⟩) * (triU m i k * triWeight m k) +
        triU m i k * (if k.val = m - 1 then
          -4 * triWeight m ⟨m - 1, by omega⟩ * triWeight m ⟨m - 1, by omega⟩ else 0) +
        (-s * triWeight m j) * (triU m i k * triWeight m k) := by
      intro k
      by_cases hk : k.val = m - 1
      · have hkeq : k = ⟨m - 1, by omega⟩ := Fin.ext hk
        simp only [ite_true, hjeq, hkeq]
        ring
      · simp only [hk, hj, ite_false, ite_true]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      triU_mul_triWeight m hm i, triU_mul_lastIndicator m hm i, hjeq, triWeight_last m hm]
    by_cases hi : i.val = m - 1
    · simp only [hi, ite_true]; ring
    · simp only [hi, ite_false, ite_true]; ring
  · have hterm : ∀ k : Fin m,
        triU m i k * -((if k.val = m - 1 then
          2 * triWeight m j * triWeight m ⟨m - 1, by omega⟩
          else if j.val = m - 1 then
            -2 * triWeight m ⟨m - 1, by omega⟩ * triWeight m k else 0) +
          s * triWeight m j * triWeight m k) =
        triU m i k * (if k.val = m - 1 then
          -2 * triWeight m j * triWeight m ⟨m - 1, by omega⟩ else 0) +
        (-s * triWeight m j) * (triU m i k * triWeight m k) := by
      intro k
      by_cases hk : k.val = m - 1 <;> simp [hk, hj] <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      triU_mul_lastIndicator m hm i, triU_mul_triWeight m hm i, triWeight_last m hm]
    by_cases hi : i.val = m - 1
    · simp only [hi, ite_true]; ring
    · simp only [hi, hj, ite_false]; ring

/-- Exponential precision separation for the ordered paired triangular representation:
for every m ≥ 5 (N = 2m), the two paired triangular arrays U[I | M⁺], U[-(M⁺)ᵀ | I]
and U[I | M⁻], U[-(M⁻)ᵀ | I] have all entries in [-1, 1], identical signs including zeros,
midpoint distance at most 2^(2-m), yet demand opposite mandatory labels at coordinate 0. -/
theorem triangular_precision_lower_bound (m : ℕ) (hm : 5 ≤ m) :
    let hm0 : 0 < m := by omega
    let Mpos := triM m hm0 1
    let Mneg := triM m hm0 (-1)
    let Ppos := triPosBlock m hm0 1
    let Pneg := triPosBlock m hm0 (-1)
    let Qpos := triPolBlock m hm0 1
    let Qneg := triPolBlock m hm0 (-1)
    let Pmid : Fin m → Fin m → ℝ := fun i j => (Ppos i j + Pneg i j) / 2
    let Qmid : Fin m → Fin m → ℝ := fun i j => (Qpos i j + Qneg i j) / 2
    (∀ i j, |triU m i j| ≤ 1 ∧ |Ppos i j| ≤ 1 ∧ |Pneg i j| ≤ 1 ∧
            |Qpos i j| ≤ 1 ∧ |Qneg i j| ≤ 1) ∧
    (∀ i j, SameSign (Ppos i j) (Pneg i j) ∧ SameSign (Qpos i j) (Qneg i j)) ∧
    (∀ i j, |Ppos i j - Pmid i j| ≤ (1 / 2 : ℝ) ^ (m - 2) ∧
            |Pneg i j - Pmid i j| ≤ (1 / 2 : ℝ) ^ (m - 2) ∧
            |Qpos i j - Qmid i j| ≤ (1 / 2 : ℝ) ^ (m - 2) ∧
            |Qneg i j - Qmid i j| ≤ (1 / 2 : ℝ) ^ (m - 2)) ∧
    (∃ a : Point m, Boxed 0 1 (graphPoint Mpos a) ∧
      1 / 3 ≤ graphPoint Mpos a ⟨0, by omega⟩) ∧
    (∃ b : Point m, Boxed 0 1 (polarPoint Mneg b) ∧
      1 / 3 ≤ polarPoint Mneg b ⟨0, by omega⟩) := by
  dsimp only
  have hm2 : 2 ≤ m := by omega
  set eps : ℝ := (1 / 2 : ℝ) ^ (m - 2)
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have heps_le : eps ≤ 1 / 8 := by
    have h3 : 3 ≤ m - 2 := by omega
    calc
      eps = (1 / 2 : ℝ) ^ (m - 2) := rfl
      _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
      _ = 1 / 8 := by norm_num
  have heps_sq : eps ^ 2 ≤ 1 / 64 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hw0 := triWeight_pos m j
    have hw1 := triWeight_le_one m j
    have hU : |triU m i j| ≤ 1 := by
      unfold triU; split_ifs <;> norm_num
    rw [triPosBlock_eq m hm2 1 i j, triPosBlock_eq m hm2 (-1) i j,
        triPolBlock_eq m hm2 1 i j, triPolBlock_eq m hm2 (-1) i j]
    refine ⟨hU, ?_, ?_, ?_, ?_⟩
    · by_cases hi : i.val = m - 1 <;> by_cases hj : j.val = m - 1 <;>
        simp only [hi, hj, ite_true, ite_false] <;> rw [abs_le] <;> constructor <;> nlinarith
    · by_cases hi : i.val = m - 1 <;> by_cases hj : j.val = m - 1 <;>
        simp only [hi, hj, ite_true, ite_false] <;> rw [abs_le] <;> constructor <;> nlinarith
    · by_cases hi : i.val = m - 1 <;> by_cases hj : j.val = m - 1 <;>
        simp only [hi, hj, ite_true, ite_false] <;> rw [abs_le] <;> constructor <;> nlinarith
    · by_cases hi : i.val = m - 1 <;> by_cases hj : j.val = m - 1 <;>
        simp only [hi, hj, ite_true, ite_false] <;> rw [abs_le] <;> constructor <;> nlinarith
  · intro i j
    have hw0 := triWeight_pos m j
    rw [triPosBlock_eq m hm2 1 i j, triPosBlock_eq m hm2 (-1) i j,
        triPolBlock_eq m hm2 1 i j, triPolBlock_eq m hm2 (-1) i j]
    constructor
    · by_cases hi : i.val = m - 1
      · by_cases hj : j.val = m - 1
        · simp only [hi, hj, ite_true]
          exact sameSign_of_pos (by nlinarith) (by nlinarith)
        · simp only [hi, hj, ite_true, ite_false]
          exact sameSign_of_neg (by nlinarith) (by nlinarith)
      · simp only [hi, ite_false]; exact sameSign_refl _
    · by_cases hi : i.val = m - 1
      · simp only [hi, ite_true]
        exact sameSign_of_neg (by nlinarith) (by nlinarith)
      · simp only [hi, ite_false]; exact sameSign_refl _
  · intro i j
    have hw0 := triWeight_pos m j
    have hw1 := triWeight_le_one m j
    rw [triPosBlock_eq m hm2 1 i j, triPosBlock_eq m hm2 (-1) i j,
        triPolBlock_eq m hm2 1 i j, triPolBlock_eq m hm2 (-1) i j]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hi : i.val = m - 1 <;> by_cases hj : j.val = m - 1 <;>
        simp only [hi, hj, ite_true, ite_false] <;> rw [abs_le] <;> constructor <;> nlinarith
    · by_cases hi : i.val = m - 1 <;> by_cases hj : j.val = m - 1 <;>
        simp only [hi, hj, ite_true, ite_false] <;> rw [abs_le] <;> constructor <;> nlinarith
    · by_cases hi : i.val = m - 1 <;> by_cases hj : j.val = m - 1 <;>
        simp only [hi, hj, ite_true, ite_false] <;> rw [abs_le] <;> constructor <;> nlinarith
    · by_cases hi : i.val = m - 1 <;> by_cases hj : j.val = m - 1 <;>
        simp only [hi, hj, ite_true, ite_false] <;> rw [abs_le] <;> constructor <;> nlinarith
  · let e0 : Point m := fun i => if i.val = 0 then 1 else 0
    refine ⟨e0, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp only [graphPoint, Fin.addCases_left, e0]
        split_ifs <;> norm_num
      · simp only [graphPoint, Fin.addCases_right, e0]
        have hsum : (∑ k : Fin m, (if k.val = 0 then (1 : ℝ) else 0) * triM m (by omega) 1 k j) =
            triM m (by omega) 1 ⟨0, by omega⟩ j := by
          have : ∀ k : Fin m, (if k.val = 0 then (1 : ℝ) else 0) * triM m (by omega) 1 k j =
              if k = ⟨0, by omega⟩ then triM m (by omega) 1 ⟨0, by omega⟩ j else 0 := by
            intro k
            by_cases hk : k = ⟨0, by omega⟩
            · subst hk; simp
            · have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
              simp [hk, hne]
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsum]
        unfold triM triM0
        have h0ne : (0 : ℕ) ≠ m - 1 := by omega
        have hw0 : triWeight m ⟨0, by omega⟩ = 1 := by unfold triWeight; simp
        have hwj0 := triWeight_pos m j
        have hwj1 := triWeight_le_one m j
        by_cases hj : j.val = m - 1
        · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext hj
          simp only [ite_true, hw0, hjeq, triWeight_last m hm2]
          constructor <;> nlinarith
        · simp only [hj, ite_false, h0ne, hw0]
          constructor <;> linarith
    · change 1 / 3 ≤ graphPoint (triM m (by omega) 1) e0 (Fin.castAdd m ⟨0, by omega⟩)
      simp only [graphPoint, Fin.addCases_left, e0]
      norm_num
  · let e0 : Point m := fun i => if i.val = 0 then 1 else 0
    refine ⟨e0, ?_, ?_⟩
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp only [polarPoint, Fin.addCases_left, e0]
        have hsum : (∑ j : Fin m, triM m (by omega) (-1) i j * (if j.val = 0 then (1 : ℝ) else 0)) =
            triM m (by omega) (-1) i ⟨0, by omega⟩ := by
          have : ∀ j : Fin m, triM m (by omega) (-1) i j * (if j.val = 0 then (1 : ℝ) else 0) =
              if j = ⟨0, by omega⟩ then triM m (by omega) (-1) i ⟨0, by omega⟩ else 0 := by
            intro j
            by_cases hj : j = ⟨0, by omega⟩
            · subst hj; simp
            · have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
              simp [hj, hne]
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsum]
        unfold triM triM0
        have h0ne : (0 : ℕ) ≠ m - 1 := by omega
        have hw0 : triWeight m ⟨0, by omega⟩ = 1 := by unfold triWeight; simp
        have hwi0 := triWeight_pos m i
        have hwi1 := triWeight_le_one m i
        by_cases hi : i.val = m - 1
        · have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext hi
          simp only [h0ne, ite_false, ite_true, hw0, hieq, triWeight_last m hm2]
          constructor <;> nlinarith
        · simp only [h0ne, hi, ite_false, hw0]
          constructor <;> linarith
      · simp only [polarPoint, Fin.addCases_right, e0]
        split_ifs <;> norm_num
    · change 1 / 3 ≤ polarPoint (triM m (by omega) (-1)) e0 (Fin.castAdd m ⟨0, by omega⟩)
      simp only [polarPoint, Fin.addCases_left, e0]
      have hsum : (∑ j : Fin m, triM m (by omega) (-1) ⟨0, by omega⟩ j *
          (if j.val = 0 then (1 : ℝ) else 0)) =
          triM m (by omega) (-1) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        have : ∀ j : Fin m, triM m (by omega) (-1) ⟨0, by omega⟩ j *
            (if j.val = 0 then (1 : ℝ) else 0) =
            if j = ⟨0, by omega⟩ then triM m (by omega) (-1) ⟨0, by omega⟩ ⟨0, by omega⟩ else 0 := by
          intro j
          by_cases hj : j = ⟨0, by omega⟩
          · subst hj; simp
          · have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp [hj, hne]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      unfold triM triM0
      have h0ne : (0 : ℕ) ≠ m - 1 := by omega
      have hw0 : triWeight m ⟨0, by omega⟩ = 1 := by unfold triWeight; simp
      simp only [h0ne, ite_false, hw0]
      norm_num

/-! ### 3. Ω(log² N) staircase lower bound for leaf-only balanced elimination -/

/-- Width parameter w = max(1, 2^(h-1)) for the staircase step from 2^h to 2^(h+1). -/
def stairW (h : ℕ) : ℕ :=
  if h = 0 then 1 else 2 ^ (h - 1)

theorem stairW_pos (h : ℕ) : 0 < stairW h := by
  unfold stairW; split_ifs <;> positivity

theorem stairW_le_pow (h : ℕ) : stairW h ≤ 2 ^ h := by
  unfold stairW
  split_ifs with h0
  · subst h0; norm_num
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem two_pow_pos (h : ℕ) : 0 < 2 ^ h := Nat.two_pow_pos h

private theorem two_pow_sub_one_lt (h : ℕ) : 2 ^ h - 1 < 2 ^ h :=
  Nat.sub_lt (two_pow_pos h) (by decide)

private theorem succ_sub_half_lt {h : ℕ} (i : Fin (2 ^ (h + 1))) :
    i.val - 2 ^ h < 2 ^ h := by
  have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
  have hi : i.val < 2 ^ (h + 1) := i.isLt
  omega

/-- Recursive upper-triangular staircase matrix T_{2^h}. -/
def stairT : (h : ℕ) → Fin (2 ^ h) → Fin (2 ^ h) → ℝ
  | 0, _, _ => 1
  | h + 1, i, j =>
    if i.val < 2 ^ h then
      if j.val < 2 ^ h then
        if i.val = j.val then 1 else 0
      else
        if j.val - 2 ^ h < stairW h then -1 else 0
    else
      if j.val < 2 ^ h then 0
      else stairT h ⟨i.val - 2 ^ h, succ_sub_half_lt i⟩ ⟨j.val - 2 ^ h, succ_sub_half_lt j⟩

/-- Positive vector a_{2^h} satisfying T_{2^h} a_{2^h} = 2^(-(h-1)(h-2)/2) e_{last}. -/
def stairA : (h : ℕ) → Fin (2 ^ h) → ℝ
  | 0, _ => 1
  | h + 1, i =>
    if i.val < 2 ^ h then 1
    else stairA h ⟨i.val - 2 ^ h, succ_sub_half_lt i⟩ / (stairW h : ℝ)

/-- Explicit inverse T_{2^h}⁻¹ with nonnegative entries bounded by 2^(2^h). -/
def stairInv : (h : ℕ) → Fin (2 ^ h) → Fin (2 ^ h) → ℝ
  | 0, _, _ => 1
  | h + 1, i, j =>
    if i.val < 2 ^ h then
      if j.val < 2 ^ h then
        if i.val = j.val then 1 else 0
      else
        ∑ k : Fin (2 ^ h), if k.val < stairW h then
          stairInv h k ⟨j.val - 2 ^ h, succ_sub_half_lt j⟩ else 0
    else
      if j.val < 2 ^ h then 0
      else stairInv h ⟨i.val - 2 ^ h, succ_sub_half_lt i⟩ ⟨j.val - 2 ^ h, succ_sub_half_lt j⟩

private theorem sum_fin_two_pow_succ {h : ℕ} (f : Fin (2 ^ (h + 1)) → ℝ) :
    ∑ i : Fin (2 ^ (h + 1)), f i =
      (∑ i : Fin (2 ^ h), f ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩) +
      (∑ i : Fin (2 ^ h), f ⟨i.val + 2 ^ h, by have := i.isLt; rw [Nat.pow_succ]; omega⟩) := by
  let e : Fin (2 ^ h + 2 ^ h) ≃ Fin (2 ^ (h + 1)) :=
    finCongr (by rw [Nat.pow_succ]; omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl; intro i _; rfl
  · apply Finset.sum_congr rfl; intro i _
    congr 1; apply Fin.ext; simp [e, Fin.natAdd]; omega

theorem stairA_first_w (h : ℕ) (i : Fin (2 ^ h)) (hi : i.val < stairW h) :
    stairA h i = 1 := by
  cases h with
  | zero => rfl
  | succ h' =>
    have hlt : i.val < 2 ^ h' := by
      unfold stairW at hi
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hi
      exact hi
    simp [stairA, hlt]

theorem stairA_pos_le_one : ∀ (h : ℕ) (i : Fin (2 ^ h)), 0 < stairA h i ∧ stairA h i ≤ 1
  | 0, _ => by simp [stairA]
  | h + 1, i => by
    simp only [stairA]
    split_ifs
    · norm_num
    · have ih := stairA_pos_le_one h ⟨i.val - 2 ^ h, succ_sub_half_lt i⟩
      have hwpos : (0 : ℝ) < (stairW h : ℝ) := by exact_mod_cast stairW_pos h
      have hw1 : (1 : ℝ) ≤ (stairW h : ℝ) := by exact_mod_cast stairW_pos h
      exact ⟨div_pos ih.1 hwpos, (div_le_iff₀ hwpos).mpr (by nlinarith)⟩

theorem stairA_last : ∀ (h : ℕ), 2 ≤ h →
    stairA h ⟨2 ^ h - 1, two_pow_sub_one_lt h⟩ = (1 / 2 : ℝ) ^ ((h - 1) * (h - 2) / 2) := by
  intro h hh
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases h2 : h = 1
    · subst h2
      simp [stairA, stairW]
    · have hh2 : 2 ≤ h := by omega
      have hprev := ih hh2
      have hnot : ¬ (2 ^ (h + 1) - 1 : ℕ) < 2 ^ h := by
        have h1 : 1 ≤ 2 ^ h := two_pow_pos h
        have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
        omega
      simp only [stairA, hnot, ite_false]
      have hidx : (⟨2 ^ (h + 1) - 1 - 2 ^ h, succ_sub_half_lt ⟨2 ^ (h + 1) - 1, two_pow_sub_one_lt (h + 1)⟩⟩ : Fin (2 ^ h)) =
          ⟨2 ^ h - 1, two_pow_sub_one_lt h⟩ := by
        apply Fin.ext; dsimp
        have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
        have h1 : 1 ≤ 2 ^ h := two_pow_pos h
        omega
      rw [hidx, hprev]
      have hw : (stairW h : ℝ) = (2 : ℝ) ^ (h - 1) := by
        unfold stairW
        have hnz : h ≠ 0 := by omega
        simp [hnz]
      rw [hw]
      have hexp : h * (h - 1) / 2 = (h - 1) * (h - 2) / 2 + (h - 1) := by
        have hmul : (h - 1) * (h - 2) + 2 * (h - 1) = h * (h - 1) := by
          zify [hh2]; ring
        omega
      have hsub : h + 1 - 1 = h := by omega
      have hsub2 : h + 1 - 2 = h - 1 := by omega
      rw [hsub, hsub2, hexp, pow_add, div_eq_mul_inv, one_div, inv_pow, inv_pow]

/-- Exact staircase annihilation identity: T_{2^h} a_{2^h} = 2^(-(h-1)(h-2)/2) e_{last}. -/
theorem stairT_mul_stairA : ∀ (h : ℕ), 2 ≤ h → ∀ i : Fin (2 ^ h),
    ∑ j : Fin (2 ^ h), stairT h i j * stairA h j =
      if i.val = 2 ^ h - 1 then (1 / 2 : ℝ) ^ ((h - 1) * (h - 2) / 2) else 0 := by
  intro h hh
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases h1 : h = 1
    · subst h1
      intro i
      fin_cases i <;>
        simp [Fin.sum_univ_four, stairT, stairA, stairW]
    · have hh2 : 2 ≤ h := by omega
      intro i
      rw [sum_fin_two_pow_succ]
      by_cases hi : i.val < 2 ^ h
      · have hine : i.val ≠ 2 ^ (h + 1) - 1 := by
          have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
          have h1 : 1 ≤ 2 ^ h := two_pow_pos h
          omega
        simp only [hine, ite_false]
        have hleft : (∑ j : Fin (2 ^ h),
            stairT (h + 1) i ⟨j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ *
            stairA (h + 1) ⟨j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩) = 1 := by
          have hterm : ∀ j : Fin (2 ^ h),
              stairT (h + 1) i ⟨j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ *
              stairA (h + 1) ⟨j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ =
              if j = ⟨i.val, hi⟩ then 1 else 0 := by
            intro j
            have hj := j.isLt
            simp only [stairT, stairA, hi, hj, ite_true, mul_one]
            by_cases heq : j = ⟨i.val, hi⟩
            · subst heq; simp
            · have hne : i.val ≠ j.val := fun hv => heq (Fin.ext hv.symm)
              simp [heq, hne]
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hright : (∑ j : Fin (2 ^ h),
            stairT (h + 1) i ⟨j.val + 2 ^ h, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ *
            stairA (h + 1) ⟨j.val + 2 ^ h, by have := j.isLt; rw [Nat.pow_succ]; omega⟩) = -1 := by
          have hterm : ∀ j : Fin (2 ^ h),
              stairT (h + 1) i ⟨j.val + 2 ^ h, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ *
              stairA (h + 1) ⟨j.val + 2 ^ h, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ =
              if j.val < stairW h then -(1 / (stairW h : ℝ)) else 0 := by
            intro j
            have hj : ¬ j.val + 2 ^ h < 2 ^ h := by omega
            simp only [stairT, stairA, hi, hj, ite_true, ite_false, Nat.add_sub_cancel]
            split_ifs with hlt
            · rw [stairA_first_w h j hlt]; ring
            · ring
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun j : Fin (2 ^ h) => j.val < stairW h)).card =
              stairW h := by
            have hle := stairW_le_pow h
            have heq : Finset.univ.filter (fun j : Fin (2 ^ h) => j.val < stairW h) =
                Finset.image (fun k : Fin (stairW h) => ⟨k.val, Nat.lt_of_lt_of_le k.isLt hle⟩)
                  Finset.univ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hlt; exact ⟨⟨j.val, hlt⟩, rfl⟩
              · rintro ⟨k, rfl⟩; exact k.isLt
            rw [heq, Finset.card_image_of_injective]
            · simp
            · intro a b hab
              exact Fin.ext (by simpa using congrArg Fin.val hab)
          rw [hcard]
          have hwpos : (stairW h : ℝ) ≠ 0 := by exact_mod_cast (stairW_pos h).ne'
          field_simp
        rw [hleft, hright]; ring
      · have hleft : (∑ j : Fin (2 ^ h),
            stairT (h + 1) i ⟨j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ *
            stairA (h + 1) ⟨j.val, by have := j.isLt; rw [Nat.pow_succ]; omega⟩) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          simp [stairT, hi, j.isLt]
        rw [hleft, zero_add]
        let i' : Fin (2 ^ h) := ⟨i.val - 2 ^ h, succ_sub_half_lt i⟩
        have hright : (∑ j : Fin (2 ^ h),
            stairT (h + 1) i ⟨j.val + 2 ^ h, by have := j.isLt; rw [Nat.pow_succ]; omega⟩ *
            stairA (h + 1) ⟨j.val + 2 ^ h, by have := j.isLt; rw [Nat.pow_succ]; omega⟩) =
            (∑ j : Fin (2 ^ h), stairT h i' j * stairA h j) * (stairW h : ℝ)⁻¹ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          have hj : ¬ j.val + 2 ^ h < 2 ^ h := by omega
          simp only [stairT, stairA, hi, hj, ite_false, Nat.add_sub_cancel, i', div_eq_mul_inv]
          ring
        rw [hright, ih hh2 i']
        have hiff : i'.val = 2 ^ h - 1 ↔ i.val = 2 ^ (h + 1) - 1 := by
          have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
          dsimp [i']; omega
        by_cases hlast : i.val = 2 ^ (h + 1) - 1
        · have hlast' : i'.val = 2 ^ h - 1 := hiff.mpr hlast
          simp only [hlast, hlast', ite_true]
          have hw : (stairW h : ℝ) = (2 : ℝ) ^ (h - 1) := by
            unfold stairW
            have hnz : h ≠ 0 := by omega
            simp [hnz]
          rw [hw]
          have hexp : h * (h - 1) / 2 = (h - 1) * (h - 2) / 2 + (h - 1) := by
            have hmul : (h - 1) * (h - 2) + 2 * (h - 1) = h * (h - 1) := by
              zify [hh2]; ring
            omega
          have hsub : h + 1 - 1 = h := by omega
          have hsub2 : h + 1 - 2 = h - 1 := by omega
          rw [hsub, hsub2, hexp, pow_add, one_div, inv_pow, inv_pow]
        · have hlast' : ¬ i'.val = 2 ^ h - 1 := fun h' => hlast (hiff.mp h')
          simp [hlast, hlast']

private theorem stairT_last_col : ∀ (h : ℕ), 2 ≤ h → ∀ i : Fin (2 ^ h),
    stairT h i ⟨2 ^ h - 1, two_pow_sub_one_lt h⟩ =
      if i.val = 2 ^ h - 1 then 1 else if i.val = 2 ^ h - 2 then -1 else 0 := by
  intro h hh
  induction h with
  | zero => omega
  | succ h' ih =>
    intro i
    by_cases h'1 : h' = 1
    · subst h'1; fin_cases i <;> simp [stairT, stairW]
    · have hh'2 : 2 ≤ h' := by omega
      have hpow : 2 ^ (h' + 1) = 2 ^ h' * 2 := Nat.pow_succ 2 h'
      have h1 : 2 ≤ 2 ^ h' := by
        have : 2 ^ 1 ≤ 2 ^ h' := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hnot : ¬ (2 ^ (h' + 1) - 1 : ℕ) < 2 ^ h' := by omega
      by_cases hi : i.val < 2 ^ h'
      · have hine1 : i.val ≠ 2 ^ (h' + 1) - 1 := by omega
        have hine2 : i.val ≠ 2 ^ (h' + 1) - 2 := by omega
        have hnotw : ¬ 2 ^ (h' + 1) - 1 - 2 ^ h' < stairW h' := by
          unfold stairW
          have hnz : h' ≠ 0 := by omega
          simp only [hnz, ite_false]
          have hlt : 2 ^ (h' - 1) < 2 ^ h' := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        simp [stairT, hi, hnot, hnotw, hine1, hine2]
      · simp only [stairT, hi, hnot, ite_false]
        have hsub : (⟨2 ^ (h' + 1) - 1 - 2 ^ h',
            succ_sub_half_lt ⟨2 ^ (h' + 1) - 1, two_pow_sub_one_lt (h' + 1)⟩⟩ : Fin (2 ^ h')) =
            ⟨2 ^ h' - 1, two_pow_sub_one_lt h'⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hsub]
        have hprev := ih hh'2 ⟨i.val - 2 ^ h', succ_sub_half_lt i⟩
        rw [hprev]
        have hiff1 : i.val - 2 ^ h' = 2 ^ h' - 1 ↔ i.val = 2 ^ (h' + 1) - 1 := by omega
        have hiff2 : i.val - 2 ^ h' = 2 ^ h' - 2 ↔ i.val = 2 ^ (h' + 1) - 2 := by omega
        by_cases h1last : i.val = 2 ^ (h' + 1) - 1
        · have h1last' : i.val - 2 ^ h' = 2 ^ h' - 1 := hiff1.mpr h1last
          simp only [h1last', ite_true]
          simp only [h1last, ite_true]
        · have h1last' : ¬ i.val - 2 ^ h' = 2 ^ h' - 1 := fun h' => h1last (hiff1.mp h')
          simp only [h1last', ite_false]
          simp only [h1last, ite_false]
          by_cases h2last : i.val = 2 ^ (h' + 1) - 2
          · have h2last' : i.val - 2 ^ h' = 2 ^ h' - 2 := hiff2.mpr h2last
            simp only [h2last', ite_true]
            simp only [h2last, ite_true]
          · have h2last' : ¬ i.val - 2 ^ h' = 2 ^ h' - 2 := fun h' => h2last (hiff2.mp h')
            simp only [h2last', ite_false]
            simp only [h2last, ite_false]

theorem stairInv_mul_stairT : ∀ (h : ℕ) (i j : Fin (2 ^ h)),
    ∑ k : Fin (2 ^ h), stairInv h i k * stairT h k j = if i = j then 1 else 0 := by
  intro h
  induction h with
  | zero =>
    intro i j
    fin_cases i; fin_cases j
    simp [stairInv, stairT]
  | succ h ih =>
    intro i j
    rw [sum_fin_two_pow_succ]
    by_cases hi : i.val < 2 ^ h
    · by_cases hj : j.val < 2 ^ h
      · have hright : (∑ k : Fin (2 ^ h),
            stairInv (h + 1) i ⟨k.val + 2 ^ h, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ *
            stairT (h + 1) ⟨k.val + 2 ^ h, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ j) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hk : ¬ k.val + 2 ^ h < 2 ^ h := by omega
          simp [stairT, hk, hj]
        rw [hright, add_zero]
        have hterm : ∀ k : Fin (2 ^ h),
            stairInv (h + 1) i ⟨k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ *
            stairT (h + 1) ⟨k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ j =
            if k = ⟨i.val, hi⟩ then (if i = j then 1 else 0) else 0 := by
          intro k
          simp only [stairInv, stairT, hi, k.isLt, hj, ite_true]
          by_cases hk : k = ⟨i.val, hi⟩
          · subst hk
            by_cases hij : i = j
            · subst hij; simp
            · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
              simp [hij, hne]
          · have hne : i.val ≠ k.val := fun hv => hk (Fin.ext hv.symm)
            simp [hk, hne]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [hij, ite_false]
        let j' : Fin (2 ^ h) := ⟨j.val - 2 ^ h, succ_sub_half_lt j⟩
        have hleft : (∑ k : Fin (2 ^ h),
            stairInv (h + 1) i ⟨k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ *
            stairT (h + 1) ⟨k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ j) =
            if j'.val < stairW h then -1 else 0 := by
          have hterm : ∀ k : Fin (2 ^ h),
              stairInv (h + 1) i ⟨k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ *
              stairT (h + 1) ⟨k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ j =
              if k = ⟨i.val, hi⟩ then (if j'.val < stairW h then -1 else 0) else 0 := by
            intro k
            simp only [stairInv, stairT, hi, k.isLt, hj, ite_true, ite_false]
            by_cases hk : k = ⟨i.val, hi⟩
            · subst hk; simp [j']
            · have hne : i.val ≠ k.val := fun hv => hk (Fin.ext hv.symm)
              simp [hk, hne]
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hright : (∑ k : Fin (2 ^ h),
            stairInv (h + 1) i ⟨k.val + 2 ^ h, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ *
            stairT (h + 1) ⟨k.val + 2 ^ h, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ j) =
            if j'.val < stairW h then 1 else 0 := by
          have hstep : ∀ k : Fin (2 ^ h),
              stairInv (h + 1) i ⟨k.val + 2 ^ h, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ *
              stairT (h + 1) ⟨k.val + 2 ^ h, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ j =
              ∑ l : Fin (2 ^ h), (if l.val < stairW h then
                stairInv h l k * stairT h k j' else 0) := by
            intro k
            have hk : ¬ k.val + 2 ^ h < 2 ^ h := by omega
            simp only [stairInv, stairT, hi, hk, hj, ite_true, ite_false, Nat.add_sub_cancel]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro l _
            split_ifs <;> simp [j']
          simp_rw [hstep]
          rw [Finset.sum_comm]
          have hinner : ∀ l : Fin (2 ^ h),
              (∑ k : Fin (2 ^ h), if l.val < stairW h then
                stairInv h l k * stairT h k j' else 0) =
              if l = j' then (if j'.val < stairW h then 1 else 0) else 0 := by
            intro l
            by_cases hl : l.val < stairW h
            · simp only [hl, ite_true, ih l j']
              by_cases hlj : l = j'
              · subst hlj; simp [hl]
              · simp [hlj]
            · simp only [hl, ite_false, Finset.sum_const_zero]
              by_cases hlj : l = j'
              · subst hlj; simp [hl]
              · simp [hlj]
          simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hleft, hright]
        split_ifs <;> ring
    · have hleft : (∑ k : Fin (2 ^ h),
          stairInv (h + 1) i ⟨k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ *
          stairT (h + 1) ⟨k.val, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ j) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        simp [stairInv, hi, k.isLt]
      rw [hleft, zero_add]
      by_cases hj : j.val < 2 ^ h
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp only [hij, ite_false]
        apply Finset.sum_eq_zero; intro k _
        have hk : ¬ k.val + 2 ^ h < 2 ^ h := by omega
        simp [stairT, hk, hj]
      · let i' : Fin (2 ^ h) := ⟨i.val - 2 ^ h, succ_sub_half_lt i⟩
        let j' : Fin (2 ^ h) := ⟨j.val - 2 ^ h, succ_sub_half_lt j⟩
        have hsum : (∑ k : Fin (2 ^ h),
            stairInv (h + 1) i ⟨k.val + 2 ^ h, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ *
            stairT (h + 1) ⟨k.val + 2 ^ h, by have := k.isLt; rw [Nat.pow_succ]; omega⟩ j) =
            ∑ k : Fin (2 ^ h), stairInv h i' k * stairT h k j' := by
          apply Finset.sum_congr rfl; intro k _
          have hk : ¬ k.val + 2 ^ h < 2 ^ h := by omega
          simp [stairInv, stairT, hi, hk, hj, i', j']
        rw [hsum, ih i' j']
        have hiff : i' = j' ↔ i = j := by
          constructor
          · intro h'; apply Fin.ext; have := congrArg Fin.val h'; dsimp [i', j'] at this; omega
          · intro h'; subst h'; rfl
        by_cases hij : i = j
        · simp [hij, hiff.mpr hij]
        · simp [hij, show i' ≠ j' from fun h' => hij (hiff.mp h')]

theorem stairInv_nonneg_le : ∀ (h : ℕ) (i j : Fin (2 ^ h)),
    0 ≤ stairInv h i j ∧ stairInv h i j ≤ (2 : ℝ) ^ (2 ^ h) := by
  intro h
  induction h with
  | zero =>
    intro i j
    simp [stairInv]
  | succ h ih =>
    intro i j
    have hsq : (2 : ℝ) ^ (2 ^ h) * (2 : ℝ) ^ (2 ^ h) = (2 : ℝ) ^ (2 ^ (h + 1)) := by
      rw [← pow_add, Nat.pow_succ]; ring_nf
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (h + 1)) := one_le_pow₀ (by norm_num)
    have hpow_mono : (2 : ℝ) ^ (2 ^ h) ≤ (2 : ℝ) ^ (2 ^ (h + 1)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ h))
    simp only [stairInv]
    by_cases hi : i.val < 2 ^ h
    · by_cases hj : j.val < 2 ^ h
      · simp only [hi, hj, ite_true]
        split_ifs
        · exact ⟨by norm_num, hpow1⟩
        · exact ⟨by norm_num, by positivity⟩
      · simp only [hi, hj, ite_true, ite_false]
        constructor
        · apply Finset.sum_nonneg; intro k _
          split_ifs
          · exact (ih k ⟨j.val - 2 ^ h, succ_sub_half_lt j⟩).1
          · norm_num
        · calc
            (∑ k : Fin (2 ^ h), if k.val < stairW h then
                stairInv h k ⟨j.val - 2 ^ h, succ_sub_half_lt j⟩ else 0)
                ≤ ∑ _k : Fin (2 ^ h), (2 : ℝ) ^ (2 ^ h) := by
              apply Finset.sum_le_sum; intro k _
              split_ifs
              · exact (ih k ⟨j.val - 2 ^ h, succ_sub_half_lt j⟩).2
              · positivity
            _ = ((2 ^ h : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ h) := by simp
            _ ≤ (2 : ℝ) ^ (2 ^ h) * (2 : ℝ) ^ (2 ^ h) := by
              have hle : ((2 ^ h : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 ^ h) := by
                exact_mod_cast (Nat.lt_two_pow_self (n := 2 ^ h)).le
              exact mul_le_mul_of_nonneg_right hle (by positivity)
            _ = (2 : ℝ) ^ (2 ^ (h + 1)) := hsq
    · by_cases hj : j.val < 2 ^ h
      · simp only [hi, hj, ite_false, ite_true]
        exact ⟨by norm_num, by positivity⟩
      · simp only [hi, hj, ite_false]
        have hp := ih ⟨i.val - 2 ^ h, succ_sub_half_lt i⟩ ⟨j.val - 2 ^ h, succ_sub_half_lt j⟩
        exact ⟨hp.1, hp.2.trans hpow_mono⟩

/-- Staircase lower bound for balanced leaf-only elimination (r = 2^h, h ≥ 4, N = 2r + 1):
the two embedded inputs [2^(-2r) I_r | T_r | T_r v^±] have identical signs at every
entry of their normalized leaf rows, last columns bounded by 3·2^(-(h-1)(h-2)/2),
yet opposite mandatory signs at the first middle coordinate. -/
theorem staircase_leaf_lower_bound (h : ℕ) (hh : 4 ≤ h) :
    let ξ : ℝ := (1 / 2 : ℝ) ^ ((h - 1) * (h - 2) / 2)
    let vpos : Point (2 ^ h) := fun j => (if j.val = 2 ^ h - 1 then -2 * ξ else 0) + stairA h j
    let vneg : Point (2 ^ h) := fun j => (if j.val = 2 ^ h - 1 then -2 * ξ else 0) - stairA h j
    let cpos : Point (2 ^ h) := fun i => ∑ j, stairT h i j * vpos j
    let cneg : Point (2 ^ h) := fun i => ∑ j, stairT h i j * vneg j
    -- 1. Exact last columns, identical signs, and Ω(log² N) magnitude decay.
    (∀ i, cpos i = (if i.val = 2 ^ h - 1 then -ξ else if i.val = 2 ^ h - 2 then 2 * ξ else 0) ∧
          cneg i = (if i.val = 2 ^ h - 1 then -3 * ξ else if i.val = 2 ^ h - 2 then 2 * ξ else 0) ∧
          SameSign (cpos i) (cneg i) ∧
          |cpos i| ≤ 3 * ξ ∧ |cneg i| ≤ 3 * ξ) ∧
    -- 2. Positive witness on A⁺ = [2^(-2r) I_r | T_r | cpos]: row combination u = e₀ᵀ T_r⁻¹
    --    gives priced coordinates in [0, 1] with first middle coordinate 1 ≥ 1/3.
    (∃ u : Point (2 ^ h),
      (∀ i, 0 ≤ (1 / 2 : ℝ) ^ (2 * 2 ^ h) * u i ∧ (1 / 2 : ℝ) ^ (2 * 2 ^ h) * u i ≤ 1) ∧
      (∀ j, ∑ i, u i * stairT h i j = if j.val = 0 then 1 else 0) ∧
      (∑ i, u i * cpos i) = 1) ∧
    -- 3. Polar witness on A⁻ = [2^(-2r) I_r | T_r | cneg]: vector (0, -vneg, 1) lies in [0, 1],
    --    is orthogonal to every row of A⁻, and has first middle coordinate 1 ≥ 1/3.
    ((∀ j, 0 ≤ -vneg j ∧ -vneg j ≤ 1) ∧
      (∀ i, (∑ j, stairT h i j * (-vneg j)) + cneg i * 1 = 0) ∧
      -vneg ⟨0, two_pow_pos h⟩ = 1) := by
  dsimp only
  set ξ : ℝ := (1 / 2 : ℝ) ^ ((h - 1) * (h - 2) / 2)
  have hh2 : 2 ≤ h := by omega
  have hrpos : 0 < 2 ^ h := two_pow_pos h
  have hr2 : 2 ≤ 2 ^ h := by
    have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hξpos : 0 < ξ := by dsimp [ξ]; positivity
  have hξle : ξ ≤ 1 / 8 := by
    have h6 : 6 ≤ (h - 1) * (h - 2) := by
      have h1 : 3 ≤ h - 1 := by omega
      have h2 : 2 ≤ h - 2 := by omega
      exact Nat.mul_le_mul h1 h2
    have hexp : 3 ≤ (h - 1) * (h - 2) / 2 := by omega
    calc
      ξ = (1 / 2 : ℝ) ^ ((h - 1) * (h - 2) / 2) := rfl
      _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      _ = 1 / 8 := by norm_num
  have hc_eval : ∀ (s : ℝ) (i : Fin (2 ^ h)),
      (∑ j : Fin (2 ^ h), stairT h i j * ((if j.val = 2 ^ h - 1 then -2 * ξ else 0) + s * stairA h j)) =
      if i.val = 2 ^ h - 1 then (-2 + s) * ξ else if i.val = 2 ^ h - 2 then 2 * ξ else 0 := by
    intro s i
    let last : Fin (2 ^ h) := ⟨2 ^ h - 1, two_pow_sub_one_lt h⟩
    have hsplit : ∀ j : Fin (2 ^ h),
        stairT h i j * ((if j.val = 2 ^ h - 1 then -2 * ξ else 0) + s * stairA h j) =
        (if j = last then stairT h i last * (-2 * ξ) else 0) +
        s * (stairT h i j * stairA h j) := by
      intro j
      by_cases hj : j = last
      · subst hj; simp [last]; ring
      · have hne : j.val ≠ 2 ^ h - 1 := fun hv => hj (Fin.ext hv)
        simp [hj, hne]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    dsimp only [last]
    rw [stairT_last_col h hh2 i, stairT_mul_stairA h hh2 i]
    by_cases hi : i.val = 2 ^ h - 1
    · simp only [hi, ite_true]; ring
    · simp only [hi, ite_false]
      by_cases hi2 : i.val = 2 ^ h - 2
      · simp only [hi2, ite_true]; ring
      · simp only [hi2, ite_false]; ring
  have hcpos_eq : ∀ i : Fin (2 ^ h),
      (∑ j : Fin (2 ^ h), stairT h i j * ((if j.val = 2 ^ h - 1 then -2 * ξ else 0) + stairA h j)) =
      if i.val = 2 ^ h - 1 then -ξ else if i.val = 2 ^ h - 2 then 2 * ξ else 0 := fun i => by
    have h1 := hc_eval 1 i
    simp only [one_mul] at h1
    rw [h1]
    by_cases hi : i.val = 2 ^ h - 1
    · simp only [hi, ite_true]; ring
    · simp only [hi, ite_false]
  have hcneg_eq : ∀ i : Fin (2 ^ h),
      (∑ j : Fin (2 ^ h), stairT h i j * ((if j.val = 2 ^ h - 1 then -2 * ξ else 0) - stairA h j)) =
      if i.val = 2 ^ h - 1 then -3 * ξ else if i.val = 2 ^ h - 2 then 2 * ξ else 0 := fun i => by
    have hsub : ∀ j : Fin (2 ^ h),
        (if j.val = 2 ^ h - 1 then -2 * ξ else 0) - stairA h j =
        (if j.val = 2 ^ h - 1 then -2 * ξ else 0) + (-1) * stairA h j := fun _ => by ring
    simp_rw [hsub]
    have h1 := hc_eval (-1) i
    rw [h1]
    by_cases hi : i.val = 2 ^ h - 1
    · simp only [hi, ite_true]; ring
    · simp only [hi, ite_false]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨hcpos_eq i, hcneg_eq i, ?_, ?_, ?_⟩
    · rw [hcpos_eq i, hcneg_eq i]
      by_cases hi : i.val = 2 ^ h - 1
      · simp only [hi, ite_true]
        exact sameSign_of_neg (by linarith) (by linarith)
      · simp only [hi, ite_false]
        by_cases hi2 : i.val = 2 ^ h - 2
        · simp only [hi2, ite_true]
          exact sameSign_refl _
        · simp only [hi2, ite_false]
          exact sameSign_refl 0
    · rw [hcpos_eq i]
      by_cases hi : i.val = 2 ^ h - 1
      · simp only [hi, ite_true]; rw [abs_neg, abs_of_pos hξpos]; linarith
      · simp only [hi, ite_false]
        by_cases hi2 : i.val = 2 ^ h - 2
        · simp only [hi2, ite_true]; rw [abs_of_pos (by linarith)]; linarith
        · simp only [hi2, ite_false]; rw [abs_zero]; linarith
    · rw [hcneg_eq i]
      by_cases hi : i.val = 2 ^ h - 1
      · simp only [hi, ite_true]
        rw [show -3 * ξ = -(3 * ξ) by ring, abs_neg, abs_of_pos (by linarith)]
      · simp only [hi, ite_false]
        by_cases hi2 : i.val = 2 ^ h - 2
        · simp only [hi2, ite_true]; rw [abs_of_pos (by linarith)]; linarith
        · simp only [hi2, ite_false]; rw [abs_zero]; linarith
  · let z0 : Fin (2 ^ h) := ⟨0, hrpos⟩
    refine ⟨fun i => stairInv h z0 i, ?_, ?_, ?_⟩
    · intro i
      have hinv := stairInv_nonneg_le h z0 i
      constructor
      · exact mul_nonneg (by positivity) hinv.1
      · calc
          (1 / 2 : ℝ) ^ (2 * 2 ^ h) * stairInv h z0 i
              ≤ (1 / 2 : ℝ) ^ (2 * 2 ^ h) * (2 : ℝ) ^ (2 ^ h) :=
            mul_le_mul_of_nonneg_left hinv.2 (by positivity)
          _ ≤ (1 / 2 : ℝ) ^ (2 ^ h) * (2 : ℝ) ^ (2 ^ h) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 := by rw [← mul_pow]; norm_num
    · intro j
      rw [stairInv_mul_stairT h z0 j]
      by_cases hj : j.val = 0
      · have h0 : z0 = j := Fin.ext hj.symm
        simp only [h0, hj, ite_true]
      · have h0 : z0 ≠ j := fun h => hj (congrArg Fin.val h).symm
        simp only [h0, hj, ite_false]
    · calc
        ∑ i : Fin (2 ^ h), stairInv h z0 i *
            (∑ j : Fin (2 ^ h), stairT h i j * ((if j.val = 2 ^ h - 1 then -2 * ξ else 0) + stairA h j))
            = ∑ j : Fin (2 ^ h), (∑ i : Fin (2 ^ h), stairInv h z0 i * stairT h i j) *
                ((if j.val = 2 ^ h - 1 then -2 * ξ else 0) + stairA h j) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = ∑ j : Fin (2 ^ h), (if z0 = j then (1 : ℝ) else 0) *
              ((if j.val = 2 ^ h - 1 then -2 * ξ else 0) + stairA h j) := by
          apply Finset.sum_congr rfl; intro j _
          rw [stairInv_mul_stairT h z0 j]
        _ = (if (0 : ℕ) = 2 ^ h - 1 then -2 * ξ else 0) + stairA h z0 := by
          have hterm : ∀ j : Fin (2 ^ h),
              (if z0 = j then (1 : ℝ) else 0) *
              ((if j.val = 2 ^ h - 1 then -2 * ξ else 0) + stairA h j) =
              if j = z0 then
                (if (0 : ℕ) = 2 ^ h - 1 then -2 * ξ else 0) + stairA h z0 else 0 := by
            intro j
            by_cases hj : j = z0
            · subst hj; simp [z0]
            · have hne : z0 ≠ j := fun h => hj h.symm
              simp only [hj, hne, ite_false, zero_mul]
          simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        _ = 1 := by
          have h0ne : (0 : ℕ) ≠ 2 ^ h - 1 := by omega
          have ha0 : stairA h z0 = 1 := stairA_first_w h z0 (stairW_pos h)
          simp only [h0ne, ite_false, ha0, zero_add]
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      have ha := stairA_pos_le_one h j
      by_cases hj : j.val = 2 ^ h - 1
      · have hjeq : j = ⟨2 ^ h - 1, two_pow_sub_one_lt h⟩ := Fin.ext hj
        rw [hjeq, stairA_last h hh2]
        simp only [ite_true]
        change 0 ≤ -(-2 * ξ - ξ) ∧ -(-2 * ξ - ξ) ≤ 1
        constructor <;> linarith
      · simp only [hj, ite_false]
        constructor <;> linarith
    · intro i
      simp only [mul_one, mul_neg, Finset.sum_neg_distrib]
      ring
    · have h0ne : (0 : ℕ) ≠ 2 ^ h - 1 := by omega
      have ha0 : stairA h ⟨0, hrpos⟩ = 1 := stairA_first_w h ⟨0, hrpos⟩ (stairW_pos h)
      simp only [h0ne, ite_false, ha0]
      ring

end

end P1.PrecisionSeparation

#print axioms P1.PrecisionSeparation.graph_precision_lower_bound
#print axioms P1.PrecisionSeparation.triangular_precision_lower_bound
#print axioms P1.PrecisionSeparation.staircase_leaf_lower_bound
