import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace P1.BoundCertificates

open Finset

structure Bounds where
  lower : Option ℚ
  upper : Option ℚ

def Within (b : Bounds) (x : ℚ) : Prop :=
  (∀ l, b.lower = some l → l ≤ x) ∧ (∀ u, b.upper = some u → x ≤ u)

/-- A nonzero price selects a finite endpoint; at zero the charge vanishes. -/
def Charges (b : Bounds) (p e : ℚ) : Prop :=
  (0 < p → b.lower = some e) ∧ (p < 0 → b.upper = some e)

theorem charge_le {b : Bounds} {p e u : ℚ} (hu : Within b u) (he : Charges b p e) :
    p * e ≤ p * u := by
  rcases lt_trichotomy p 0 with hn | hz | hp
  · exact mul_le_mul_of_nonpos_left (hu.2 e (he.2 hn)) hn.le
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (hu.1 e (he.1 hp)) hp.le

def dot {n : ℕ} (p x : Fin n → ℚ) : ℚ := ∑ j, p j * x j

def activity {m n : ℕ} (A : Fin m → Fin n → ℚ) (x : Fin n → ℚ) (i : Fin m) : ℚ :=
  ∑ j, A i j * x j

def transposePrice {m n : ℕ} (A : Fin m → Fin n → ℚ) (y : Fin m → ℚ) (j : Fin n) : ℚ :=
  ∑ i, y i * A i j

theorem accounting {m n : ℕ} (A : Fin m → Fin n → ℚ) (c x : Fin n → ℚ)
    (y : Fin m → ℚ) :
    dot y (activity A x) + dot (fun j => c j - transposePrice A y j) x = dot c x := by
  have adj : dot y (activity A x) = dot (transposePrice A y) x := by
    unfold dot activity transposePrice
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [adj]
  unfold dot
  simp only [sub_mul, Finset.sum_sub_distrib]
  abel

variable {m n : ℕ} (A : Fin m → Fin n → ℚ) (rows : Fin m → Bounds) (cols : Fin n → Bounds)

def Feasible (x : Fin n → ℚ) : Prop :=
  (∀ i, Within (rows i) (activity A x i)) ∧ (∀ j, Within (cols j) (x j))

/-- A dual endpoint charge bounds the objective at every feasible point. -/
theorem weak_duality (c : Fin n → ℚ) (y er : Fin m → ℚ) (ec x : Fin n → ℚ)
    (hr : ∀ i, Charges (rows i) (y i) (er i))
    (hc : ∀ j, Charges (cols j) (c j - transposePrice A y j) (ec j))
    (hx : Feasible A rows cols x) :
    dot y er + dot (fun j => c j - transposePrice A y j) ec ≤ dot c x := by
  rw [← accounting A c x y]
  exact add_le_add (Finset.sum_le_sum fun i _ => charge_le (hx.1 i) (hr i))
    (Finset.sum_le_sum fun j _ => charge_le (hx.2 j) (hc j))

/-- Soundness of the bounded-model optimality replay, including primal feasibility. -/
theorem optimal_replay (c x : Fin n → ℚ) (y : Fin m → ℚ) (hx : Feasible A rows cols x)
    (hr : ∀ i, Charges (rows i) (y i) (activity A x i))
    (hc : ∀ j, Charges (cols j) (c j - transposePrice A y j) (x j)) :
    Feasible A rows cols x ∧ ∀ u, Feasible A rows cols u → dot c x ≤ dot c u := by
  refine ⟨hx, fun u hu => ?_⟩
  rw [← accounting A c x y]
  exact weak_duality A rows cols c y _ _ u hr hc hu

/-- Soundness of the Farkas replay with completed column prices −Aᵀy. -/
theorem farkas_replay (y er : Fin m → ℚ) (ec : Fin n → ℚ)
    (hr : ∀ i, Charges (rows i) (y i) (er i))
    (hc : ∀ j, Charges (cols j) (-transposePrice A y j) (ec j))
    (hpos : 0 < dot y er + dot (fun j => -transposePrice A y j) ec) :
    ¬ ∃ x, Feasible A rows cols x := by
  rintro ⟨x, hx⟩
  have h := weak_duality A rows cols (fun _ => 0) y er ec x hr (by simpa using hc) hx
  simpa [dot] using (not_lt_of_ge h (by simpa [dot] using hpos) : False)

#print axioms optimal_replay
#print axioms farkas_replay

end P1.BoundCertificates
