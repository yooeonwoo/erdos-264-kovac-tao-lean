module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

public section

open Filter Topology

namespace Erdos264

noncomputable abbrev tail (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k, f (k + n)

theorem tail_step {f : ℕ → ℝ} (h : Summable f) (n : ℕ) :
    tail f n = f n + tail f (n+1) := by
  have e := ((summable_nat_add_iff n).2 h).tsum_eq_zero_add
  simpa [tail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e

private theorem cover (f : ℕ → ℝ) (M : ℕ) {x t : ℝ} (_ht : 0 ≤ t)
    (hl : f M ≤ x) (hu : x ≤ f 0 + t)
    (gap : ∀ j < M, f j - f (j+1) ≤ t) :
    ∃ j ≤ M, f j ≤ x ∧ x ≤ f j + t := by
  induction M with
  | zero => exact ⟨0, le_rfl, hl, hu⟩
  | succ M ih =>
    by_cases h : f M ≤ x
    · obtain ⟨j, hj, h₁, h₂⟩ := ih h (fun j hj => gap j (by omega))
      exact ⟨j, by omega, h₁, h₂⟩
    · exact ⟨M+1, le_rfl, hl, by linarith [gap M (by omega)]⟩

/-- A series with ordered finite rows attains every value between its endpoint sums
if each adjacent gap fits inside the remaining interval. -/
theorem select_series (v : ℕ → ℕ → ℝ) (M : ℕ → ℕ)
    (hv : ∀ n j, 0 ≤ v n j) (hm : ∀ n, Antitone (v n))
    (hs : Summable (fun n => v n 0))
    (hg : ∀ n j, j < M n → v n j - v n (j+1) ≤
      tail (fun k => v k 0) (n+1) - tail (fun k => v k (M k)) (n+1))
    {x : ℝ} (hx : x ∈ Set.Icc (tail (fun k => v k (M k)) 0) (tail (fun k => v k 0) 0)) :
    ∃ d : ℕ → ℕ, (∀ n, d n ≤ M n) ∧ ∑' n, v n (d n) = x := by
  classical
  let L := tail (fun k => v k (M k))
  let H := tail (fun k => v k 0)
  have hsL := hs.of_nonneg_of_le (fun k => hv k (M k)) (fun k => hm k (Nat.zero_le _))
  have hLH : ∀ n, L n ≤ H n := fun n =>
    ((summable_nat_add_iff n).2 hsL).tsum_le_tsum (fun k => hm _ (Nat.zero_le _))
      ((summable_nat_add_iff n).2 hs)
  have step (n : ℕ) (r : Set.Icc (L n) (H n)) :
      ∃ j ≤ M n, (r : ℝ) - v n j ∈ Set.Icc (L (n+1)) (H (n+1)) := by
    have hl : L n = v n (M n) + L (n+1) := tail_step hsL n
    have hu : H n = v n 0 + H (n+1) := tail_step hs n
    obtain ⟨j, hj, ha, hb⟩ := cover (v n) (M n) (x := r.val - L (n+1))
      (sub_nonneg.mpr (hLH (n+1))) (by linarith [r.property.1])
      (by linarith [r.property.2]) (hg n)
    exact ⟨j, hj, by constructor <;> linarith⟩
  let pick n r := (step n r).choose
  let advance n (r : Set.Icc (L n) (H n)) : Set.Icc (L (n+1)) (H (n+1)) :=
    ⟨r.val - v n (pick n r), (step n r).choose_spec.2⟩
  let R : (n : ℕ) → Set.Icc (L n) (H n) := Nat.rec ⟨x, hx⟩ advance
  let d n := pick n (R n)
  have hR (n : ℕ) : (R n).val = x - ∑ k ∈ Finset.range n, v k (d k) := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      change (R n).val - v n (d n) = _
      rw [ih, Finset.sum_range_succ]
      ring
  have hsD := hs.of_nonneg_of_le (fun n => hv n (d n)) (fun n => hm n (Nat.zero_le _))
  have hzero : Tendsto (fun n => (R n).val) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_sum_nat_add (fun k => v k (M k)))
      (tendsto_sum_nat_add (fun k => v k 0)) (fun n => (R n).property.1) (fun n => (R n).property.2)
  have hlim := tendsto_const_nhds (x := x) |>.sub hsD.hasSum.tendsto_sum_nat
  have eqn := tendsto_nhds_unique ((Filter.Tendsto.congr' (Eventually.of_forall hR)) hzero) hlim
  exact ⟨d, fun n => (step n (R n)).choose_spec.1, by linarith⟩

end Erdos264
