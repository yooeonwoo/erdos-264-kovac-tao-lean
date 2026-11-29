module

public import Erdos264KovacTao.Interval
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

public section

open Filter Topology

namespace Erdos264

/-- A lower bound on successive denominator ratios gives a uniform bound on every tail. -/
theorem geometric_tail_from {f g : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) {N : ℕ}
    (hN : ∀ n ≥ N, (0 < g n ∧ 2*g n ≤ g (n+1)) ∧ |f n| ≤ K/g n) :
    Summable f ∧ ∀ n ≥ N, |tail f n| ≤ 2*K / g n := by
  have maj (n : ℕ) (hn : N ≤ n) (k : ℕ) :
      ‖f (k+n)‖ ≤ K / g n * ((1:ℝ)/2)^k := by
    have growth : 2^k * g n ≤ g (k+n) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, show k+1+n = (k+n)+1 by omega]
        linarith [(hN (k+n) (by omega)).1.2]
    rw [Real.norm_eq_abs]
    refine (hN _ (by omega)).2.trans ?_
    calc
      _ ≤ K / (2^k*g n) := div_le_div_of_nonneg_left hK
        (mul_pos (by positivity) (hN n hn).1.1) growth
      _ = _ := by rw [div_pow, one_pow]; field_simp
  have hs (n : ℕ) (hn : N ≤ n) := (summable_geometric_two.mul_left (K / g n)).of_norm_bounded (maj n hn)
  refine ⟨(summable_nat_add_iff N).mp (hs N le_rfl), ?_⟩
  intro n hn
  calc
    |tail f n| ≤ ∑' k, ‖f (k+n)‖ := norm_tsum_le_tsum_norm ((summable_geometric_two.mul_left (K / g n)).of_nonneg_of_le (fun _ => norm_nonneg _) (maj n hn))
    _ ≤ ∑' k, K/g n * ((1:ℝ)/2)^k :=
      ((summable_geometric_two.mul_left (K / g n)).of_nonneg_of_le (fun _ => norm_nonneg _) (maj n hn)).tsum_le_tsum (maj n hn) (summable_geometric_two.mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_two]; ring

theorem geometric_tail {f g : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ᶠ n in atTop, 0 < g n ∧ 2 * g n ≤ g (n+1))
    (hf : ∀ᶠ n in atTop, |f n| ≤ K / g n) :
    Summable f ∧ ∀ᶠ n in atTop, |tail f n| ≤ 2*K / g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.and hf)
  obtain ⟨hs, ht⟩ := geometric_tail_from hK hN
  exact ⟨hs, eventually_atTop.mpr ⟨N, ht⟩⟩

theorem bounded_integer {b : ℕ → ℤ} (hu : BddAbove (Set.range b)) (hl : BddBelow (Set.range b)) :
    ∃ B : ℕ, ∀ n, |b n| ≤ (B : ℤ) := by
  obtain ⟨U, hU⟩ := hu
  obtain ⟨L, hL⟩ := hl
  refine ⟨U.natAbs + L.natAbs, fun n => ?_⟩
  have := hU (Set.mem_range_self n)
  have := hL (Set.mem_range_self n)
  rw [abs_le]
  omega

end Erdos264
