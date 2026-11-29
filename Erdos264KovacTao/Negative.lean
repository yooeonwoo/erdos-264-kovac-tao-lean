module

public import Erdos264KovacTao.Defs
public import Erdos264KovacTao.Interval
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

public section

open Filter
namespace Erdos264

private def after (n : ℕ) : ℕ ≃ Set.Ioi n where
  toFun k := ⟨k + (n+1), by change n < _; omega⟩
  invFun k := k.val - (n+1)
  left_inv k := by dsimp; omega
  right_inv k := by ext; have := k.property; change n < k.val at this; dsimp; omega

private theorem gap_bound {A J : ℝ} (hA : 0 < A) (hJ : 0 ≤ J) :
    1 / (A+1+J) - 1 / (A+1+(J+1)) ≤ 1 / A^2 := by
  have e : 1 / (A+1+J) - 1 / (A+1+(J+1)) =
      1 / ((A+1+J)*(A+1+(J+1))) := by field_simp; ring
  rw [e]
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq]
  exact mul_le_mul (by linarith) (by linarith) hA.le (by positivity)

private theorem width_bound {A S : ℝ} (hA : 0 < A) (hS : 0 ≤ S) (ha : S+1 ≤ A) :
    (S/4) * (1/A^2) ≤ 1/(A+1+0) - 1/(A+1+S) := by
  have h : (A+1)*(A+1+S) ≤ (2*A)*(2*A) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  simp only [add_zero]
  have eqn : 1/(A+1) - 1/(A+1+S) = S/((A+1)*(A+1+S)) := by field_simp; ring
  rw [eqn]
  calc
    _ = S / ((2*A)*(2*A)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left hS (by positivity) h

theorem erdos_264.variants.ko_tao_neg {a : ℕ → ℕ} (h₁ : StrictMono a) (h₂ : 0 ∉ Set.range a)
    (h₃ : Summable ((1 : ℝ) / a ·))
    (h₄ : ∃ C > 0, ∀ᶠ n in atTop, C ≤ a n ^ 2 * ∑' k : Set.Ioi n, (1 : ℝ) / a k ^ 2) :
    ¬IsIrrationalitySequence a := by
  classical
  obtain ⟨C, hC, hc⟩ := h₄
  obtain ⟨S, hS⟩ := exists_nat_gt (4/C)
  have hSC := (div_lt_iff₀ hC).mp hS
  have hpos (n : ℕ) : 0 < a n := Nat.pos_of_ne_zero (fun h => h₂ ⟨n,h⟩)
  have hA (n : ℕ) : (1 : ℝ) ≤ a n := by exact_mod_cast hpos n
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.and (h₁.tendsto_atTop.eventually_ge_atTop (S+1)))
  let M (n : ℕ) := if N ≤ n then S else 0
  let v (n j : ℕ) : ℝ := 1 / ((a n : ℝ)+1+j)
  let w (n : ℕ) : ℝ := 1 / (a n : ℝ)^2
  have hw : Summable w := h₃.of_nonneg_of_le (fun n => by dsimp [w]; positivity) (fun n => by
    apply one_div_le_one_div_of_le (by linarith [hA n])
    nlinarith [hA n])
  have hu : Summable (fun k => v k 0) := h₃.of_nonneg_of_le
    (fun n => by dsimp [v]; positivity) (fun n => by
      apply one_div_le_one_div_of_le (by linarith [hA n])
      simp)
  have hm (n : ℕ) : Antitone (v n) := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hl := hu.of_nonneg_of_le (fun n => show 0 ≤ v n (M n) by dsimp [v]; positivity)
    (fun n => hm n (Nat.zero_le _))
  have gap (n j : ℕ) (hj : j < M n) : v n j - v n (j+1) ≤
      tail (fun k => v k 0) (n+1) - tail (fun k => v k (M k)) (n+1) := by
    have hn : N ≤ n := by by_contra! hh; simp [M, hh.not_ge] at hj
    have hs := (hN n hn).1
    have et : tail w (n+1) = ∑' k : Set.Ioi n, (1:ℝ) / a k ^ 2 :=
      (after n).tsum_eq (fun k => (1:ℝ) / a k ^ 2)
    rw [← et] at hs
    have hAn : 0 < (a n : ℝ) := by exact_mod_cast hpos n
    calc
      _ ≤ 1 / (a n : ℝ)^2 := by simpa [v] using gap_bound hAn (Nat.cast_nonneg j)
      _ ≤ ((S:ℝ)/4) * tail w (n+1) := by
        apply (div_le_iff₀ (sq_pos_of_pos hAn)).2
        have H := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ S by positivity)
        nlinarith only [H,hSC]
      _ = ∑' k, ((S:ℝ)/4) * w (k+(n+1)) := (tsum_mul_left).symm
      _ ≤ ∑' k, (v (k+(n+1)) 0 - v (k+(n+1)) (M (k+(n+1)))) := by
        apply (((summable_nat_add_iff (n+1)).2 hw).mul_left _).tsum_le_tsum _
          (((summable_nat_add_iff (n+1)).2 hu).sub ((summable_nat_add_iff (n+1)).2 hl))
        intro k
        have hk : N ≤ k+(n+1) := by omega
        have ha := (hN _ hk).2
        simpa [M, hk, v, w] using width_bound (A := (a (k+(n+1)) : ℝ))
          (by exact_mod_cast hpos _) (Nat.cast_nonneg S) (by exact_mod_cast ha)
      _ = _ := ((summable_nat_add_iff (n+1)).2 hu).tsum_sub ((summable_nat_add_iff (n+1)).2 hl)
  have hlt : tail (fun k => v k (M k)) 0 < tail (fun k => v k 0) 0 := by
    simp only [tail, Nat.add_zero]
    apply hl.tsum_lt_tsum (fun k => hm k (Nat.zero_le _)) (i := N) _ hu
    have hspos : 0 < (S:ℝ) := lt_trans (by positivity : 0 < 4/C) hS
    dsimp [v, M]
    simp only [le_refl, ite_true, Nat.cast_zero, add_zero]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
  obtain ⟨d, hd, he⟩ := select_series v M (fun _ _ => by dsimp [v]; positivity) hm hu gap
    ⟨hq₁.le,hq₂.le⟩
  let b (n : ℕ) : ℤ := 1 + d n
  intro hall
  apply hall b ⟨1+(S:ℤ), by
    rintro _ ⟨n,rfl⟩
    have h := hd n
    have hh : M n ≤ S := by simp [M]; split <;> omega
    dsimp [b]; omega⟩ ⟨0, by rintro _ ⟨n,rfl⟩; dsimp [b]; positivity⟩
    (by rintro ⟨n,hn⟩; dsimp [b] at hn; omega)
    (by rintro ⟨n,hn⟩; dsimp [b] at hn; omega)
  refine ⟨q, he.symm.trans ?_⟩
  simp [v, b, add_assoc]

theorem erdos_264.parts.i : ¬IsIrrationalitySequence (2 ^ ·) := by
  apply erdos_264.variants.ko_tao_neg (pow_right_strictMono₀ (by decide))
    (by rintro ⟨n,hn⟩; exact (pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) hn)
  · simpa [one_div] using summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  · refine ⟨1/4, by norm_num, Eventually.of_forall (fun n => ?_)⟩
    push_cast
    let f (k : ℕ) : ℝ := 1 / ((2:ℝ)^k)^2
    have hs : Summable f := by
      simpa only [f, one_div, inv_pow, ← pow_mul, Nat.mul_comm 2] using
        summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ ((2:ℝ)^2)⁻¹) (by norm_num)
    have h := (hs.subtype (Set.Ioi n)).le_tsum (⟨n+1,by simp⟩ : Set.Ioi n)
      (fun _ _ => by dsimp [f]; positivity)
    calc
      (1:ℝ)/4 = (2^n)^2 * f (n+1) := by dsimp [f]; rw [pow_succ (2:ℝ) n]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end Erdos264
