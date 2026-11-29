module

public import Erdos264KovacTao.Defs
public import Erdos264KovacTao.Estimates
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

public section

open Filter Topology Finset

namespace Erdos264

private theorem obstruction {A : ℕ → ℤ} {b : ℕ → ℤ} {B : ℕ}
    (hB : ∀ n, |b n| ≤ (B : ℤ)) (hA : Tendsto A atTop atTop)
    (hSq : ∀ n, A (n+1) = (A n)^2) :
    ¬ (∀ᶠ n in atTop, A (n+1) + b (n+1) - 1 =
      (A n + b n - 1) * (A n + b n)) := by
  intro hp
  obtain ⟨n, hn, hP⟩ := (hp.and (hA.eventually_gt_atTop
    ((B:ℤ)+1 + B*(B+1)))).exists
  rw [hSq] at hn
  have H : (2*b n-1)*A n = (b (n+1)-1) - b n*(b n-1) := by nlinarith
  have lin (k : ℕ) : |b k-1| ≤ (B:ℤ)+1 := by
    have := abs_le.mp (hB k)
    rw [abs_le]; omega
  have hApos : 0 ≤ A n := by
    have : 0 ≤ (B:ℤ)*(B+1) := by positivity
    omega
  have hodd : (1:ℤ) ≤ |2*b n-1| := by rw [le_abs]; omega
  have hbnd : A n ≤ |(2*b n-1)*A n| := by
    rw [abs_mul, abs_of_nonneg hApos]
    simpa using mul_le_mul_of_nonneg_right hodd hApos
  rw [H] at hbnd
  have hp' := mul_le_mul (hB n) (lin n) (abs_nonneg _) (by positivity : (0:ℤ) ≤ B)
  have hx := abs_sub (b (n+1)-1) (b n*(b n-1))
  rw [abs_mul] at hx
  linarith [lin (n+1)]

private theorem rational_recurrence (s : ℕ → ℤ) (hs₀ : ∀ n, s n ≠ 0)
    (hs : Summable (fun n => 1 / (s n : ℝ)))
    (hTail : ∀ᶠ n in atTop, tail (fun k => 1 / (s k : ℝ)) n ≠ 0)
    (hLim : ∃ l : ℝ, Tendsto (fun n => (∏ k ∈ range n, (s k : ℝ)) *
      tail (fun k => 1 / (s k : ℝ)) n) atTop (𝓝 l))
    {q : ℚ} (hq : (q:ℝ) = ∑' n, 1 / (s n : ℝ)) :
    ∀ᶠ n in atTop, s (n+1)-1 = (s n-1)*s n := by
  let D (n : ℕ) : ℤ := q.den * ∏ k ∈ range n, s k
  let u : ℕ → ℤ := Nat.rec q.num (fun n x => x*s n-D n)
  have hD (n : ℕ) : D (n+1) = D n * s n := by simp [D, prod_range_succ, mul_assoc]
  have hu (n : ℕ) : (Int.cast (u n) : ℝ) = (D n : ℝ) * tail (fun k => 1 / (s k : ℝ)) n := by
    induction n with
    | zero =>
      simp only [u,D,prod_range_zero,mul_one,Int.cast_natCast,tail,Nat.add_zero]
      rw [← hq, Rat.cast_def]
      field_simp
      rfl
    | succ n ih =>
      change ((u n * s n - D n : ℤ) : ℝ) = _
      push_cast
      rw [ih, tail_step hs n, hD]
      push_cast
      field_simp [show (s n : ℝ) ≠ 0 by exact_mod_cast hs₀ n]
      ring
  obtain ⟨l, hl⟩ := hLim
  have huLim : Tendsto (fun n => (Int.cast (u n) : ℝ)) atTop (𝓝 ((q.den:ℝ)*l)) := by
    apply (tendsto_const_nhds.mul hl).congr
    intro n
    rw [hu]
    simp [D, mul_assoc]
  have hdiff := (huLim.comp (tendsto_add_atTop_nat 1)).sub huLim
  have hzero : Tendsto (fun n => (Int.cast (u (n+1)):ℝ) - Int.cast (u n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hdiff
  have heq : ∀ᶠ n in atTop, u (n+1) = u n := by
    filter_upwards [hzero.eventually_lt_const (by norm_num : (0:ℝ)<1),
      hzero.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with n hn hm
    have h₁ : u (n+1) - u n < 1 := by exact_mod_cast hn
    have h₂ : -1 < u (n+1) - u n := by exact_mod_cast hm
    omega
  have step : ∀ᶠ n in atTop, D n = u n * (s n-1) := by
    filter_upwards [heq] with n hn
    change u n * s n - D n = u n at hn
    linarith
  filter_upwards [heq,step,(tendsto_add_atTop_nat 1).eventually step,hTail] with n hn hd hd' ht
  change D (n+1) = u (n+1) * (s (n+1)-1) at hd'
  rw [hD, hn, hd] at hd'
  have hDn : D n ≠ 0 := mul_ne_zero (by exact_mod_cast q.den_nz) (prod_ne_zero_iff.mpr (fun i _ => hs₀ i))
  have hun : u n ≠ 0 := by
    intro hh
    have := hu n
    rw [hh, Int.cast_zero] at this
    exact (mul_ne_zero (by exact_mod_cast hDn) ht) this.symm
  exact mul_left_cancel₀ hun (by linarith only [hd'])

theorem erdos_264.variants.example : IsIrrationalitySequence (fun n ↦ 2 ^ (2 ^ n)) := by
  intro b hbu hbl hnz _
  obtain ⟨B,hB⟩ := bounded_integer hbu hbl
  let A (n : ℕ) : ℤ := 2^(2^n : ℕ)
  let X (n : ℕ) : ℝ := A n
  let s n := A n + b n
  let f (n : ℕ) : ℝ := 1 / (s n : ℝ)
  have hA : Tendsto A atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℤ)<2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))
  have hX : Tendsto X atTop atTop := tendsto_intCast_atTop_atTop.comp hA
  have hsquare (n : ℕ) : A (n+1) = (A n)^2 := by simp only [A,pow_succ 2 n,pow_mul]
  have hsq (n : ℕ) : X (n+1) = (X n)^2 := by dsimp [X]; exact_mod_cast hsquare n
  have hxpos (n : ℕ) : 0 < X n := by dsimp [X,A]; positivity
  have sb (n : ℕ) : (s n : ℝ) = X n + b n := by simp [s,X]
  have bb (n : ℕ) : |(b n : ℝ)| ≤ B := by exact_mod_cast hB n
  have hg : ∀ᶠ n in atTop, 0 < X n ∧ 2*X n ≤ X (n+1) := by
    filter_upwards [hX.eventually_ge_atTop 2] with n h
    rw [hsq]; exact ⟨hxpos n,by nlinarith⟩
  have hsb : ∀ᶠ n in atTop, |f n| ≤ 2/X n := by
    filter_upwards [hX.eventually_gt_atTop (2*(B:ℝ))] with n h
    have := (abs_le.mp (bb n)).1
    have hp : 0 < (s n : ℝ) := by rw [sb]; linarith [hxpos n]
    rw [abs_of_pos (one_div_pos.mpr hp)]
    apply (div_le_div_iff₀ hp (hxpos n)).2
    rw [sb]; linarith
  obtain ⟨hs,hT⟩ := geometric_tail (by norm_num : (0:ℝ)≤2) hg hsb
  have hbdiv : Summable (fun n => (b n : ℝ)/X n) := by
    apply (geometric_tail (Nat.cast_nonneg B) hg _).1
    exact Eventually.of_forall (fun n => by rw [abs_div,abs_of_pos (hxpos n)]; gcongr; exact bb n)
  have hb0 := hbdiv.tendsto_atTop_zero
  have hfirst : Tendsto (fun n => X n * f n) atTop (𝓝 1) := by
    have H : Tendsto (fun n => 1+(b n : ℝ)/X n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hb0
    apply (show Tendsto (fun n => (1+(b n:ℝ)/X n)⁻¹) atTop (𝓝 1) by
      simpa using H.inv₀ (by norm_num)).congr
    intro n
    dsimp [f]; rw [sb, add_div' (b n : ℝ) 1 (X n) (hxpos n).ne']; simp [div_eq_mul_inv]
  have hrem : Tendsto (fun n => X n * tail f (n+1)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun n => 4 / X n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop hX)
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hT] with n h
    change |tail f (n+1)| ≤ 2*2 / X (n+1) at h
    rw [Real.norm_eq_abs, abs_mul,abs_of_pos (hxpos n)]
    calc
      _ ≤ X n * (2*2 / X (n+1)) := by gcongr
      _ = _ := by rw [hsq]; field_simp; norm_num
  have hnorm : Tendsto (fun n => X n * tail f n) atTop (𝓝 1) := by
    apply (show Tendsto (fun n => X n*f n + X n*tail f (n+1)) atTop (𝓝 1) by simpa using hfirst.add hrem).congr
    intro n
    rw [tail_step hs n, mul_add]
  have prod_identity (n : ℕ) : (∏ k ∈ range n, (s k : ℝ)) =
      X n / 2 * ∏ k ∈ range n, (1 + (b k : ℝ)/X k) := by
    induction n with
    | zero => norm_num [X,A]
    | succ n ih =>
      rw [prod_range_succ, prod_range_succ, ih,hsq,sb]
      field_simp [(hxpos n).ne']
  have hp := (Real.multipliable_one_add_of_summable hbdiv).hasProd.tendsto_prod_nat
  have hlim : ∃ l : ℝ, Tendsto (fun n => (∏ k ∈ range n, (s k : ℝ))*tail f n) atTop (𝓝 l) := by
    refine ⟨_, ((hp.mul hnorm).div_const 2).congr (fun n => ?_)⟩
    rw [prod_identity]; ring
  have hn (n : ℕ) : s n ≠ 0 := fun he => hnz ⟨n,by simpa [s,A] using he⟩
  rintro ⟨q,hq⟩
  apply obstruction hB hA hsquare
  apply rational_recurrence s hn hs _ hlim (by simpa [s,A] using hq)
  filter_upwards [hnorm.eventually_const_lt (by norm_num : (0:ℝ)<1)] with n h
  change tail f n ≠ 0
  exact right_ne_zero_of_mul (ne_of_gt h)

end Erdos264
