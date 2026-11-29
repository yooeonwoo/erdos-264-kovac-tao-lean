module

public import Erdos264KovacTao.Estimates
import Mathlib.Tactic

public section

open Filter
namespace Erdos264

@[expose] def Window (F c : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ n ≥ m, 0 < F n ∧ 4*c n ≤ F n ∧ 512*F n ≤ F (n+1) ∧ c (n+1)*F n ≤ F (n+1)

@[expose] def Fits (F c : ℕ → ℕ) (m : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ n ≥ m, |s n - (F n : ℤ)| ≤ 2 * (c n : ℤ)

noncomputable abbrev recip (s : ℕ → ℤ) (n : ℕ) : ℝ := 1 / (s n : ℝ)

private theorem limits_at {F c : ℕ → ℕ} {m n : ℕ} (hw : Window F c m)
    {s : ℕ → ℤ} (hs : Fits F c m s) (hn : m ≤ n) :
    (0 : ℝ) < s n ∧ (F n : ℝ)/2 ≤ s n ∧ (s n : ℝ) ≤ 2*(F n : ℝ) := by
  obtain ⟨hp, hc, _, _⟩ := hw n hn
  obtain ⟨hl,hu⟩ := abs_le.mp (hs n hn)
  have p : (0:ℝ) < F n := by exact_mod_cast hp
  have h₁ : -(2*(c n:ℝ)) ≤ (s n : ℝ) - F n := by exact_mod_cast hl
  have h₂ : (s n:ℝ) - F n ≤ 2*(c n:ℝ) := by exact_mod_cast hu
  have h₃ : 4*(c n:ℝ) ≤ F n := by exact_mod_cast hc
  exact ⟨by linarith, by linarith, by linarith⟩

theorem summable_fits {F c : ℕ → ℕ} {m : ℕ} (hw : Window F c m)
    {s : ℕ → ℤ} (hs : Fits F c m s) : Summable (recip s) := by
  refine (geometric_tail_from (by norm_num : (0:ℝ) ≤ 2) (g := fun n => (F n : ℝ)) (N := m) ?_).1
  intro n hn
  obtain ⟨hp,_,hg,_⟩ := hw n hn
  obtain ⟨hp',hl,_⟩ := limits_at hw hs hn
  have hF : (0:ℝ) < F n := by exact_mod_cast hp
  refine ⟨⟨hF,by exact_mod_cast (show 2*F n ≤ F (n+1) by omega)⟩,?_⟩
  rw [abs_of_pos (one_div_pos.mpr hp')]
  exact (div_le_div_iff₀ hp' hF).2 (by linarith)

private theorem reciprocal_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |1/x - 1/y| = |x-y| / (x*y) := by
  rw [show 1/x - 1/y = (y-x)/(x*y) by field_simp, abs_div,abs_of_pos (mul_pos hx hy),abs_sub_comm]

/-- On a sufficiently sparse tail, the first unequal denominator distinguishes the sums. -/
theorem unique_tail {F c : ℕ → ℕ} {m : ℕ} {s t : ℕ → ℤ}
    (hw : Window F c m) (hs : Fits F c m s) (ht : Fits F c m t)
    (he : tail (recip s) m = tail (recip t) m) : ∀ n ≥ m, s n = t n := by
  let d n := recip s n - recip t n
  let X (n : ℕ) : ℝ := F n
  have hp (n : ℕ) (hn : m ≤ n) : 0 < X n := by dsimp [X]; exact_mod_cast (hw n hn).1
  have hra (n : ℕ) (hn : m ≤ n) : 512 * X n ≤ X (n+1) := by dsimp [X]; exact_mod_cast (hw n hn).2.2.1
  have hd (i : ℕ) (hi : m ≤ i) :
      |d (i+1)| ≤ (1/32) / (X i)^2 := by
    let k := i+1
    have hk : m ≤ k := by dsimp [k]; omega
    obtain ⟨h₁, h₂, _⟩ := limits_at hw hs hk
    obtain ⟨h₃, h₄, _⟩ := limits_at hw ht hk
    have gap : |(s k : ℝ) - t k| ≤ 4*(c k:ℝ) := by
      obtain ⟨ha,hb⟩ := abs_le.mp (hs k hk)
      obtain ⟨he,hf⟩ := abs_le.mp (ht k hk)
      exact_mod_cast (show |s k - t k| ≤ 4*(c k : ℤ) by rw [abs_le]; omega)
    have prod := mul_le_mul h₂ h₄ (by positivity) h₁.le
    have hc : (c k:ℝ)*X i ≤ X k := by dsimp [X,k]; exact_mod_cast (hw i hi).2.2.2
    have B : 512*(c k:ℝ)*(X i)^2 ≤ (X k)^2 := by
      calc
        _ = ((c k:ℝ)*X i) * (512*X i) := by ring
        _ ≤ (X k)*(X k) := mul_le_mul hc (hra i hi) (by positivity [hp i hi]) (hp k hk).le
        _ = _ := (sq _).symm
    change |1/(s k : ℝ) - 1/(t k : ℝ)| ≤ _
    rw [reciprocal_diff h₁ h₃]
    apply (div_le_div_iff₀ (mul_pos h₁ h₃) (sq_pos_of_pos (hp i hi))).2
    have H := mul_le_mul_of_nonneg_right gap (sq_nonneg (X i))
    change X k/2 * (X k/2) ≤ _ at prod
    nlinarith only [B,prod,H]
  have bounds := geometric_tail_from (f := fun i => d (i+1)) (g := fun i => X i ^ 2)
    (by norm_num : (0:ℝ) ≤ 1/32) (N := m) (by
      intro i hi
      have H : 2*X i ≤ X (i+1) := by linarith [hra i hi,hp i hi]
      have H' := mul_self_le_mul_self (by positivity [hp i hi]) H
      exact ⟨⟨sq_pos_of_pos (hp i hi), by nlinarith [sq_nonneg (X i)]⟩,hd i hi⟩)
  have Hs := summable_fits hw hs
  have Ht := summable_fits hw ht
  have next (i : ℕ) (hi : m ≤ i) (h : tail (recip s) i = tail (recip t) i) :
      s i = t i ∧ tail (recip s) (i+1) = tail (recip t) (i+1) := by
    rw [tail_step Hs i,tail_step Ht i] at h
    have dsum : tail (fun k => d (k+1)) i =
        tail (recip s) (i+1) - tail (recip t) (i+1) := by
      simp only [tail, d, Nat.add_assoc]
      exact ((summable_nat_add_iff _).2 Hs).tsum_sub ((summable_nat_add_iff _).2 Ht)
    have bd := bounds.2 i hi
    rw [dsum, show tail (recip s) (i+1)-tail (recip t) (i+1) = -(recip s i-recip t i) by linarith,
      abs_neg] at bd
    have hst : s i = t i := by
      by_contra hne
      obtain ⟨hs₁,_,hs₂⟩ := limits_at hw hs hi
      obtain ⟨ht₁,_,ht₂⟩ := limits_at hw ht hi
      have G : (1:ℝ) ≤ |(s i : ℝ)-t i| := by
        exact_mod_cast (show (1:ℤ) ≤ |s i - t i| by rw [le_abs]; omega)
      change |1/(s i : ℝ)-1/(t i : ℝ)| ≤ _ at bd
      rw [reciprocal_diff hs₁ ht₁] at bd
      have H := (div_le_div_iff₀ (mul_pos hs₁ ht₁) (sq_pos_of_pos (hp i hi))).mp bd
      have P := mul_le_mul hs₂ ht₂ ht₁.le (by positivity)
      have T := mul_le_mul_of_nonneg_right G (sq_nonneg (X i))
      change _ ≤ (2*X i)*(2*X i) at P
      nlinarith only [H,P,T,sq_pos_of_pos (hp i hi)]
    refine ⟨hst,?_⟩
    simp only [recip,hst] at h
    linarith
  have go (n : ℕ) (hn : m ≤ n) : tail (recip s) n = tail (recip t) n := by
    induction n, hn using Nat.le_induction with
    | base => exact he
    | succ n hn ih => exact (next n hn ih).2
  exact fun n hn => (next n hn (go n hn)).1

end Erdos264
