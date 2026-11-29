module

public import Erdos264KovacTao.Defs
public import Erdos264KovacTao.Separation
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

public section

open Filter Topology Finset
open scoped Asymptotics

namespace Erdos264

private theorem choose_width {F : ℕ → ℕ}
    (hF : Tendsto (fun n ↦ (F (n+1) : ℝ)/F n) atTop atTop) :
    ∃ c : ℕ → ℕ, Tendsto c atTop atTop ∧ (∃ N, Window F c N) ∧
      Tendsto (fun n => (c n : ℝ)/F n) atTop (𝓝 0) := by
  have ratio (K : ℕ) : ∀ᶠ n in atTop, 0 < F n ∧ K * F n ≤ F (n+1) := by
    filter_upwards [hF.eventually_gt_atTop ((K:ℝ)+1)] with n h
    have hne : F n ≠ 0 := by
      intro hn
      simp [hn] at h
      linarith [Nat.cast_nonneg (α := ℝ) K]
    have hpos : (0:ℝ) < F n := by exact_mod_cast Nat.pos_of_ne_zero hne
    refine ⟨Nat.pos_of_ne_zero hne,?_⟩
    have h' := (lt_div_iff₀ hpos).1 h
    exact_mod_cast (show (K:ℝ)*F n ≤ F (n+1) by nlinarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ratio 2)
  have htop : Tendsto F atTop atTop := by
    apply (tendsto_add_atTop_iff_nat N).1
    apply StrictMono.tendsto_atTop
    apply strictMono_nat_of_lt_succ
    intro k
    have := hN (k+N) (by omega)
    change F (k+N) < F (k+1+N)
    rw [show k+1+N = (k+N)+1 by omega]
    omega
  let c (n : ℕ) := F n / F (n-1)
  have hmul (n : ℕ) : c n * F (n-1) ≤ F n := Nat.div_mul_le_self _ _
  have hprev : Tendsto (fun n => F (n-1)) atTop atTop := htop.comp (tendsto_sub_atTop_nat 1)
  have hc : Tendsto c atTop atTop := by
    apply (tendsto_add_atTop_iff_nat 1).1
    apply tendsto_atTop.mpr
    intro K
    filter_upwards [ratio K] with n hn
    simpa [c] using (Nat.le_div_iff_mul_le hn.1).2 hn.2
  refine ⟨c,hc,?_,?_⟩
  · obtain ⟨m,hm⟩ := eventually_atTop.mp ((ratio 512).and (hprev.eventually_ge_atTop 4))
    refine ⟨m,fun n hn => ?_⟩
    obtain ⟨⟨hp,hr⟩,hp'⟩ := hm n hn
    exact ⟨hp,(show 4*c n ≤ F n by calc
      _ = c n*4 := Nat.mul_comm ..
      _ ≤ _ := (Nat.mul_le_mul_left (c n) hp').trans (hmul n)),
      hr,by simpa using hmul (n+1)⟩
  · have hlim : Tendsto (fun n => (1:ℝ)/F (n-1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hprev)
    apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _ hlim
    filter_upwards [htop.eventually_gt_atTop 0,hprev.eventually_gt_atTop 0] with n hn hp
    apply (div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hp)).2
    simpa using (show (c n : ℝ)* F (n-1) ≤ F n by exact_mod_cast hmul n)

private theorem rational_tail (s : ℕ → ℤ) (hs : Summable (recip s)) (m : ℕ)
    {q : ℚ} (hq : (q:ℝ) = ∑' n, recip s n) : ∃ r : ℚ, tail (recip s) m = r := by
  refine ⟨q - ∑ k ∈ range m, 1 / (s k : ℚ),?_⟩
  push_cast
  rw [hq, ← hs.sum_add_tsum_nat_add m]
  simp [tail,recip]

theorem erdos_264.variants.ko_tao_pos {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    ∃ a : ℕ → ℕ, IsIrrationalitySequence a ∧ (fun n ↦ (a n : ℝ)) ~[atTop] fun n ↦ (F n : ℝ) := by
  classical
  obtain ⟨c,hc,⟨N,hN⟩,hzero⟩ := choose_width hF
  let good (p : ℕ × ℚ) (s : ℕ → ℤ) := Fits F c p.1 s ∧ tail (recip s) p.1 = (p.2 : ℝ)
  let rep (p : ℕ × ℚ) : ℕ → ℤ := if h : ∃ s, good p s then h.choose else fun _ => 0
  let tag (n : ℕ) := (Encodable.decode (α := ℕ × ℚ) n.unpair.1).getD (0,0)
  let e (n : ℕ) := if 2*(rep (tag n) n) ≤ 2*(F n : ℤ)+c n then c n else 0
  let a (n : ℕ) := F n + e n
  have he (n : ℕ) : e n ≤ c n := by dsimp [e]; split <;> omega
  refine ⟨a,?_,?_⟩
  · intro b hu hl _ _
    obtain ⟨B,hB⟩ := bounded_integer hu hl
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hc.eventually_gt_atTop (2*B))
    let m := max M N
    let s (n : ℕ) : ℤ := a n + b n
    have hw : Window F c m := fun n hn => hN n (le_trans (le_max_right _ _) hn)
    have fits : Fits F c m s := by
      intro n hn
      have hbig := hM n (le_trans (le_max_left _ _) hn)
      have := abs_le.mp (hB n)
      have := he n
      dsimp [s,a]
      rw [abs_le]; omega
    rintro ⟨q,hq⟩
    obtain ⟨r,hr⟩ := rational_tail s (summable_fits hw fits) m (by simpa [s,recip] using hq)
    let p : ℕ × ℚ := (m,r)
    have hex : ∃ t, good p t := ⟨s,fits,hr⟩
    have hrep : good p (rep p) := by simpa [rep,hex] using hex.choose_spec
    have same := unique_tail hw fits hrep.1 (hr.trans hrep.2.symm)
    let n := Nat.pair (Encodable.encode p) m
    have hn : m ≤ n := Nat.right_le_pair _ _
    have htag : tag n = p := by simp only [tag,n,Nat.unpair_pair,Encodable.encodek,Option.getD_some]
    have hsame := same n hn
    have big := hM n (le_trans (le_max_left _ _) hn)
    have hb := abs_le.mp (hB n)
    change (F n + e n : ℕ) + b n = rep p n at hsame
    push_cast at hsame
    dsimp only [e] at hsame
    rw [htag] at hsame
    split at hsame <;> push_cast at hsame <;> omega
  · have hne : ∀ᶠ n in atTop, (F n : ℝ) ≠ 0 := eventually_atTop.mpr
      ⟨N,fun n hn => by exact_mod_cast (hN n hn).1.ne'⟩
    apply (Asymptotics.isEquivalent_iff_tendsto_one hne).2
    have he0 : Tendsto (fun n => (e n : ℝ)/F n) atTop (𝓝 0) :=
      squeeze_zero (fun _ => by positivity) (fun n => by gcongr; exact_mod_cast he n) hzero
    apply (show Tendsto (fun n => 1+(e n : ℝ)/F n) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.add he0).congr'
    filter_upwards [hne] with n hn
    simp [a,add_div,hn]

end Erdos264
