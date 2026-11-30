import Erdos1182.ConfigModel

/-!
# New Upper Bound for Erdős Problem #1182

Proves `Erdos1182.erdos_1182_upper_eleven_halves : ∀ᶠ n : ℕ in Filter.atTop, 2 * Erdos1182.F n < 11 * n`
and `Erdos1182.erdos_1182_upper_six : ∀ᶠ n : ℕ in Filter.atTop, Erdos1182.F n < 6 * n`.

This resolves the upper bound half of Brandt's conjecture
(`Erdos1182.erdos_1182.variants.brandt_expects : ∀ᶠ n in Filter.atTop, 2 * n < F n ∧ F n < 6 * n`).
The lower bound half `2 * n < F n` remains open.
-/

namespace Erdos1182

open Filter

theorem erdos_1182_upper_eleven_halves :
    ∀ᶠ n : ℕ in Filter.atTop, 2 * Erdos1182.F n < 11 * n := by
  obtain ⟨r₀, hr₀9, hmain⟩ := exists_simple_connected_no_c5Loop
  rw [Filter.eventually_atTop]
  refine ⟨2 * max r₀ 256, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · have hr_ge : r₀ ≤ r := by omega
    have hr_pos : 1 ≤ r := by omega
    obtain ⟨G, hconn, hedg, hno_col⟩ := hmain r hr_ge
    have hnot : ¬ G.IsContained (c5Blowup (2 * (2 * r) - 1))ᶜ := by
      refine not_isContained_compl_c5Blowup G ?_
      rintro ⟨f, hf_card, hf_adj⟩
      have hf_bal : ∀ i : Fin 5, ((Finset.univ.filter fun v => f v = i).card : ℝ) ≤
          (103 / 256 : ℝ) * (2 * r : ℝ) := by
        intro i
        have h1 : (Finset.univ.filter fun v => f v = i).card ≤ (2 * (2 * r) - 1 + 4) / 5 :=
          hf_card i
        have hnat : 256 * (Finset.univ.filter fun v => f v = i).card ≤ 103 * (2 * r) := by
          omega
        have hr_r : ((256 * (Finset.univ.filter fun v => f v = i).card : ℕ) : ℝ) ≤
            ((103 * (2 * r) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr_r
        linarith
      obtain ⟨u, v, huv, hnot_loop⟩ := hno_col f hf_bal
      exact hnot_loop (hf_adj u v huv)
    have hpos_edg : 0 < G.edgeSet.ncard := by omega
    have hlt := F_lt_of_non_triangleGood (by omega : 1 ≤ 2 * r) G hconn hpos_edg hnot
    omega
  · have hr_ge : r₀ ≤ r := by omega
    have hr_pos : 1 ≤ 2 * r := by omega
    obtain ⟨G, hconn, hedg, hno_col⟩ := hmain r hr_ge
    have hnot0 : ¬ G.IsContained (c5Blowup (2 * (2 * r + 1) - 1))ᶜ := by
      refine not_isContained_compl_c5Blowup G ?_
      rintro ⟨f, hf_card, hf_adj⟩
      have hf_bal : ∀ i : Fin 5, ((Finset.univ.filter fun v => f v = i).card : ℝ) ≤
          (103 / 256 : ℝ) * (2 * r : ℝ) := by
        intro i
        have h1 : (Finset.univ.filter fun v => f v = i).card ≤ (2 * (2 * r + 1) - 1 + 4) / 5 :=
          hf_card i
        have hnat : 256 * (Finset.univ.filter fun v => f v = i).card ≤ 103 * (2 * r) := by
          omega
        have hr_r : ((256 * (Finset.univ.filter fun v => f v = i).card : ℕ) : ℝ) ≤
            ((103 * (2 * r) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr_r
        linarith
      obtain ⟨u, v, huv, hnot_loop⟩ := hno_col f hf_bal
      exact hnot_loop (hf_adj u v huv)
    let G' := attachPendant hr_pos G
    have hconn' : G'.Connected := attachPendant_connected hr_pos hconn
    have hnot' : ¬ G'.IsContained (c5Blowup (2 * (2 * r + 1) - 1))ᶜ :=
      attachPendant_not_isContained hr_pos hnot0
    have hedg' : G'.edgeSet.ncard = 11 * r + 1 := by
      rw [attachPendant_edgeSet_ncard hr_pos G, hedg]
    have hpos_edg' : 0 < G'.edgeSet.ncard := by omega
    have hlt := F_lt_of_non_triangleGood (by omega : 1 ≤ 2 * r + 1) G' hconn' hpos_edg' hnot'
    omega

theorem erdos_1182_upper_six :
    ∀ᶠ n : ℕ in Filter.atTop, Erdos1182.F n < 6 * n := by
  filter_upwards [erdos_1182_upper_eleven_halves, Filter.eventually_gt_atTop 0] with n hn hpos
  omega

end Erdos1182
