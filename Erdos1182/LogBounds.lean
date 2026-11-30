import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified Kernel-Reducible Integer Bounds for `Real.log`

Provides pure `ℕ`/`ℤ` functions `logLoPair (num den : ℕ) : ℤ` and
`logHiPair (num den : ℕ) : ℤ` returning bounds scaled by `1 / 100000` for
`Real.log (num / den)` when `0 < num` and `0 < den`.
All computable operations use only `ℕ`/`ℤ` arithmetic (`+`, `-`, `*`, `Int.ediv`,
`natLog2`) so kernel `decide` reduces cleanly without `ℚ` or `native_decide`.
-/

namespace Erdos1182

open Real

/-- Structural-recursion binary logarithm so kernel `decide` reduces cleanly. -/
def natLog2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + natLog2Aux fuel (n / 2)

def natLog2 (n : ℕ) : ℕ := natLog2Aux n n

private lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    calc k + 1 ≤ k + 2 ^ k := Nat.add_le_add_left hpow k
      _ < 2 ^ k + 2 ^ k := Nat.add_lt_add_right ih (2 ^ k)
      _ = 2 ^ (k + 1) := by ring

private lemma natLog2Aux_bounds_nat :
    ∀ fuel n : ℕ, 0 < n → n < 2 ^ fuel →
      2 ^ natLog2Aux fuel n ≤ n ∧ n < 2 ^ (natLog2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn hlt
    omega
  | succ fuel ih =>
    intro n hn hlt
    unfold natLog2Aux
    split_ifs with h2
    · omega
    · have hn2 : 2 ≤ n := Nat.le_of_not_lt h2
      have hdiv_pos : 0 < n / 2 := Nat.div_pos hn2 (by decide)
      have hdiv_lt : n / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hlt
        omega
      obtain ⟨h1, h2'⟩ := ih (n / 2) hdiv_pos hdiv_lt
      rw [Nat.add_comm 1 (natLog2Aux fuel (n / 2)), Nat.pow_succ, Nat.pow_succ]
      omega

private lemma nat_log2_bounds {n : ℕ} (hn : 0 < n) :
    2 ^ natLog2 n ≤ n ∧ n < 2 ^ (natLog2 n + 1) :=
  natLog2Aux_bounds_nat n n hn (nat_lt_two_pow n)

/-- Pure `ℕ`/`ℤ` power-of-2 range reduction of `num / den` into `[2/3, 4/3)`. -/
def reducePow2Pair (num den : ℕ) : ℤ × ℕ × ℕ :=
  let k0 : ℤ := (natLog2 num : ℤ) - (natLog2 den : ℤ)
  let sn0 : ℕ := if 0 ≤ k0 then num else num * 2 ^ (-k0).toNat
  let sd0 : ℕ := if 0 ≤ k0 then den * 2 ^ k0.toNat else den
  if 3 * sn0 < 2 * sd0 then (k0 - 1, sn0 * 2, sd0)
  else if 3 * sn0 < 4 * sd0 then (k0, sn0, sd0)
  else (k0 + 1, sn0, sd0 * 2)

lemma reducePow2Pair_spec {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) :
    let res := reducePow2Pair num den
    0 < res.2.2 ∧ 2 * res.2.2 ≤ 3 * res.2.1 ∧ 3 * res.2.1 < 4 * res.2.2 ∧
      (num : ℝ) / (den : ℝ) = ((res.2.1 : ℝ) / (res.2.2 : ℝ)) * (2 : ℝ) ^ res.1 := by
  obtain ⟨hn1, hn2⟩ := nat_log2_bounds hnum
  obtain ⟨hd1, hd2⟩ := nat_log2_bounds hden
  set k0 : ℤ := (natLog2 num : ℤ) - (natLog2 den : ℤ)
  set sn0 : ℕ := if 0 ≤ k0 then num else num * 2 ^ (-k0).toNat
  set sd0 : ℕ := if 0 ≤ k0 then den * 2 ^ k0.toNat else den
  have hsd0_pos : 0 < sd0 := by
    dsimp only [sd0]
    split_ifs <;> positivity
  have hbounds0 : sd0 < 2 * sn0 ∧ sn0 < 2 * sd0 := by
    by_cases hk0 : 0 ≤ k0
    · have hlog : natLog2 num = natLog2 den + k0.toNat := by omega
      have hpow : 2 ^ natLog2 num = 2 ^ natLog2 den * 2 ^ k0.toNat := by
        rw [hlog, Nat.pow_add]
      have hsn : sn0 = num := if_pos hk0
      have hsd : sd0 = den * 2 ^ k0.toNat := if_pos hk0
      rw [Nat.pow_succ] at hn2 hd2
      rw [hsn, hsd]
      constructor
      · calc den * 2 ^ k0.toNat < (2 ^ natLog2 den * 2) * 2 ^ k0.toNat :=
              Nat.mul_lt_mul_of_pos_right hd2 (by positivity)
          _ = 2 * 2 ^ natLog2 num := by rw [hpow]; ring
          _ ≤ 2 * num := Nat.mul_le_mul_left 2 hn1
      · calc num < 2 ^ natLog2 num * 2 := hn2
          _ = 2 * (2 ^ natLog2 den * 2 ^ k0.toNat) := by rw [hpow]; ring
          _ ≤ 2 * (den * 2 ^ k0.toNat) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hd1)
    · have hk0' : ¬ 0 ≤ k0 := hk0
      have hlog : natLog2 den = natLog2 num + (-k0).toNat := by omega
      have hpow : 2 ^ natLog2 den = 2 ^ natLog2 num * 2 ^ (-k0).toNat := by
        rw [hlog, Nat.pow_add]
      have hsn : sn0 = num * 2 ^ (-k0).toNat := if_neg hk0'
      have hsd : sd0 = den := if_neg hk0'
      rw [Nat.pow_succ] at hn2 hd2
      rw [hsn, hsd]
      constructor
      · calc den < 2 ^ natLog2 den * 2 := hd2
          _ = 2 * (2 ^ natLog2 num * 2 ^ (-k0).toNat) := by rw [hpow]; ring
          _ ≤ 2 * (num * 2 ^ (-k0).toNat) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hn1)
      · calc num * 2 ^ (-k0).toNat < (2 ^ natLog2 num * 2) * 2 ^ (-k0).toNat :=
              Nat.mul_lt_mul_of_pos_right hn2 (by positivity)
          _ = 2 * 2 ^ natLog2 den := by rw [hpow]; ring
          _ ≤ 2 * den := Nat.mul_le_mul_left 2 hd1
  have hratio0 : (num : ℝ) / (den : ℝ) = ((sn0 : ℝ) / (sd0 : ℝ)) * (2 : ℝ) ^ k0 := by
    have hden_r : (den : ℝ) ≠ 0 := by positivity
    by_cases hk0 : 0 ≤ k0
    · have hk0_eq : (k0.toNat : ℤ) = k0 := Int.toNat_of_nonneg hk0
      have hsn : sn0 = num := if_pos hk0
      have hsd : sd0 = den * 2 ^ k0.toNat := if_pos hk0
      rw [hsn, hsd]
      push_cast
      have hz : (2 : ℝ) ^ k0.toNat = (2 : ℝ) ^ k0 := by
        rw [← zpow_natCast, hk0_eq]
      rw [hz]
      field_simp [hden_r, (by positivity : (2 : ℝ) ^ k0 ≠ 0)]
    · have hk0' : (-k0).toNat = -k0 := by omega
      have hsn : sn0 = num * 2 ^ (-k0).toNat := if_neg hk0
      have hsd : sd0 = den := if_neg hk0
      rw [hsn, hsd]
      push_cast
      have hz : (2 : ℝ) ^ (-k0).toNat = (2 : ℝ) ^ (-k0) := by
        rw [← zpow_natCast, hk0']
      rw [hz, zpow_neg]
      field_simp [hden_r, (by positivity : (2 : ℝ) ^ k0 ≠ 0)]
  dsimp only
  rw [show reducePow2Pair num den =
      if 3 * sn0 < 2 * sd0 then (k0 - 1, sn0 * 2, sd0)
      else if 3 * sn0 < 4 * sd0 then (k0, sn0, sd0)
      else (k0 + 1, sn0, sd0 * 2) from rfl]
  split_ifs with h1 h2
  · dsimp only
    refine ⟨hsd0_pos, by omega, by omega, ?_⟩
    rw [hratio0]
    conv_rhs => rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    push_cast
    ring
  · dsimp only
    exact ⟨hsd0_pos, by omega, by omega, hratio0⟩
  · dsimp only
    refine ⟨by positivity, by omega, by omega, ?_⟩
    rw [hratio0]
    conv_rhs => rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    push_cast
    ring

private lemma abs_log_div_sub_poly {y : ℝ} (hy : |y| ≤ 1 / 5) :
    |Real.log ((1 + y) / (1 - y)) - 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7)| ≤ 1 / 500000 := by
  have hy1 : |y| < 1 := lt_of_le_of_lt hy (by norm_num)
  have hny1 : |(-y)| < 1 := by simpa using hy1
  have hpos1 : 0 < 1 + y := by linarith [neg_le_abs y, abs_le.mp hy]
  have hpos2 : 0 < 1 - y := by linarith [abs_le.mp hy]
  rw [Real.log_div hpos1.ne' hpos2.ne']
  have z1 : |Real.log (1 - (-y)) + ∑ i ∈ Finset.range 8, (-y) ^ (i + 1) / (i + 1)| ≤
      |y| ^ (8 + 1) / (1 - |y|) := by
    have := Real.abs_log_sub_add_sum_range_le hny1 8
    simpa only [add_comm, abs_neg] using this
  have z2 : |Real.log (1 - y) + ∑ i ∈ Finset.range 8, y ^ (i + 1) / (i + 1)| ≤
      |y| ^ (8 + 1) / (1 - |y|) := by
    have := Real.abs_log_sub_add_sum_range_le hy1 8
    simpa only [add_comm] using this
  have hsum :
      (∑ i ∈ Finset.range 8, y ^ (i + 1) / (i + 1)) -
      (∑ i ∈ Finset.range 8, (-y) ^ (i + 1) / (i + 1)) =
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  have hsub :
      Real.log (1 + y) - Real.log (1 - y) - 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / 7) =
      (Real.log (1 - (-y)) + ∑ i ∈ Finset.range 8, (-y) ^ (i + 1) / (i + 1)) -
      (Real.log (1 - y) + ∑ i ∈ Finset.range 8, y ^ (i + 1) / (i + 1)) := by
    rw [← hsum]; ring
  rw [hsub]
  refine (abs_sub _ _).trans ?_
  have hpow : |y| ^ (8 + 1) / (1 - |y|) ≤ (1 / 5 : ℝ) ^ 9 / (4 / 5) := by
    apply div_le_div₀ (by positivity)
    · exact pow_le_pow_left₀ (abs_nonneg y) hy 9
    · linarith
    · linarith
  have hcomb : |y| ^ (8 + 1) / (1 - |y|) + |y| ^ (8 + 1) / (1 - |y|) ≤ 1 / 500000 := by
    linarith [hpow, show (2 : ℝ) * ((1 / 5 : ℝ) ^ 9 / (4 / 5)) ≤ 1 / 500000 by norm_num]
  exact (add_le_add z1 z2).trans hcomb

private lemma log_two_bounds :
    (6931469 / 10000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (6931474 / 10000000 : ℝ) := by
  have hx1 : |(-1 / 3 : ℝ)| < 1 := by norm_num
  have hx2 : |(1 / 3 : ℝ)| < 1 := by norm_num
  have z1 := Real.abs_log_sub_add_sum_range_le hx1 14
  have z2 := Real.abs_log_sub_add_sum_range_le hx2 14
  have hlog2 : Real.log (2 : ℝ) = Real.log (1 - (-1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hqsum :
      (69314717 / 100000000 : ℝ) ≤
        (∑ i ∈ Finset.range 14, (1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ)) -
        (∑ i ∈ Finset.range 14, (-1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ)) ∧
      (∑ i ∈ Finset.range 14, (1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ)) -
        (∑ i ∈ Finset.range 14, (-1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ)) ≤
        (69314719 / 100000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    constructor <;> norm_num
  have herr :
      |Real.log (2 : ℝ) -
        ((∑ i ∈ Finset.range 14, (1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ)) -
         (∑ i ∈ Finset.range 14, (-1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ)))| ≤
      21 / 100000000 := by
    have hpow1 : |(-1 / 3 : ℝ)| ^ (14 + 1) / (1 - |(-1 / 3 : ℝ)|) = 1 / 3 ^ 15 / (1 - 1 / 3) := by
      norm_num
    have hpow2 : |(1 / 3 : ℝ)| ^ (14 + 1) / (1 - |(1 / 3 : ℝ)|) = 1 / 3 ^ 15 / (1 - 1 / 3) := by
      norm_num
    have hdiff : Real.log (2 : ℝ) -
        ((∑ i ∈ Finset.range 14, (1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ)) -
         (∑ i ∈ Finset.range 14, (-1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ))) =
        (∑ i ∈ Finset.range 14, (-1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ) + Real.log (1 - (-1 / 3 : ℝ))) -
        (∑ i ∈ Finset.range 14, (1 / 3 : ℝ) ^ (i + 1) / (i + 1 : ℝ) + Real.log (1 - (1 / 3 : ℝ))) := by
      rw [hlog2]; ring
    rw [hdiff]
    refine (abs_sub _ _).trans ?_
    have hz := add_le_add z1 z2
    rw [hpow1, hpow2] at hz
    exact hz.trans (by norm_num)
  obtain ⟨hl, hr⟩ := abs_le.mp herr
  constructor <;> linarith [hqsum.1, hqsum.2]

/-- Exact numerator and denominator of `2 * (y + y^3/3 + y^5/5 + y^7/7)` for `y = p / q`. -/
def logPolyNum (p q : ℤ) : ℤ :=
  let p2 := p * p
  let q2 := q * q
  let p3 := p * p2
  let q4 := q2 * q2
  let p5 := p3 * p2
  let q6 := q4 * q2
  let p7 := p5 * p2
  2 * (105 * p * q6 + 35 * p3 * q4 + 21 * p5 * q2 + 15 * p7)

def logPolyDen (q : ℤ) : ℤ :=
  let q2 := q * q
  let q4 := q2 * q2
  105 * q * q2 * q4

/-- Kernel-reducible integer lower bound on `100000 * log (num / den)`. -/
def logLoPair (num den : ℕ) : ℤ :=
  let r := reducePow2Pair num den
  let k := r.1
  let sn := r.2.1
  let sd := r.2.2
  let p : ℤ := (sn : ℤ) - (sd : ℤ)
  let q : ℤ := (sn : ℤ) + (sd : ℤ)
  let pnum : ℤ := logPolyNum p q
  let pden : ℤ := logPolyDen q
  let ln2 : ℤ := if 0 ≤ k then 6931469 else 6931474
  (k * ln2 * pden + 10000000 * pnum - 20 * pden) / (100 * pden)

/-- Kernel-reducible integer upper bound on `100000 * log (num / den)`. -/
def logHiPair (num den : ℕ) : ℤ :=
  let r := reducePow2Pair num den
  let k := r.1
  let sn := r.2.1
  let sd := r.2.2
  let p : ℤ := (sn : ℤ) - (sd : ℤ)
  let q : ℤ := (sn : ℤ) + (sd : ℤ)
  let pnum : ℤ := logPolyNum p q
  let pden : ℤ := logPolyDen q
  let ln2 : ℤ := if 0 ≤ k then 6931474 else 6931469
  let N : ℤ := k * ln2 * pden + 10000000 * pnum + 20 * pden
  Int.neg ((-N) / (100 * pden))

private lemma logPoly_real {p q : ℤ} (hq : (q : ℝ) ≠ 0) :
    (logPolyNum p q : ℝ) / (logPolyDen q : ℝ) =
      2 * ((p : ℝ) / (q : ℝ) + ((p : ℝ) / (q : ℝ)) ^ 3 / 3 +
        ((p : ℝ) / (q : ℝ)) ^ 5 / 5 + ((p : ℝ) / (q : ℝ)) ^ 7 / 7) := by
  simp only [logPolyNum, logPolyDen]
  push_cast
  field_simp [hq]
  ring

private lemma int_ediv_mul_le {N D : ℤ} (hD : 0 < D) : (N / D : ℤ) * D ≤ N := by
  have hmod : 0 ≤ N % D := Int.emod_nonneg N hD.ne'
  have hdiv : D * (N / D) + N % D = N := Int.mul_ediv_add_emod N D
  linarith

lemma logLoPair_le_log {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) :
    (logLoPair num den : ℝ) / 100000 ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  obtain ⟨hsd_pos, hlo, hhi, hratio⟩ := reducePow2Pair_spec hnum hden
  set k := (reducePow2Pair num den).1
  set sn := (reducePow2Pair num den).2.1
  set sd := (reducePow2Pair num den).2.2
  have hsn_pos : 0 < sn := by omega
  have hs_pos : (0 : ℝ) < (sn : ℝ) / (sd : ℝ) := by positivity
  have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
      (k : ℝ) * Real.log 2 + Real.log ((sn : ℝ) / (sd : ℝ)) := by
    rw [hratio, Real.log_mul hs_pos.ne' (by positivity), Real.log_zpow, add_comm]
  set p : ℤ := (sn : ℤ) - (sd : ℤ)
  set q : ℤ := (sn : ℤ) + (sd : ℤ)
  have hq_pos : 0 < q := by omega
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hy_bound : |(p : ℝ) / (q : ℝ)| ≤ 1 / 5 := by
    have h1 : (2 : ℝ) * (sd : ℝ) ≤ 3 * (sn : ℝ) := by exact_mod_cast hlo
    have h2 : 3 * (sn : ℝ) < 4 * (sd : ℝ) := by exact_mod_cast hhi
    have hp_r : (p : ℝ) = (sn : ℝ) - (sd : ℝ) := by simp [p]
    have hq_eq : (q : ℝ) = (sn : ℝ) + (sd : ℝ) := by simp [q]
    rw [abs_le, le_div_iff₀ hq_r, div_le_iff₀ hq_r, hp_r, hq_eq]
    constructor <;> linarith
  have hs_eq_y : (sn : ℝ) / (sd : ℝ) = (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) := by
    have hsd_r : (sd : ℝ) ≠ 0 := by positivity
    have hp_r : (p : ℝ) = (sn : ℝ) - (sd : ℝ) := by simp [p]
    have hq_eq : (q : ℝ) = (sn : ℝ) + (sd : ℝ) := by simp [q]
    rw [hp_r, hq_eq]
    field_simp [hsd_r, hq_r.ne']
    ring
  have hpoly_err := abs_log_div_sub_poly hy_bound
  rw [← hs_eq_y, ← logPoly_real hq_r.ne'] at hpoly_err
  have hs_log_lo : (logPolyNum p q : ℝ) / (logPolyDen q : ℝ) - 1 / 500000 ≤
      Real.log ((sn : ℝ) / (sd : ℝ)) := by
    linarith [(abs_le.mp hpoly_err).1]
  set ln2 : ℤ := if 0 ≤ k then 6931469 else 6931474
  have hk_log_lo : (k : ℝ) * ((ln2 : ℝ) / 10000000) ≤ (k : ℝ) * Real.log 2 := by
    dsimp only [ln2]
    split_ifs with hk
    · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
      have hq2 : (6931469 / 10000000 : ℝ) ≤ Real.log 2 := log_two_bounds.1
      push_cast
      exact mul_le_mul_of_nonneg_left hq2 hk0
    · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
      have hq2 : Real.log 2 ≤ (6931474 / 10000000 : ℝ) := log_two_bounds.2
      push_cast
      exact mul_le_mul_of_nonpos_left hq2 hk0
  have hpden_pos : 0 < logPolyDen q := by
    unfold logPolyDen
    positivity
  have hpden_r : (0 : ℝ) < (logPolyDen q : ℝ) := by exact_mod_cast hpden_pos
  have hD_pos : 0 < 100 * logPolyDen q := by omega
  have hed := int_ediv_mul_le (N := k * ln2 * logPolyDen q + 10000000 * logPolyNum p q - 20 * logPolyDen q) hD_pos
  have hed_r : (logLoPair num den : ℝ) * ((100 * logPolyDen q : ℤ) : ℝ) ≤
      ((k * ln2 * logPolyDen q + 10000000 * logPolyNum p q - 20 * logPolyDen q : ℤ) : ℝ) := by
    exact_mod_cast hed
  have hdiv_r : (logLoPair num den : ℝ) / 100000 ≤
      (k : ℝ) * ((ln2 : ℝ) / 10000000) + (logPolyNum p q : ℝ) / (logPolyDen q : ℝ) - 1 / 500000 := by
    push_cast at hed_r
    have h1 : (logLoPair num den : ℝ) / 100000 =
        ((logLoPair num den : ℝ) * (100 * (logPolyDen q : ℝ))) / (10000000 * (logPolyDen q : ℝ)) := by
      field_simp [hpden_r.ne']
      ring
    have h2 : (k : ℝ) * ((ln2 : ℝ) / 10000000) + (logPolyNum p q : ℝ) / (logPolyDen q : ℝ) - 1 / 500000 =
        ((k : ℝ) * (ln2 : ℝ) * (logPolyDen q : ℝ) + 10000000 * (logPolyNum p q : ℝ) - 20 * (logPolyDen q : ℝ)) /
          (10000000 * (logPolyDen q : ℝ)) := by
      field_simp [hpden_r.ne']
      ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hed_r (by positivity)
  linarith

lemma log_le_logHiPair {num den : ℕ} (hnum : 0 < num) (hden : 0 < den) :
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (logHiPair num den : ℝ) / 100000 := by
  obtain ⟨hsd_pos, hlo, hhi, hratio⟩ := reducePow2Pair_spec hnum hden
  set k := (reducePow2Pair num den).1
  set sn := (reducePow2Pair num den).2.1
  set sd := (reducePow2Pair num den).2.2
  have hsn_pos : 0 < sn := by omega
  have hs_pos : (0 : ℝ) < (sn : ℝ) / (sd : ℝ) := by positivity
  have hlog_eq : Real.log ((num : ℝ) / (den : ℝ)) =
      (k : ℝ) * Real.log 2 + Real.log ((sn : ℝ) / (sd : ℝ)) := by
    rw [hratio, Real.log_mul hs_pos.ne' (by positivity), Real.log_zpow, add_comm]
  set p : ℤ := (sn : ℤ) - (sd : ℤ)
  set q : ℤ := (sn : ℤ) + (sd : ℤ)
  have hq_pos : 0 < q := by omega
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hy_bound : |(p : ℝ) / (q : ℝ)| ≤ 1 / 5 := by
    have h1 : (2 : ℝ) * (sd : ℝ) ≤ 3 * (sn : ℝ) := by exact_mod_cast hlo
    have h2 : 3 * (sn : ℝ) < 4 * (sd : ℝ) := by exact_mod_cast hhi
    have hp_r : (p : ℝ) = (sn : ℝ) - (sd : ℝ) := by simp [p]
    have hq_eq : (q : ℝ) = (sn : ℝ) + (sd : ℝ) := by simp [q]
    rw [abs_le, le_div_iff₀ hq_r, div_le_iff₀ hq_r, hp_r, hq_eq]
    constructor <;> linarith
  have hs_eq_y : (sn : ℝ) / (sd : ℝ) = (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) := by
    have hsd_r : (sd : ℝ) ≠ 0 := by positivity
    have hp_r : (p : ℝ) = (sn : ℝ) - (sd : ℝ) := by simp [p]
    have hq_eq : (q : ℝ) = (sn : ℝ) + (sd : ℝ) := by simp [q]
    rw [hp_r, hq_eq]
    field_simp [hsd_r, hq_r.ne']
    ring
  have hpoly_err := abs_log_div_sub_poly hy_bound
  rw [← hs_eq_y, ← logPoly_real hq_r.ne'] at hpoly_err
  have hs_log_hi : Real.log ((sn : ℝ) / (sd : ℝ)) ≤
      (logPolyNum p q : ℝ) / (logPolyDen q : ℝ) + 1 / 500000 := by
    linarith [(abs_le.mp hpoly_err).2]
  set ln2 : ℤ := if 0 ≤ k then 6931474 else 6931469
  have hk_log_hi : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((ln2 : ℝ) / 10000000) := by
    dsimp only [ln2]
    split_ifs with hk
    · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
      have hq2 : Real.log 2 ≤ (6931474 / 10000000 : ℝ) := log_two_bounds.2
      push_cast
      exact mul_le_mul_of_nonneg_left hq2 hk0
    · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
      have hq2 : (6931469 / 10000000 : ℝ) ≤ Real.log 2 := log_two_bounds.1
      push_cast
      exact mul_le_mul_of_nonpos_left hq2 hk0
  have hpden_pos : 0 < logPolyDen q := by
    unfold logPolyDen
    positivity
  have hpden_r : (0 : ℝ) < (logPolyDen q : ℝ) := by exact_mod_cast hpden_pos
  have hD_pos : 0 < 100 * logPolyDen q := by omega
  set N : ℤ := k * ln2 * logPolyDen q + 10000000 * logPolyNum p q + 20 * logPolyDen q
  have hed := int_ediv_mul_le (N := -N) hD_pos
  have hed_neg : N ≤ (logHiPair num den : ℤ) * (100 * logPolyDen q) := by
    rw [show logHiPair num den = -((-N) / (100 * logPolyDen q)) from rfl]
    linarith
  have hed_r : (N : ℝ) ≤ (logHiPair num den : ℝ) * ((100 * logPolyDen q : ℤ) : ℝ) := by
    exact_mod_cast hed_neg
  have hdiv_r : (k : ℝ) * ((ln2 : ℝ) / 10000000) + (logPolyNum p q : ℝ) / (logPolyDen q : ℝ) + 1 / 500000 ≤
      (logHiPair num den : ℝ) / 100000 := by
    push_cast [N] at hed_r
    have h1 : (logHiPair num den : ℝ) / 100000 =
        ((logHiPair num den : ℝ) * (100 * (logPolyDen q : ℝ))) / (10000000 * (logPolyDen q : ℝ)) := by
      field_simp [hpden_r.ne']
      ring
    have h2 : (k : ℝ) * ((ln2 : ℝ) / 10000000) + (logPolyNum p q : ℝ) / (logPolyDen q : ℝ) + 1 / 500000 =
        ((k : ℝ) * (ln2 : ℝ) * (logPolyDen q : ℝ) + 10000000 * (logPolyNum p q : ℝ) + 20 * (logPolyDen q : ℝ)) /
          (10000000 * (logPolyDen q : ℝ)) := by
      field_simp [hpden_r.ne']
      ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hed_r (by positivity)
  linarith

end Erdos1182
