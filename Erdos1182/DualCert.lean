import Erdos1182.Defs
import Erdos1182.LogBounds
import Erdos1182.DualCertData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Certified Dual-LP Upper Bound on `Phi11` over the Balanced $C_5$ Polytope

Verifies by pure kernel `decide` on pure `ℤ`/`ℕ` arithmetic (zero `ℚ`, zero
`native_decide`, zero custom axioms) that for every `α : Fin 5 → ℝ` with
`∑ i, α i = 1` and `0 ≤ α i ≤ 103 / 256`, there exists `u : Fin 5 → ℝ`
(`∀ i, 0 < u i`) such that `Phi11 α u ≤ -1 / 250`.
-/

namespace Erdos1182

open Real

instance : DecidableRel C5Loop := fun i j =>
  inferInstanceAs (Decidable (i = j ∨ (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val))

lemma c5Loop_symm {i j : Fin 5} (h : C5Loop i j) : C5Loop j i := by
  fin_cases i <;> fin_cases j <;> revert h <;> decide

lemma c5Loop_add_right (k i j : Fin 5) : C5Loop (i + k) (j + k) ↔ C5Loop i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

lemma c5Loop_neg (i j : Fin 5) : C5Loop (-i) (-j) ↔ C5Loop i j := by
  fin_cases i <;> fin_cases j <;> decide

noncomputable def negEnt (x : ℝ) : ℝ :=
  if x = 0 then 0 else -x * Real.log x

noncomputable def Z (u α : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u i * u j * α i * α j else 0

noncomputable def Phi11 (α u : Fin 5 → ℝ) : ℝ :=
  (∑ i : Fin 5, negEnt (α i)) - 11 * (∑ i : Fin 5, α i * Real.log (u i)) +
    (11 / 2 : ℝ) * Real.log (Z u α)

/-- 5-dimensional integer box representing `[lo / 32768, hi / 32768]^5`. -/
@[ext]
structure IBox5 where
  l0 : ℤ
  l1 : ℤ
  l2 : ℤ
  l3 : ℤ
  l4 : ℤ
  u0 : ℤ
  u1 : ℤ
  u2 : ℤ
  u3 : ℤ
  u4 : ℤ
  deriving DecidableEq

def IBox5.lo (b : IBox5) (i : Fin 5) : ℤ :=
  match i with
  | 0 => b.l0
  | 1 => b.l1
  | 2 => b.l2
  | 3 => b.l3
  | 4 => b.l4

def IBox5.hi (b : IBox5) (i : Fin 5) : ℤ :=
  match i with
  | 0 => b.u0
  | 1 => b.u1
  | 2 => b.u2
  | 3 => b.u3
  | 4 => b.u4

def IBox5.setLo (b : IBox5) (axis : Fin 5) (val : ℤ) : IBox5 :=
  match axis with
  | 0 => { b with l0 := val }
  | 1 => { b with l1 := val }
  | 2 => { b with l2 := val }
  | 3 => { b with l3 := val }
  | 4 => { b with l4 := val }

def IBox5.setHi (b : IBox5) (axis : Fin 5) (val : ℤ) : IBox5 :=
  match axis with
  | 0 => { b with u0 := val }
  | 1 => { b with u1 := val }
  | 2 => { b with u2 := val }
  | 3 => { b with u3 := val }
  | 4 => { b with u4 := val }

def IBox5.inBox (b : IBox5) (α : Fin 5 → ℝ) : Prop :=
  ∀ i : Fin 5, (b.lo i : ℝ) / 32768 ≤ α i ∧ α i ≤ (b.hi i : ℝ) / 32768

def rootBoxInt : IBox5 :=
  { l0 := 6528, l1 := 0, l2 := 0, l3 := 0, l4 := 0,
    u0 := 13184, u1 := 13184, u2 := 13184, u3 := 13184, u4 := 13184 }

def symmPruneInt (b : IBox5) : Bool :=
  b.u0 < b.l1 || b.u0 < b.l2 || b.u0 < b.l3 || b.u0 < b.l4 || b.u1 < b.l4

def tightenSymmInt (b : IBox5) : IBox5 :=
  let u1 := min b.u1 b.u0
  let u2 := min b.u2 b.u0
  let u3 := min b.u3 b.u0
  let u4' := min b.u4 b.u0
  let l0 := max b.l0 (max b.l1 (max b.l2 (max b.l3 b.l4)))
  let u4 := min u4' u1
  let l1 := max b.l1 b.l4
  { l0 := l0, l1 := l1, l2 := b.l2, l3 := b.l3, l4 := b.l4,
    u0 := b.u0, u1 := u1, u2 := u2, u3 := u3, u4 := u4 }

def boxEmptyInt (b : IBox5) : Bool :=
  b.u0 < b.l0 || b.u1 < b.l1 || b.u2 < b.l2 || b.u3 < b.l3 || b.u4 < b.l4 ||
  32768 < (b.l0 + b.l1 + b.l2 + b.l3 + b.l4) ||
  (b.u0 + b.u1 + b.u2 + b.u3 + b.u4) < 32768

def tightenSimplexInt (b : IBox5) : IBox5 :=
  let sL := b.l0 + b.l1 + b.l2 + b.l3 + b.l4
  let sU := b.u0 + b.u1 + b.u2 + b.u3 + b.u4
  { l0 := max b.l0 (32768 - (sU - b.u0)),
    l1 := max b.l1 (32768 - (sU - b.u1)),
    l2 := max b.l2 (32768 - (sU - b.u2)),
    l3 := max b.l3 (32768 - (sU - b.u3)),
    l4 := max b.l4 (32768 - (sU - b.u4)),
    u0 := min b.u0 (32768 - (sL - b.l0)),
    u1 := min b.u1 (32768 - (sL - b.l1)),
    u2 := min b.u2 (32768 - (sL - b.l2)),
    u3 := min b.u3 (32768 - (sL - b.l3)),
    u4 := min b.u4 (32768 - (sL - b.l4)) }

def Zint5 (u0 u1 u2 u3 u4 m0 m1 m2 m3 m4 : ℤ) : ℤ :=
  u0 * u0 * m0 * m0 + u1 * u1 * m1 * m1 + u2 * u2 * m2 * m2 +
  u3 * u3 * m3 * m3 + u4 * u4 * m4 * m4 +
  2 * (u0 * u1 * m0 * m1 + u1 * u2 * m1 * m2 + u2 * u3 * m2 * m3 +
       u3 * u4 * m3 * m4 + u4 * u0 * m4 * m0)

def linTermInt (dw l u : ℤ) : ℤ :=
  if 0 < dw then dw * u else dw * l

def checkLeafInt (b : IBox5) (u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 : ℕ) (lamNum : ℤ) : Bool :=
  if 0 < u0 && 0 < u1 && 0 < u2 && 0 < u3 && 0 < u4 &&
     0 < c0 && 0 < c1 && 0 < c2 && 0 < c3 && 0 < c4 then
    let tb := tightenSimplexInt b
    if boxEmptyInt tb then true
    else
      let u0z : ℤ := u0; let u1z : ℤ := u1; let u2z : ℤ := u2; let u3z : ℤ := u3; let u4z : ℤ := u4
      let m0 := tb.l0 + tb.u0; let m1 := tb.l1 + tb.u1; let m2 := tb.l2 + tb.u2
      let m3 := tb.l3 + tb.u3; let m4 := tb.l4 + tb.u4
      let r0 := tb.u0 - tb.l0; let r1 := tb.u1 - tb.l1; let r2 := tb.u2 - tb.l2
      let r3 := tb.u3 - tb.l3; let r4 := tb.u4 - tb.l4
      let zm := Zint5 u0z u1z u2z u3z u4z m0 m1 m2 m3 m4
      if zm ≤ 0 then false
      else
        let qerr := Zint5 u0z u1z u2z u3z u4z r0 r1 r2 r3 r4
        let qm0 := u0z * (u0z * m0 + u1z * m1 + u4z * m4)
        let qm1 := u1z * (u0z * m0 + u1z * m1 + u2z * m2)
        let qm2 := u2z * (u1z * m1 + u2z * m2 + u3z * m3)
        let qm3 := u3z * (u2z * m2 + u3z * m3 + u4z * m4)
        let qm4 := u4z * (u3z * m3 + u4z * m4 + u0z * m0)
        let logZmHi := logHiPair zm.toNat 4398046511104
        let lc0 := logLoPair c0 128; let lc1 := logLoPair c1 128; let lc2 := logLoPair c2 128
        let lc3 := logLoPair c3 128; let lc4 := logLoPair c4 128
        let lu0 := logLoPair u0 32;  let lu1 := logLoPair u1 32;  let lu2 := logLoPair u2 32
        let lu3 := logLoPair u3 32;  let lu4 := logLoPair u4 32
        let Kq : ℤ := 11 * 65536 * 12800000
        let dw0 := Kq * qm0 - zm * (128 * (100000 + lc0 + 11 * lu0) + 100000 * lamNum)
        let dw1 := Kq * qm1 - zm * (128 * (100000 + lc1 + 11 * lu1) + 100000 * lamNum)
        let dw2 := Kq * qm2 - zm * (128 * (100000 + lc2 + 11 * lu2) + 100000 * lamNum)
        let dw3 := Kq * qm3 - zm * (128 * (100000 + lc3 + 11 * lu3) + 100000 * lamNum)
        let dw4 := Kq * qm4 - zm * (128 * (100000 + lc4 + 11 * lu4) + 100000 * lamNum)
        let linSum :=
          linTermInt dw0 tb.l0 tb.u0 + linTermInt dw1 tb.l1 tb.u1 +
          linTermInt dw2 tb.l2 tb.u2 + linTermInt dw3 tb.l3 tb.u3 +
          linTermInt dw4 tb.l4 tb.u4
        let sumC : ℤ := (c0 + c1 + c2 + c3 + c4 : ℕ)
        let lhs := zm * (6553600000 * (sumC + lamNum) + 11 * 4194304 * logZmHi - 11 * 838860800000) +
          11 * 419430400000 * qerr + 2 * linSum
        lhs ≤ -3355443200 * zm
  else false

def checkTreeInt : CertTree → IBox5 → Bool
  | .prune, b =>
      if symmPruneInt b then true
      else if boxEmptyInt (tightenSymmInt b) then true
      else false
  | .leaf u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 lamNum, b =>
      if symmPruneInt b then true
      else
        let b' := tightenSymmInt b
        if boxEmptyInt b' then true
        else checkLeafInt b' u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 lamNum
  | .split axis midNum midDen left right, b =>
      if symmPruneInt b then true
      else
        let b' := tightenSymmInt b
        if boxEmptyInt b' then true
        else if midDen = 0 || 32768 % midDen ≠ 0 then false
        else
          let mid : ℤ := (midNum : ℤ) * ((32768 / midDen : ℕ) : ℤ)
          checkTreeInt left (b'.setHi axis mid) && checkTreeInt right (b'.setLo axis mid)

/-! ### Kernel Verification of the Certificate Tree -/

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem cert_tree_ok : checkTreeInt certTree rootBoxInt = true := by
  decide

/-! ### Soundness Lemmas -/

private lemma negEnt_le_tangent {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    negEnt x ≤ c - (1 + Real.log c) * x := by
  unfold negEnt
  split_ifs with h0
  · subst h0
    linarith
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hc hpos)
    rw [Real.log_div hc.ne' hpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx
    have hsimp : x * (c / x - 1) = c - x := by field_simp
    rw [hsimp] at hmul
    linarith

private lemma Z_pos_of_simplex {u α : Fin 5 → ℝ} (hu : ∀ i, 0 < u i)
    (hnonneg : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin 5, α i = 1) : 0 < Z u α := by
  have hex : ∃ k : Fin 5, 0 < α k := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin 5, α i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hnonneg i)
    linarith
  rcases hex with ⟨k, hk⟩
  unfold Z
  have hterm : 0 < if C5Loop k k then u k * u k * α k * α k else 0 := by
    split_ifs with h
    · have := hu k; positivity
    · exact absurd (Or.inl rfl) h
  have hnonneg_ij : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∀ j ∈ (Finset.univ : Finset (Fin 5)),
      0 ≤ (if C5Loop i j then u i * u j * α i * α j else 0) := by
    intro i _ j _
    split_ifs
    · have := hu i; have := hu j; have := hnonneg i; have := hnonneg j; positivity
    · exact le_rfl
  refine lt_of_lt_of_le hterm ?_
  have hin : (if C5Loop k k then u k * u k * α k * α k else 0) ≤
      ∑ j : Fin 5, (if C5Loop k j then u k * u j * α k * α j else 0) :=
    Finset.single_le_sum (fun j hj => hnonneg_ij k (Finset.mem_univ k) j hj) (Finset.mem_univ k)
  refine hin.trans ?_
  exact Finset.single_le_sum
    (fun i hi => Finset.sum_nonneg fun j hj => hnonneg_ij i hi j hj) (Finset.mem_univ k)

private lemma Z_sub_Z_le {u α m r : Fin 5 → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hr : ∀ i, |α i - m i| ≤ r i) :
    Z u α - Z u m ≤
      2 * (∑ i : Fin 5, (∑ j : Fin 5, if C5Loop i j then u i * u j * m j else 0) * α i) -
      2 * Z u m + Z u r := by
  let δ : Fin 5 → ℝ := fun i => α i - m i
  have hterm : ∀ i j : Fin 5,
      (if C5Loop i j then u i * u j * α i * α j else 0) -
      (if C5Loop i j then u i * u j * m i * m j else 0) =
      (if C5Loop i j then u i * u j * m j * δ i else 0) +
      (if C5Loop i j then u i * u j * m i * δ j else 0) +
      (if C5Loop i j then u i * u j * δ i * δ j else 0) := by
    intro i j
    split_ifs <;> ring
  unfold Z
  simp only [← Finset.sum_sub_distrib, hterm, Finset.sum_add_distrib]
  have hsymm :
      (∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u i * u j * m i * δ j else 0) =
      (∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u i * u j * m j * δ i else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hiff : C5Loop j i ↔ C5Loop i j := ⟨c5Loop_symm, c5Loop_symm⟩
    simp only [hiff]
    split_ifs <;> ring
  have hlin :
      (∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u i * u j * m j * δ i else 0) =
      (∑ i : Fin 5, (∑ j : Fin 5, if C5Loop i j then u i * u j * m j else 0) * α i) -
      (∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u i * u j * m i * m j else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [δ, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hquad :
      (∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u i * u j * δ i * δ j else 0) ≤
      (∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u i * u j * r i * r j else 0) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · have h1 : δ i * δ j ≤ r i * r j := by
        calc δ i * δ j ≤ |δ i * δ j| := le_abs_self _
          _ = |δ i| * |δ j| := abs_mul _ _
          _ ≤ r i * r j := mul_le_mul (hr i) (hr j) (abs_nonneg _)
            (le_trans (abs_nonneg _) (hr i))
      have hmul : u i * u j ≥ 0 := mul_nonneg (hu i) (hu j)
      nlinarith
    · exact le_rfl
  linarith

private lemma inBox_tightenSymmInt {b : IBox5} {α : Fin 5 → ℝ} (hbox : b.inBox α)
    (h0 : ∀ i : Fin 5, α i ≤ α 0) (h14 : α 4 ≤ α 1) : (tightenSymmInt b).inBox α := by
  intro i
  have h00 := hbox 0; have h01 := hbox 1; have h02 := hbox 2; have h03 := hbox 3; have h04 := hbox 4
  simp only [IBox5.lo, IBox5.hi] at h00 h01 h02 h03 h04
  have ha1 := h0 1; have ha2 := h0 2; have ha3 := h0 3; have ha4 := h0 4
  have hlo : ∀ {x y : ℤ} {a : ℝ}, (x : ℝ) / 32768 ≤ a → (y : ℝ) / 32768 ≤ a →
      ((max x y : ℤ) : ℝ) / 32768 ≤ a := by
    intro x y a hx hy
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  have hhi : ∀ {x y : ℤ} {a : ℝ}, a ≤ (x : ℝ) / 32768 → a ≤ (y : ℝ) / 32768 →
      a ≤ ((min x y : ℤ) : ℝ) / 32768 := by
    intro x y a hx hy
    rcases le_total x y with h | h
    · rw [min_eq_left h]; exact hx
    · rw [min_eq_right h]; exact hy
  fin_cases i <;> simp only [tightenSymmInt, IBox5.lo, IBox5.hi]
  · exact ⟨hlo h00.1 (hlo (h01.1.trans ha1) (hlo (h02.1.trans ha2) (hlo (h03.1.trans ha3) (h04.1.trans ha4)))),
      h00.2⟩
  · exact ⟨hlo h01.1 (h04.1.trans h14), hhi h01.2 (ha1.trans h00.2)⟩
  · exact ⟨h02.1, hhi h02.2 (ha2.trans h00.2)⟩
  · exact ⟨h03.1, hhi h03.2 (ha3.trans h00.2)⟩
  · exact ⟨h04.1, hhi (hhi h04.2 (ha4.trans h00.2)) (hhi (h14.trans h01.2) (ha4.trans h00.2))⟩

private lemma inBox_tightenSimplexInt {b : IBox5} {α : Fin 5 → ℝ} (hbox : b.inBox α)
    (hsum : ∑ i : Fin 5, α i = 1) : (tightenSimplexInt b).inBox α := by
  have h0 := hbox 0; have h1 := hbox 1; have h2 := hbox 2; have h3 := hbox 3; have h4 := hbox 4
  simp only [IBox5.lo, IBox5.hi] at h0 h1 h2 h3 h4
  rw [Fin.sum_univ_five] at hsum
  have hlo : ∀ {x y : ℤ} {a : ℝ}, (x : ℝ) / 32768 ≤ a → (y : ℝ) / 32768 ≤ a →
      ((max x y : ℤ) : ℝ) / 32768 ≤ a := by
    intro x y a hx hy
    rcases le_total x y with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> assumption
  have hhi : ∀ {x y : ℤ} {a : ℝ}, a ≤ (x : ℝ) / 32768 → a ≤ (y : ℝ) / 32768 →
      a ≤ ((min x y : ℤ) : ℝ) / 32768 := by
    intro x y a hx hy
    rcases le_total x y with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> assumption
  intro i
  fin_cases i <;> simp only [tightenSimplexInt, IBox5.lo, IBox5.hi] <;>
    refine ⟨hlo ?_ ?_, hhi ?_ ?_⟩ <;> (push_cast; linarith)

private lemma not_inBox_of_boxEmptyInt {b : IBox5} (he : boxEmptyInt b = true)
    {α : Fin 5 → ℝ} (hsum : ∑ i : Fin 5, α i = 1) : ¬ b.inBox α := by
  intro hbox
  have h0 := hbox 0; have h1 := hbox 1; have h2 := hbox 2; have h3 := hbox 3; have h4 := hbox 4
  simp only [IBox5.lo, IBox5.hi] at h0 h1 h2 h3 h4
  rw [Fin.sum_univ_five] at hsum
  simp only [boxEmptyInt, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with ((((((h | h) | h) | h) | h) | h) | h) <;>
    (have hR : _ := Int.cast_lt (R := ℝ).mpr h; push_cast at hR; linarith)

private lemma not_inBox_of_symmPruneInt {b : IBox5} (hp : symmPruneInt b = true)
    {α : Fin 5 → ℝ} (h0 : ∀ i : Fin 5, α i ≤ α 0) (h14 : α 4 ≤ α 1) : ¬ b.inBox α := by
  intro hbox
  have h00 := hbox 0; have h01 := hbox 1; have h02 := hbox 2; have h03 := hbox 3; have h04 := hbox 4
  simp only [IBox5.lo, IBox5.hi] at h00 h01 h02 h03 h04
  have ha1 := h0 1; have ha2 := h0 2; have ha3 := h0 3; have ha4 := h0 4
  simp only [symmPruneInt, Bool.or_eq_true, decide_eq_true_eq] at hp
  rcases hp with ((((h | h) | h) | h) | h) <;>
    (have hR : _ := Int.cast_lt (R := ℝ).mpr h; linarith)

private lemma Zint5_eq (u m : Fin 5 → ℝ) (uz mz : Fin 5 → ℤ)
    (du dm : ℝ) (hdu : ∀ i, u i = (uz i : ℝ) / du) (hdm : ∀ i, m i = (mz i : ℝ) / dm)
    (hdune : du ≠ 0) (hdmne : dm ≠ 0) :
    Z u m = (Zint5 (uz 0) (uz 1) (uz 2) (uz 3) (uz 4) (mz 0) (mz 1) (mz 2) (mz 3) (mz 4) : ℝ) /
      (du * du * dm * dm) := by
  simp only [Z, Zint5, Fin.sum_univ_five, C5Loop]
  simp only [hdu, hdm]
  push_cast
  have hdecide : ∀ i j : Fin 5, (if i = j ∨ (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
      then (1 : ℝ) else 0) = _ := fun _ _ => rfl
  norm_num [Fin.ext_iff]
  field_simp [hdune, hdmne]
  ring

private lemma checkLeafInt_sound {b : IBox5} {u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 : ℕ} {lamNum : ℤ}
    (hcheck : checkLeafInt b u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 lamNum = true)
    {α : Fin 5 → ℝ} (hnonneg : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin 5, α i = 1)
    (hbox : b.inBox α) :
    let uR : Fin 5 → ℝ := fun i =>
      match i with
      | 0 => (u0 : ℝ) / 32 | 1 => (u1 : ℝ) / 32 | 2 => (u2 : ℝ) / 32
      | 3 => (u3 : ℝ) / 32 | 4 => (u4 : ℝ) / 32
    (∀ i : Fin 5, 0 < uR i) ∧ Phi11 α uR ≤ (-1 : ℝ) / 250 := by
  unfold checkLeafInt at hcheck
  by_cases hpos : (0 < u0 && 0 < u1 && 0 < u2 && 0 < u3 && 0 < u4 &&
     0 < c0 && 0 < c1 && 0 < c2 && 0 < c3 && 0 < c4) = true
  · rw [if_pos hpos] at hcheck
    by_cases hboxE : boxEmptyInt (tightenSimplexInt b) = true
    · exfalso
      exact not_inBox_of_boxEmptyInt hboxE hsum (inBox_tightenSimplexInt hbox hsum)
    · rw [if_neg hboxE] at hcheck
      let tb := tightenSimplexInt b
      let u0z : ℤ := u0; let u1z : ℤ := u1; let u2z : ℤ := u2; let u3z : ℤ := u3; let u4z : ℤ := u4
      let m0 := tb.l0 + tb.u0; let m1 := tb.l1 + tb.u1; let m2 := tb.l2 + tb.u2
      let m3 := tb.l3 + tb.u3; let m4 := tb.l4 + tb.u4
      let r0 := tb.u0 - tb.l0; let r1 := tb.u1 - tb.l1; let r2 := tb.u2 - tb.l2
      let r3 := tb.u3 - tb.l3; let r4 := tb.u4 - tb.l4
      let zm := Zint5 u0z u1z u2z u3z u4z m0 m1 m2 m3 m4
      by_cases hzm : zm ≤ 0
      · change (if zm ≤ 0 then false else _) = true at hcheck
        rw [if_pos hzm] at hcheck
        exact absurd hcheck (by decide)
      · change (if zm ≤ 0 then false else _) = true at hcheck
        rw [if_neg hzm] at hcheck
        have hzm_pos : (0 : ℤ) < zm := Int.lt_of_not_ge hzm
        have hzm_r : (0 : ℝ) < (zm : ℝ) := by exact_mod_cast hzm_pos
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
        have hu0 : 0 < u0 := hpos.1.1.1.1.1.1.1.1.1
        have hu1 : 0 < u1 := hpos.1.1.1.1.1.1.1.1.2
        have hu2 : 0 < u2 := hpos.1.1.1.1.1.1.1.2
        have hu3 : 0 < u3 := hpos.1.1.1.1.1.1.2
        have hu4 : 0 < u4 := hpos.1.1.1.1.1.2
        have hc0 : 0 < c0 := hpos.1.1.1.1.2
        have hc1 : 0 < c1 := hpos.1.1.1.2
        have hc2 : 0 < c2 := hpos.1.1.2
        have hc3 : 0 < c3 := hpos.1.2
        have hc4 : 0 < c4 := hpos.2
        let uR : Fin 5 → ℝ := fun i => match i with
          | 0 => (u0 : ℝ) / 32 | 1 => (u1 : ℝ) / 32 | 2 => (u2 : ℝ) / 32
          | 3 => (u3 : ℝ) / 32 | 4 => (u4 : ℝ) / 32
        let cR : Fin 5 → ℝ := fun i => match i with
          | 0 => (c0 : ℝ) / 128 | 1 => (c1 : ℝ) / 128 | 2 => (c2 : ℝ) / 128
          | 3 => (c3 : ℝ) / 128 | 4 => (c4 : ℝ) / 128
        let uz : Fin 5 → ℤ := fun i => match i with
          | 0 => u0z | 1 => u1z | 2 => u2z | 3 => u3z | 4 => u4z
        let mz : Fin 5 → ℤ := fun i => match i with
          | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4
        let rz : Fin 5 → ℤ := fun i => match i with
          | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | 4 => r4
        let mR : Fin 5 → ℝ := fun i => (mz i : ℝ) / 65536
        let rR : Fin 5 → ℝ := fun i => (rz i : ℝ) / 65536
        have huR_pos : ∀ i : Fin 5, 0 < uR i := by
          intro i; fin_cases i <;> simp [uR] <;> positivity
        have hcR_pos : ∀ i : Fin 5, 0 < cR i := by
          intro i; fin_cases i <;> simp [cR] <;> positivity
        refine ⟨huR_pos, ?_⟩
        have htb : tb.inBox α := inBox_tightenSimplexInt hbox hsum
        have hr_bound : ∀ i : Fin 5, |α i - mR i| ≤ rR i := by
          intro i
          have hi := htb i
          have hm_eq : mR i = ((tb.lo i : ℝ) / 32768 + (tb.hi i : ℝ) / 32768) / 2 := by
            fin_cases i <;> simp [mR, mz, m0, m1, m2, m3, m4, IBox5.lo, IBox5.hi] <;> ring
          have hr_eq : rR i = ((tb.hi i : ℝ) / 32768 - (tb.lo i : ℝ) / 32768) / 2 := by
            fin_cases i <;> simp [rR, rz, r0, r1, r2, r3, r4, IBox5.lo, IBox5.hi] <;> ring
          rw [hm_eq, hr_eq, abs_le]
          constructor <;> linarith
        have hZm_eq : Z uR mR = (zm : ℝ) / 4398046511104 := by
          have hz := Zint5_eq uR mR uz mz 32 65536
            (fun i => by fin_cases i <;> simp [uR, uz, u0z, u1z, u2z, u3z, u4z])
            (fun i => rfl) (by norm_num) (by norm_num)
          simpa [zm, uz, mz, show (32 : ℝ) * 32 * 65536 * 65536 = 4398046511104 by norm_num] using hz
        let qerr := Zint5 u0z u1z u2z u3z u4z r0 r1 r2 r3 r4
        have hZerr_eq : Z uR rR = (qerr : ℝ) / 4398046511104 := by
          have hz := Zint5_eq uR rR uz rz 32 65536
            (fun i => by fin_cases i <;> simp [uR, uz, u0z, u1z, u2z, u3z, u4z])
            (fun i => rfl) (by norm_num) (by norm_num)
          simpa [qerr, uz, rz, show (32 : ℝ) * 32 * 65536 * 65536 = 4398046511104 by norm_num] using hz
        have hZα_pos : 0 < Z uR α := Z_pos_of_simplex huR_pos hnonneg hsum
        have hZm_pos : 0 < Z uR mR := by rw [hZm_eq]; positivity
        have hent : ∑ i : Fin 5, negEnt (α i) ≤
            ∑ i : Fin 5, (cR i - (1 + Real.log (cR i)) * α i) :=
          Finset.sum_le_sum fun i _ => negEnt_le_tangent (hnonneg i) (hcR_pos i)
        have hlogZ : Real.log (Z uR α) ≤ Real.log (Z uR mR) + (Z uR α - Z uR mR) / Z uR mR := by
          have hsub := Real.log_le_sub_one_of_pos (div_pos hZα_pos hZm_pos)
          rw [Real.log_div hZα_pos.ne' hZm_pos.ne'] at hsub
          have hdiv : Z uR α / Z uR mR - 1 = (Z uR α - Z uR mR) / Z uR mR := by
            field_simp [hZm_pos.ne']
          linarith
        let qm0 := u0z * (u0z * m0 + u1z * m1 + u4z * m4)
        let qm1 := u1z * (u0z * m0 + u1z * m1 + u2z * m2)
        let qm2 := u2z * (u1z * m1 + u2z * m2 + u3z * m3)
        let qm3 := u3z * (u2z * m2 + u3z * m3 + u4z * m4)
        let qm4 := u4z * (u3z * m3 + u4z * m4 + u0z * m0)
        let qmz : Fin 5 → ℤ := fun i => match i with
          | 0 => qm0 | 1 => qm1 | 2 => qm2 | 3 => qm3 | 4 => qm4
        have hQm_eq : ∀ i : Fin 5,
            (∑ j : Fin 5, if C5Loop i j then uR i * uR j * mR j else 0) =
              (qmz i : ℝ) / (32 * 32 * 65536) := by
          intro i
          fin_cases i <;>
            simp [qmz, qm0, qm1, qm2, qm3, qm4, uR, u0z, u1z, u2z, u3z, u4z,
              mR, mz, Fin.sum_univ_five, C5Loop] <;>
            norm_num [Fin.ext_iff] <;> ring
        have hZdiff := Z_sub_Z_le (fun i => (huR_pos i).le) hr_bound
        have hZterm : (11 / 2 : ℝ) * ((Z uR α - Z uR mR) / Z uR mR) ≤
            (∑ i : Fin 5, (11 * 65536 * (qmz i : ℝ) / (zm : ℝ)) * α i) - 11 +
            (11 / 2 : ℝ) * (qerr : ℝ) / (zm : ℝ) := by
          have hdiv_le := div_le_div_of_nonneg_right hZdiff hZm_pos.le
          have hmul_le := mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0 : ℝ) ≤ (11 / 2 : ℝ))
          have hsum_eq : (∑ i : Fin 5, (∑ j : Fin 5, if C5Loop i j then uR i * uR j * mR j else 0) * α i) =
              ∑ i : Fin 5, ((qmz i : ℝ) / (32 * 32 * 65536)) * α i :=
            Finset.sum_congr rfl fun i _ => by rw [hQm_eq i]
          have hrew : (11 / 2 : ℝ) * ((2 * (∑ i : Fin 5, ((qmz i : ℝ) / (32 * 32 * 65536)) * α i) -
              2 * Z uR mR + Z uR rR) / Z uR mR) =
              (∑ i : Fin 5, (11 * 65536 * (qmz i : ℝ) / (zm : ℝ)) * α i) - 11 +
              (11 / 2 : ℝ) * (qerr : ℝ) / (zm : ℝ) := by
            rw [hZm_eq, hZerr_eq]
            have : (11 / 2 : ℝ) * ((2 * (∑ i : Fin 5, (qmz i : ℝ) / (32 * 32 * 65536) * α i) -
                2 * ((zm : ℝ) / 4398046511104) + (qerr : ℝ) / 4398046511104) /
                ((zm : ℝ) / 4398046511104)) =
                (11 * 4398046511104 / (zm : ℝ)) * (∑ i : Fin 5, (qmz i : ℝ) / (32 * 32 * 65536) * α i) -
                11 + (11 / 2 : ℝ) * (qerr : ℝ) / (zm : ℝ) := by
              field_simp [hzm_r.ne']
            rw [this, Finset.mul_sum]
            congr 1
            congr 1
            refine Finset.sum_congr rfl fun i _ => by
              field_simp [hzm_r.ne']
              ring
          rw [hsum_eq] at hmul_le
          linarith [hmul_le, hrew]
        let logZmHi := logHiPair zm.toNat 4398046511104
        have hlogZm : Real.log (Z uR mR) ≤ (logZmHi : ℝ) / 100000 := by
          have hzm_nat : 0 < zm.toNat := by omega
          have hzm_cast : ((zm.toNat : ℕ) : ℝ) = (zm : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hzm_pos.le
          rw [hZm_eq, ← hzm_cast]
          exact log_le_logHiPair hzm_nat (by decide)
        let lc : Fin 5 → ℤ := fun i => match i with
          | 0 => logLoPair c0 128 | 1 => logLoPair c1 128 | 2 => logLoPair c2 128
          | 3 => logLoPair c3 128 | 4 => logLoPair c4 128
        let lu : Fin 5 → ℤ := fun i => match i with
          | 0 => logLoPair u0 32 | 1 => logLoPair u1 32 | 2 => logLoPair u2 32
          | 3 => logLoPair u3 32 | 4 => logLoPair u4 32
        have hlc : ∀ i : Fin 5, (lc i : ℝ) / 100000 ≤ Real.log (cR i) := by
          intro i; fin_cases i <;> [exact logLoPair_le_log hc0 (by decide);
            exact logLoPair_le_log hc1 (by decide); exact logLoPair_le_log hc2 (by decide);
            exact logLoPair_le_log hc3 (by decide); exact logLoPair_le_log hc4 (by decide)]
        have hlu : ∀ i : Fin 5, (lu i : ℝ) / 100000 ≤ Real.log (uR i) := by
          intro i; fin_cases i <;> [exact logLoPair_le_log hu0 (by decide);
            exact logLoPair_le_log hu1 (by decide); exact logLoPair_le_log hu2 (by decide);
            exact logLoPair_le_log hu3 (by decide); exact logLoPair_le_log hu4 (by decide)]
        let Kq : ℤ := 11 * 65536 * 12800000
        let dw : Fin 5 → ℤ := fun i =>
          Kq * qmz i - zm * (128 * (100000 + lc i + 11 * lu i) + 100000 * lamNum)
        have hlin_α :
            (∑ i : Fin 5, (-(1 + Real.log (cR i)) - 11 * Real.log (uR i) +
              11 * 65536 * (qmz i : ℝ) / (zm : ℝ)) * α i) ≤
            (lamNum : ℝ) / 128 +
              ∑ i : Fin 5, ((dw i : ℝ) / (12800000 * (zm : ℝ))) * α i := by
          have hlam_split :
              ((lamNum : ℝ) / 128 + ∑ i : Fin 5, ((dw i : ℝ) / (12800000 * (zm : ℝ))) * α i) =
              ∑ i : Fin 5, ((lamNum : ℝ) / 128 + (dw i : ℝ) / (12800000 * (zm : ℝ))) * α i := by
            simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
          rw [hlam_split]
          refine Finset.sum_le_sum fun i _ => ?_
          have hcL := hlc i
          have huL := hlu i
          have hdw_eq : (lamNum : ℝ) / 128 + (dw i : ℝ) / (12800000 * (zm : ℝ)) =
              11 * 65536 * (qmz i : ℝ) / (zm : ℝ) -
                (1 + (lc i : ℝ) / 100000 + 11 * ((lu i : ℝ) / 100000)) := by
            simp only [dw, Kq]
            push_cast
            field_simp [hzm_r.ne']
            ring
          rw [hdw_eq]
          exact mul_le_mul_of_nonneg_right (by linarith) (hnonneg i)
        have hlin_box :
            ∑ i : Fin 5, ((dw i : ℝ) / (12800000 * (zm : ℝ))) * α i ≤
            (∑ i : Fin 5, (linTermInt (dw i) (tb.lo i) (tb.hi i) : ℝ)) /
              (12800000 * 32768 * (zm : ℝ)) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
          simp only [← div_eq_mul_inv]
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := htb i
          unfold linTermInt
          split_ifs with hdw
          · have hdw_r : (0 : ℝ) < (dw i : ℝ) / (12800000 * (zm : ℝ)) := by
              have h0 : (0 : ℝ) < dw i := by exact_mod_cast hdw
              positivity
            calc ((dw i : ℝ) / (12800000 * (zm : ℝ))) * α i
                ≤ ((dw i : ℝ) / (12800000 * (zm : ℝ))) * ((tb.hi i : ℝ) / 32768) :=
                    mul_le_mul_of_nonneg_left hi.2 hdw_r.le
              _ = ((dw i * tb.hi i : ℤ) : ℝ) / (12800000 * 32768 * (zm : ℝ)) := by
                    push_cast; ring
          · have hdw_r : (dw i : ℝ) / (12800000 * (zm : ℝ)) ≤ 0 := by
              have h0 : (dw i : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hdw)
              exact div_nonpos_of_nonpos_of_nonneg h0 (by positivity)
            calc ((dw i : ℝ) / (12800000 * (zm : ℝ))) * α i
                ≤ ((dw i : ℝ) / (12800000 * (zm : ℝ))) * ((tb.lo i : ℝ) / 32768) :=
                    mul_le_mul_of_nonneg_of_nonpos hi.1 hdw_r |> fun h => by
                      simpa [mul_comm] using mul_le_mul_of_nonpos_left hi.1 hdw_r
              _ = ((dw i * tb.lo i : ℤ) : ℝ) / (12800000 * 32768 * (zm : ℝ)) := by
                    push_cast; ring
        have hsumC : (∑ i : Fin 5, cR i) = ((c0 + c1 + c2 + c3 + c4 : ℕ) : ℝ) / 128 := by
          simp only [Fin.sum_univ_five, cR]; push_cast; ring
        have hphi_le :
            Phi11 α uR ≤
              ((c0 + c1 + c2 + c3 + c4 : ℕ) : ℝ) / 128 + (lamNum : ℝ) / 128 +
              (11 / 2 : ℝ) * ((logZmHi : ℝ) / 100000) - 11 +
              (11 / 2 : ℝ) * (qerr : ℝ) / (zm : ℝ) +
              (∑ i : Fin 5, (linTermInt (dw i) (tb.lo i) (tb.hi i) : ℝ)) /
                (12800000 * 32768 * (zm : ℝ)) := by
          unfold Phi11
          have hrearr :
              (∑ i : Fin 5, (cR i - (1 + Real.log (cR i)) * α i)) -
              11 * (∑ i : Fin 5, α i * Real.log (uR i)) +
              (∑ i : Fin 5, (11 * 65536 * (qmz i : ℝ) / (zm : ℝ)) * α i) =
              (∑ i : Fin 5, cR i) +
              ∑ i : Fin 5, (-(1 + Real.log (cR i)) - 11 * Real.log (uR i) +
                11 * 65536 * (qmz i : ℝ) / (zm : ℝ)) * α i := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]
            rw [sub_eq_add_neg (∑ i : Fin 5, cR i),
              sub_eq_add_neg _ (∑ i : Fin 5, 11 * (α i * Real.log (uR i))),
              add_assoc, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
          linarith [hent, hlogZ, hZterm, hlogZm, hlin_α, hlin_box, hsumC, hrearr]
        have hcheck_z :
            zm * (6553600000 * ((c0 + c1 + c2 + c3 + c4 : ℕ) + lamNum) +
              11 * 4194304 * logZmHi - 11 * 838860800000) +
            11 * 419430400000 * qerr +
            2 * ∑ i : Fin 5, linTermInt (dw i) (tb.lo i) (tb.hi i) ≤
            -3355443200 * zm := by
          simp only [Fin.sum_univ_five, decide_eq_true_eq] at hcheck ⊢
          simpa [tb, u0z, u1z, u2z, u3z, u4z, m0, m1, m2, m3, m4, r0, r1, r2, r3, r4,
            zm, qerr, qm0, qm1, qm2, qm3, qm4, logZmHi, lc, lu, Kq, dw, qmz,
            IBox5.lo, IBox5.hi] using hcheck
        have hcheck_r :
            (zm : ℝ) * (6553600000 * (((c0 + c1 + c2 + c3 + c4 : ℕ) : ℝ) + (lamNum : ℝ)) +
              11 * 4194304 * (logZmHi : ℝ) - 11 * 838860800000) +
            11 * 419430400000 * (qerr : ℝ) +
            2 * (∑ i : Fin 5, (linTermInt (dw i) (tb.lo i) (tb.hi i) : ℝ)) ≤
            -3355443200 * (zm : ℝ) := by
          exact_mod_cast hcheck_z
        have hfinal :
            ((c0 + c1 + c2 + c3 + c4 : ℕ) : ℝ) / 128 + (lamNum : ℝ) / 128 +
              (11 / 2 : ℝ) * ((logZmHi : ℝ) / 100000) - 11 +
              (11 / 2 : ℝ) * (qerr : ℝ) / (zm : ℝ) +
              (∑ i : Fin 5, (linTermInt (dw i) (tb.lo i) (tb.hi i) : ℝ)) /
                (12800000 * 32768 * (zm : ℝ)) ≤ (-1 : ℝ) / 250 := by
          have hden_pos : (0 : ℝ) < 838860800000 * (zm : ℝ) := by positivity
          rw [← mul_le_mul_iff_right₀ hden_pos]
          have hL :
              (((c0 + c1 + c2 + c3 + c4 : ℕ) : ℝ) / 128 + (lamNum : ℝ) / 128 +
                (11 / 2 : ℝ) * ((logZmHi : ℝ) / 100000) - 11 +
                (11 / 2 : ℝ) * (qerr : ℝ) / (zm : ℝ) +
                (∑ i : Fin 5, (linTermInt (dw i) (tb.lo i) (tb.hi i) : ℝ)) /
                  (12800000 * 32768 * (zm : ℝ))) * (838860800000 * (zm : ℝ)) =
              (zm : ℝ) * (6553600000 * (((c0 + c1 + c2 + c3 + c4 : ℕ) : ℝ) + (lamNum : ℝ)) +
                11 * 4194304 * (logZmHi : ℝ) - 11 * 838860800000) +
              11 * 419430400000 * (qerr : ℝ) +
              2 * (∑ i : Fin 5, (linTermInt (dw i) (tb.lo i) (tb.hi i) : ℝ)) := by
            field_simp [hzm_r.ne']
            ring
          have hR : ((-1 : ℝ) / 250) * (838860800000 * (zm : ℝ)) = -3355443200 * (zm : ℝ) := by ring
          linarith
        exact hphi_le.trans hfinal
  · rw [if_neg hpos] at hcheck
    exact absurd hcheck (by decide)

private lemma IBox5.lo_setHi (b : IBox5) (a : Fin 5) (q : ℤ) (i : Fin 5) :
    (b.setHi a q).lo i = b.lo i := by fin_cases a <;> fin_cases i <;> rfl

private lemma IBox5.hi_setHi_ne (b : IBox5) {a i : Fin 5} (h : i ≠ a) (q : ℤ) :
    (b.setHi a q).hi i = b.hi i := by
  fin_cases a <;> fin_cases i <;> first | exact absurd rfl h | rfl

private lemma IBox5.hi_setLo (b : IBox5) (a : Fin 5) (q : ℤ) (i : Fin 5) :
    (b.setLo a q).hi i = b.hi i := by fin_cases a <;> fin_cases i <;> rfl

private lemma IBox5.lo_setLo_ne (b : IBox5) {a i : Fin 5} (h : i ≠ a) (q : ℤ) :
    (b.setLo a q).lo i = b.lo i := by
  fin_cases a <;> fin_cases i <;> first | exact absurd rfl h | rfl

private lemma checkTreeInt_sound (t : CertTree) {b : IBox5}
    (hcheck : checkTreeInt t b = true)
    {α : Fin 5 → ℝ} (hnonneg : ∀ i, 0 ≤ α i) (hsum : ∑ i : Fin 5, α i = 1)
    (hbox : b.inBox α) (h0 : ∀ i : Fin 5, α i ≤ α 0) (h14 : α 4 ≤ α 1) :
    ∃ u : Fin 5 → ℝ, (∀ i, 0 < u i) ∧ Phi11 α u ≤ (-1 : ℝ) / 250 := by
  induction t generalizing b with
  | prune =>
    simp only [checkTreeInt] at hcheck
    cases hp : symmPruneInt b with
    | true => exact absurd hbox (not_inBox_of_symmPruneInt hp h0 h14)
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases hb : boxEmptyInt (tightenSymmInt b) with
      | true => exact absurd (inBox_tightenSymmInt hbox h0 h14) (not_inBox_of_boxEmptyInt hb hsum)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcheck
  | leaf u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 lamNum =>
    simp only [checkTreeInt] at hcheck
    cases hp : symmPruneInt b with
    | true => exact absurd hbox (not_inBox_of_symmPruneInt hp h0 h14)
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases hb : boxEmptyInt (tightenSymmInt b) with
      | true => exact absurd (inBox_tightenSymmInt hbox h0 h14) (not_inBox_of_boxEmptyInt hb hsum)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcheck
        exact ⟨_, checkLeafInt_sound hcheck hnonneg hsum (inBox_tightenSymmInt hbox h0 h14)⟩
  | split axis midNum midDen left right ihl ihr =>
    simp only [checkTreeInt] at hcheck
    cases hp : symmPruneInt b with
    | true => exact absurd hbox (not_inBox_of_symmPruneInt hp h0 h14)
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcheck
      cases hb : boxEmptyInt (tightenSymmInt b) with
      | true => exact absurd (inBox_tightenSymmInt hbox h0 h14) (not_inBox_of_boxEmptyInt hb hsum)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcheck
        cases hden : (midDen = 0 || 32768 % midDen ≠ 0) with
        | true =>
          simp only [hden, ↓reduceIte] at hcheck
          exact absurd hcheck Bool.false_ne_true
        | false =>
          simp only [hden, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
          have hb' := inBox_tightenSymmInt hbox h0 h14
          let mid : ℤ := (midNum : ℤ) * ((32768 / midDen : ℕ) : ℤ)
          by_cases hle : α axis ≤ (mid : ℝ) / 32768
          · refine ihl hcheck.1 ?_
            intro i
            rcases eq_or_ne i axis with rfl | hne
            · exact ⟨by rw [IBox5.lo_setHi]; exact (hb' i).1,
                by fin_cases i <;> simpa [IBox5.setHi, IBox5.hi, mid] using hle⟩
            · rw [IBox5.lo_setHi, IBox5.hi_setHi_ne _ hne]
              exact hb' i
          · refine ihr hcheck.2 ?_
            have hge : (mid : ℝ) / 32768 ≤ α axis := le_of_not_ge hle
            intro i
            rcases eq_or_ne i axis with rfl | hne
            · exact ⟨by fin_cases i <;> simpa [IBox5.setLo, IBox5.lo, mid] using hge,
                by rw [IBox5.hi_setLo]; exact (hb' i).2⟩
            · rw [IBox5.lo_setLo_ne _ hne, IBox5.hi_setLo]
              exact hb' i

lemma phi11_rot (k : Fin 5) (α u : Fin 5 → ℝ) :
    Phi11 (fun i => α (i + k)) (fun i => u (i + k)) = Phi11 α u := by
  unfold Phi11 Z
  have h1 : (∑ i : Fin 5, negEnt (α (i + k))) = ∑ i : Fin 5, negEnt (α i) :=
    Fintype.sum_equiv (Equiv.addRight k) _ _ fun _ => rfl
  have h2 : (∑ i : Fin 5, α (i + k) * Real.log (u (i + k))) =
      ∑ i : Fin 5, α i * Real.log (u i) :=
    Fintype.sum_equiv (Equiv.addRight k) _ _ fun _ => rfl
  have h3 : (∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u (i + k) * u (j + k) * α (i + k) * α (j + k) else 0) =
      ∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u i * u j * α i * α j else 0 := by
    refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun i => ?_
    refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun j => ?_
    simp [c5Loop_add_right]
  rw [h1, h2, h3]

lemma phi11_neg (α u : Fin 5 → ℝ) :
    Phi11 (fun i => α (-i)) (fun i => u (-i)) = Phi11 α u := by
  unfold Phi11 Z
  have h1 : (∑ i : Fin 5, negEnt (α (-i))) = ∑ i : Fin 5, negEnt (α i) :=
    Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ fun _ => rfl
  have h2 : (∑ i : Fin 5, α (-i) * Real.log (u (-i))) = ∑ i : Fin 5, α i * Real.log (u i) :=
    Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ fun _ => rfl
  have h3 : (∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u (-i) * u (-j) * α (-i) * α (-j) else 0) =
      ∑ i : Fin 5, ∑ j : Fin 5, if C5Loop i j then u i * u j * α i * α j else 0 := by
    refine Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ fun i => ?_
    refine Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ fun j => ?_
    simp [c5Loop_neg]
  rw [h1, h2, h3]

theorem dual_bound_on_polytope {α : Fin 5 → ℝ} (hnonneg : ∀ i, 0 ≤ α i)
    (hupper : ∀ i, α i ≤ 103 / 256) (hsum : ∑ i : Fin 5, α i = 1) :
    ∃ u : Fin 5 → ℝ, (∀ i, 0 < u i) ∧ Phi11 α u ≤ (-1 : ℝ) / 250 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5)) α ⟨0, Finset.mem_univ 0⟩
  let α₁ : Fin 5 → ℝ := fun i => α (i + k)
  have h1_nonneg : ∀ i, 0 ≤ α₁ i := fun i => hnonneg _
  have h1_upper : ∀ i, α₁ i ≤ 103 / 256 := fun i => hupper _
  have h1_sum : ∑ i : Fin 5, α₁ i = 1 := by
    have := Equiv.sum_comp (Equiv.addRight k : Fin 5 ≃ Fin 5) α
    simpa [α₁] using this.trans hsum
  have h1_max : ∀ i, α₁ i ≤ α₁ 0 := fun i => by
    simpa [α₁] using hk (i + k) (Finset.mem_univ _)
  have h1_0_lo : (51 : ℝ) / 256 ≤ α₁ 0 := by
    have h5 : 1 ≤ 5 * α₁ 0 := by
      calc (1 : ℝ) = ∑ i : Fin 5, α₁ i := h1_sum.symm
        _ ≤ ∑ _i : Fin 5, α₁ 0 := Finset.sum_le_sum fun i _ => h1_max i
        _ = 5 * α₁ 0 := by simp
    linarith
  have runSym : ∀ (β : Fin 5 → ℝ), (∀ i, 0 ≤ β i) → (∀ i, β i ≤ 103 / 256) →
      (∑ i : Fin 5, β i = 1) → (∀ i, β i ≤ β 0) → ((51 : ℝ) / 256 ≤ β 0) → β 4 ≤ β 1 →
      ∃ u : Fin 5 → ℝ, (∀ i, 0 < u i) ∧ Phi11 β u ≤ (-1 : ℝ) / 250 := by
    intro β hb_nn hb_up hb_sum hb_max hb_0 hb_14
    refine checkTreeInt_sound certTree cert_tree_ok hb_nn hb_sum ?_ hb_max hb_14
    intro i
    fin_cases i <;> simp only [rootBoxInt, IBox5.lo, IBox5.hi]
    · exact ⟨by norm_num; linarith [hb_0], by norm_num; linarith [hb_up 0]⟩
    · exact ⟨by norm_num; exact hb_nn _, by norm_num; exact hb_up _⟩
    · exact ⟨by norm_num; exact hb_nn _, by norm_num; exact hb_up _⟩
    · exact ⟨by norm_num; exact hb_nn _, by norm_num; exact hb_up _⟩
    · exact ⟨by norm_num; exact hb_nn _, by norm_num; exact hb_up _⟩
  by_cases h14 : α₁ 4 ≤ α₁ 1
  · obtain ⟨u₁, hu₁, hphi₁⟩ := runSym α₁ h1_nonneg h1_upper h1_sum h1_max h1_0_lo h14
    refine ⟨fun i => u₁ (i - k), fun i => hu₁ _, ?_⟩
    have hrot := phi11_rot k α (fun i => u₁ (i - k))
    have hu_eq : (fun i => u₁ ((i + k) - k)) = u₁ := by funext i; simp
    rw [hu_eq] at hrot
    rw [← hrot]
    exact hphi₁
  · let α₂ : Fin 5 → ℝ := fun i => α₁ (-i)
    have h2_nonneg : ∀ i, 0 ≤ α₂ i := fun i => h1_nonneg (-i)
    have h2_upper : ∀ i, α₂ i ≤ 103 / 256 := fun i => h1_upper (-i)
    have h2_sum : ∑ i : Fin 5, α₂ i = 1 := by
      have := Equiv.sum_comp (Equiv.neg (Fin 5) : Fin 5 ≃ Fin 5) α₁
      simpa [α₂] using this.trans h1_sum
    have h2_max : ∀ i, α₂ i ≤ α₂ 0 := fun i => by simpa [α₂] using h1_max (-i)
    have h2_0_lo : (51 : ℝ) / 256 ≤ α₂ 0 := by simpa [α₂] using h1_0_lo
    have h2_14 : α₂ 4 ≤ α₂ 1 := by
      have h4eq : (-4 : Fin 5) = 1 := by decide
      have h1eq : (-1 : Fin 5) = 4 := by decide
      simp only [α₂, h4eq, h1eq]
      exact (not_le.mp h14).le
    obtain ⟨u₂, hu₂, hphi₂⟩ := runSym α₂ h2_nonneg h2_upper h2_sum h2_max h2_0_lo h2_14
    let u₁ : Fin 5 → ℝ := fun i => u₂ (-i)
    have hneg := phi11_neg α₁ u₁
    have hu_neg : (fun i => u₁ (-i)) = u₂ := by funext i; simp [u₁]
    rw [hu_neg] at hneg
    have hphi₁ : Phi11 α₁ u₁ ≤ (-1 : ℝ) / 250 := by rw [← hneg]; exact hphi₂
    refine ⟨fun i => u₁ (i - k), fun i => by simp [u₁]; exact hu₂ _, ?_⟩
    have hrot := phi11_rot k α (fun i => u₁ (i - k))
    have hu_eq : (fun i => u₁ ((i + k) - k)) = u₁ := by funext i; simp
    rw [hu_eq] at hrot
    rw [← hrot]
    exact hphi₁

end Erdos1182
