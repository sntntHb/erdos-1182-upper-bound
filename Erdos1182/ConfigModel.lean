import Erdos1182.Defs
import Erdos1182.DualCert
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Perm

/-!
# Configuration Model Bounds for 11-Regular Graphs and $C_5$ Homomorphisms

Establishes for `d = 11` and `m = 2 * r`:
1. Exact pairing count `card (Pairing α) * (2^E * E!) = (2 * E)!` and exact fiber sizes
   under `equivToPairing`.
2. Elementary two-stage Markov + switching simplicity lower bound:
   `card Ω_simple ≥ (1 / (4 * Real.exp 132)) * card Ω` for `r ≥ 150000000`.
3. Elementary Vandermonde + log-concavity connectivity upper bound:
   `card {σ simple ∧ ¬ connected} ≤ 3 * (r : ℝ)^(-7) * card Ω`.
4. Exact multinomial generating-function first-moment bound via `Phi11`, yielding
   `exists_simple_connected_no_c5Loop`.
-/

namespace Erdos1182

open SimpleGraph Finset

abbrev HalfEdge (m d : ℕ) := Fin m × Fin d

/-- A fixed-point-free involution on `α`. -/
def Pairing (α : Type*) :=
  { σ : Equiv.Perm α // ∀ x, σ (σ x) = x ∧ σ x ≠ x }

@[ext]
lemma Pairing.ext {α : Type*} {σ τ : Pairing α} (h : ∀ x, σ.1 x = τ.1 x) : σ = τ :=
  Subtype.ext (Equiv.ext h)

instance {α : Type*} [Fintype α] [DecidableEq α] : Fintype (Pairing α) :=
  Subtype.fintype _

instance {α : Type*} [Fintype α] [DecidableEq α] : DecidableEq (Pairing α) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

lemma pairing_symm {α : Type*} (σ : Pairing α) (x : α) : σ.1 (σ.1 x) = x :=
  (σ.2 x).1

lemma pairing_ne {α : Type*} (σ : Pairing α) (x : α) : σ.1 x ≠ x :=
  (σ.2 x).2

lemma pairing_apply_eq_iff {α : Type*} (σ : Pairing α) (x y : α) :
    σ.1 x = y ↔ σ.1 y = x := by
  constructor <;> intro h <;> subst h <;> exact pairing_symm σ _

lemma pairing_apply_inj {α : Type*} (σ : Pairing α) {x y : α} (h : σ.1 x = σ.1 y) : x = y :=
  σ.1.injective h

/-- Map an ordered bijection `Fin E × Bool ≃ α` to its induced pairing swapping `(t, false) ↔ (t, true)`. -/
def equivToPairing {E : ℕ} {α : Type*} (g : Fin E × Bool ≃ α) : Pairing α :=
  let f : α → α := fun x => g ((g.symm x).1, !(g.symm x).2)
  have hf : ∀ x, f (f x) = x := fun x => by
    dsimp only [f]
    rw [Equiv.symm_apply_apply, Bool.not_not]
    exact Equiv.apply_symm_apply g x
  have hne : ∀ x, f x ≠ x := fun x h => by
    dsimp only [f] at h
    have h' := Prod.ext_iff.mp (g.injective (h.trans (Equiv.apply_symm_apply g x).symm))
    cases hb : (g.symm x).2 <;> simp [hb] at h'
  { val := ⟨f, f, hf, hf⟩
    property := fun x => ⟨hf x, hne x⟩ }

lemma equivToPairing_apply {E : ℕ} {α : Type*} (g : Fin E × Bool ≃ α) (t : Fin E) (b : Bool) :
    (equivToPairing g).1 (g (t, b)) = g (t, !b) := by
  change g ((g.symm (g (t, b))).1, !(g.symm (g (t, b))).2) = g (t, !b)
  rw [Equiv.symm_apply_apply]

/-- Remove index `t₀ : Fin (E + 1)` by mapping `Fin E` monotonically onto `Fin (E + 1) \ {t₀}`. -/
def insIdx {E : ℕ} (t₀ : Fin (E + 1)) (k : Fin E) : Fin (E + 1) :=
  if h : k.val < t₀.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

lemma insIdx_ne {E : ℕ} (t₀ : Fin (E + 1)) (k : Fin E) : insIdx t₀ k ≠ t₀ := by
  intro heq
  have hv := congrArg Fin.val heq
  unfold insIdx at hv
  by_cases hk : k.val < t₀.val
  · rw [dif_pos hk] at hv; dsimp only at hv; omega
  · rw [dif_neg hk] at hv; dsimp only at hv; omega

def dropIdx {E : ℕ} (t₀ i : Fin (E + 1)) (h : i ≠ t₀) : Fin E :=
  if hi : i.val < t₀.val then ⟨i.val, by omega⟩
  else ⟨i.val - 1, by have hne : i.val ≠ t₀.val := Fin.val_ne_of_ne h; omega⟩

lemma dropIdx_insIdx {E : ℕ} (t₀ : Fin (E + 1)) (k : Fin E) :
    dropIdx t₀ (insIdx t₀ k) (insIdx_ne t₀ k) = k := by
  apply Fin.ext
  by_cases hk : k.val < t₀.val
  · have h1 : insIdx t₀ k = ⟨k.val, by omega⟩ := dif_pos hk
    simp only [h1, dropIdx, dif_pos hk]
  · have h1 : insIdx t₀ k = ⟨k.val + 1, by omega⟩ := dif_neg hk
    have h2 : ¬ k.val + 1 < t₀.val := by omega
    simp only [h1, dropIdx, dif_neg h2]
    omega

lemma insIdx_dropIdx {E : ℕ} (t₀ i : Fin (E + 1)) (hi : i ≠ t₀) :
    insIdx t₀ (dropIdx t₀ i hi) = i := by
  have hne : i.val ≠ t₀.val := Fin.val_ne_of_ne hi
  apply Fin.ext
  by_cases hi_lt : i.val < t₀.val
  · have h1 : dropIdx t₀ i hi = ⟨i.val, by omega⟩ := dif_pos hi_lt
    simp only [h1, insIdx, dif_pos hi_lt]
  · have h1 : dropIdx t₀ i hi = ⟨i.val - 1, by omega⟩ := dif_neg hi_lt
    have h2 : ¬ i.val - 1 < t₀.val := by omega
    simp only [h1, insIdx, dif_neg h2]
    omega

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card { z : α // z ≠ a } = Fintype.card α - 1 := by
  have e : { z : α // z ≠ a } ≃ ↑(Finset.univ.erase a) :=
    { toFun := fun z => ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩⟩
      invFun := fun z => ⟨z.1, (Finset.mem_erase.mp z.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]

lemma card_fiber_equivToPairing (E : ℕ) :
    ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = 2 * E →
      ∀ σ : Pairing α,
        (Finset.univ.filter fun g : Fin E × Bool ≃ α => equivToPairing g = σ).card =
          2 ^ E * E.factorial := by
  induction E with
  | zero =>
    intro α _ _ hcard σ
    have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp (by omega)
    have hex : ∃ g : Fin 0 × Bool ≃ α, equivToPairing g = σ := by
      refine ⟨Equiv.equivOfIsEmpty (Fin 0 × Bool) α, Pairing.ext fun x => hemp.elim x⟩
    rcases hex with ⟨g0, hg0⟩
    have huniv : (Finset.univ.filter fun g : Fin 0 × Bool ≃ α => equivToPairing g = σ) = {g0} := by
      ext g
      have hsub : g = g0 := by ext ⟨t, _⟩; exact t.elim0
      simp [hsub, hg0]
    rw [huniv, Finset.card_singleton]
    norm_num
  | succ E ih =>
    intro α _ _ hcard σ
    have hpos : 0 < Fintype.card α := by omega
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hpos
    let y : α := σ.1 a₀
    have hy_ne : y ≠ a₀ := pairing_ne σ a₀
    let α' := { z : α // z ≠ a₀ ∧ z ≠ y }
    have hcard' : Fintype.card α' = 2 * E := by
      have h1 : Fintype.card { z : α // z ≠ a₀ } = Fintype.card α - 1 := card_subtype_ne a₀
      have h2 : Fintype.card α' = Fintype.card { z : α // z ≠ a₀ } - 1 := by
        let y' : { z : α // z ≠ a₀ } := ⟨y, hy_ne⟩
        have e : α' ≃ { z : { z : α // z ≠ a₀ } // z ≠ y' } :=
          { toFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
            invFun := fun z => ⟨z.1.1, z.1.2, fun h => z.2 (Subtype.ext h)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, card_subtype_ne y']
      omega
    have hσ_closed : ∀ z : α', σ.1 z.1 ≠ a₀ ∧ σ.1 z.1 ≠ y := by
      intro z
      constructor
      · intro h
        apply z.2.2
        have h1 := congrArg σ.1 h
        rw [pairing_symm σ z.1] at h1
        exact h1
      · intro h
        apply z.2.1
        have h1 := congrArg σ.1 h
        rw [pairing_symm σ z.1] at h1
        simpa [y, pairing_symm σ a₀] using h1
    let σ' : Pairing α' :=
      { val :=
          { toFun := fun z => ⟨σ.1 z.1, hσ_closed z⟩
            invFun := fun z => ⟨σ.1 z.1, hσ_closed z⟩
            left_inv := fun z => Subtype.ext (pairing_symm σ z.1)
            right_inv := fun z => Subtype.ext (pairing_symm σ z.1) }
        property := fun z => ⟨Subtype.ext (pairing_symm σ z.1),
          fun h => pairing_ne σ z.1 (congrArg Subtype.val h)⟩ }
    let Fiber := { g : Fin (E + 1) × Bool ≃ α // equivToPairing g = σ }
    let Slot := Fin (E + 1) × Bool
    let Fiber' := { g' : Fin E × Bool ≃ α' // equivToPairing g' = σ' }
    have hto : ∀ (g : Fin (E + 1) × Bool ≃ α) (hg : equivToPairing g = σ)
        (k : Fin E) (b : Bool),
        g (insIdx (g.symm a₀).1 k, b) ≠ a₀ ∧ g (insIdx (g.symm a₀).1 k, b) ≠ y := by
      intro g hg k b
      set p0 := g.symm a₀
      have hne_t : insIdx p0.1 k ≠ p0.1 := insIdx_ne p0.1 k
      constructor
      · intro h
        have h1 := congrArg g.symm h
        rw [Equiv.symm_apply_apply] at h1
        exact hne_t (congrArg Prod.fst h1)
      · intro h
        have hy_eq : g (p0.1, !p0.2) = y := by
          have := congrArg (fun τ : Pairing α => τ.1 a₀) hg
          dsimp [y]
          rw [← this]
          change g ((g.symm a₀).1, !(g.symm a₀).2) = _
          rfl
        rw [← hy_eq] at h
        exact hne_t (congrArg Prod.fst (g.injective h))
    let fwd : Fiber → Slot × Fiber' := fun ⟨g, hg⟩ =>
      let p0 := g.symm a₀
      have hnz : ∀ z : α', (g.symm z.1).1 ≠ p0.1 := fun z h => by
        have hg_z : g (g.symm z.1) = z.1 := Equiv.apply_symm_apply g z.1
        have hpair : g.symm z.1 = p0 ∨ g.symm z.1 = (p0.1, !p0.2) := by
          cases hb : (g.symm z.1).2 <;> cases hb0 : p0.2 <;>
            simp [Prod.ext_iff, h, hb, hb0]
        rcases hpair with hp | hp
        · rw [hp] at hg_z
          dsimp [p0] at hg_z
          rw [Equiv.apply_symm_apply] at hg_z
          exact z.2.1 hg_z.symm
        · rw [hp] at hg_z
          have hy_eq : g (p0.1, !p0.2) = y := by
            have := congrArg (fun τ : Pairing α => τ.1 a₀) hg
            dsimp [y]; rw [← this]; rfl
          rw [hy_eq] at hg_z
          exact z.2.2 hg_z.symm
      let g' : Fin E × Bool ≃ α' :=
        { toFun := fun ⟨k, b⟩ => ⟨g (insIdx p0.1 k, b), hto g hg k b⟩
          invFun := fun z => (dropIdx p0.1 (g.symm z.1).1 (hnz z), (g.symm z.1).2)
          left_inv := fun ⟨k, b⟩ => by
            dsimp only
            simp_rw [Equiv.symm_apply_apply]
            exact Prod.ext (dropIdx_insIdx p0.1 k) rfl
          right_inv := fun z => by
            ext
            dsimp only
            rw [insIdx_dropIdx p0.1 _ (hnz z), Equiv.apply_symm_apply] }
      have hg' : equivToPairing g' = σ' := by
        ext z
        change (g'.toFun ((g'.symm z).1, !(g'.symm z).2)).1 = σ.1 z.1
        have h1 : (equivToPairing g).1 z.1 = σ.1 z.1 :=
          congrArg (fun τ : Pairing α => τ.1 z.1) hg
        rw [← h1]
        dsimp [g']
        rw [insIdx_dropIdx p0.1 _ (hnz z)]
        rfl
      (p0, ⟨g', hg'⟩)
    let bwd : Slot × Fiber' → Fiber := fun ⟨p0, ⟨g', hg'⟩⟩ =>
      let g : Fin (E + 1) × Bool ≃ α :=
        { toFun := fun ⟨i, b⟩ =>
            if hi : i = p0.1 then (if b = p0.2 then a₀ else y)
            else (g' (dropIdx p0.1 i hi, b)).1
          invFun := fun z =>
            if hz : z = a₀ then p0
            else if hz2 : z = y then (p0.1, !p0.2)
            else let q := g'.symm ⟨z, hz, hz2⟩; (insIdx p0.1 q.1, q.2)
          left_inv := fun ⟨i, b⟩ => by
            dsimp only
            by_cases hi : i = p0.1
            · rw [dif_pos hi]
              by_cases hb : b = p0.2
              · rw [if_pos hb, dif_pos rfl]
                exact Prod.ext hi.symm hb.symm
              · rw [if_neg hb, dif_neg hy_ne, dif_pos rfl]
                refine Prod.ext hi.symm ?_
                cases b <;> cases hp2 : p0.2 <;> simp_all
            · rw [dif_neg hi]
              have hmem := (g' (dropIdx p0.1 i hi, b)).2
              rw [dif_neg hmem.1, dif_neg hmem.2]
              rw [Equiv.symm_apply_apply, insIdx_dropIdx p0.1 i hi]
          right_inv := fun z => by
            dsimp only
            by_cases hz : z = a₀
            · rw [dif_pos hz, dif_pos rfl, if_pos rfl, hz]
            · rw [dif_neg hz]
              by_cases hz2 : z = y
              · rw [dif_pos hz2, dif_pos rfl]
                have hne : (!p0.2) ≠ p0.2 := by cases p0.2 <;> decide
                dsimp only
                rw [if_neg hne, hz2]
              · rw [dif_neg hz2]
                dsimp only
                rw [dif_neg (insIdx_ne p0.1 _), dropIdx_insIdx, Equiv.apply_symm_apply] }
      have hg : equivToPairing g = σ := by
        ext z
        change g ((g.symm z).1, !(g.symm z).2) = σ.1 z
        by_cases hz : z = a₀
        · rw [hz]
          have hs : g.symm a₀ = p0 := dif_pos rfl
          rw [hs]
          have hne : (!p0.2) ≠ p0.2 := by cases p0.2 <;> decide
          change (if hi : p0.1 = p0.1 then (if (!p0.2) = p0.2 then a₀ else y) else _) = σ.1 a₀
          rw [dif_pos rfl, if_neg hne]
        · by_cases hz2 : z = y
          · rw [hz2]
            have hs : g.symm y = (p0.1, !p0.2) := by
              change (if h : y = a₀ then p0 else if h2 : y = y then (p0.1, !p0.2) else _) = _
              rw [dif_neg hy_ne, dif_pos rfl]
            rw [hs]
            dsimp only
            rw [Bool.not_not]
            change (if hi : p0.1 = p0.1 then (if p0.2 = p0.2 then a₀ else y) else _) = σ.1 y
            rw [dif_pos rfl, if_pos rfl]
            exact (pairing_symm σ a₀).symm
          · have hs : g.symm z =
                (insIdx p0.1 (g'.symm ⟨z, hz, hz2⟩).1, (g'.symm ⟨z, hz, hz2⟩).2) := by
              change (if h : z = a₀ then _ else if h2 : z = y then _ else _) = _
              rw [dif_neg hz, dif_neg hz2]
            rw [hs]
            dsimp only
            have hne := insIdx_ne p0.1 (g'.symm ⟨z, hz, hz2⟩).1
            change (if hi : insIdx p0.1 (g'.symm ⟨z, hz, hz2⟩).1 = p0.1 then _
              else (g' (dropIdx p0.1 _ hi, !(g'.symm ⟨z, hz, hz2⟩).2)).1) = σ.1 z
            rw [dif_neg hne, dropIdx_insIdx]
            have h1 := congrArg (fun τ : Pairing α' => τ.1 ⟨z, hz, hz2⟩) hg'
            exact congrArg Subtype.val h1
      ⟨g, hg⟩
    have hbij : Nonempty (Fiber ≃ Slot × Fiber') := by
      refine ⟨
        { toFun := fwd
          invFun := bwd
          left_inv := fun ⟨g, hg⟩ => by
            ext ⟨i, b⟩
            change (if hi : i = (g.symm a₀).1 then (if b = (g.symm a₀).2 then a₀ else y)
              else g (insIdx (g.symm a₀).1 (dropIdx (g.symm a₀).1 i hi), b)) = g (i, b)
            by_cases hi : i = (g.symm a₀).1
            · rw [dif_pos hi]
              by_cases hb : b = (g.symm a₀).2
              · rw [if_pos hb]
                have hsymm : g.symm a₀ = (i, b) := Prod.ext hi.symm hb.symm
                rw [← hsymm, Equiv.apply_symm_apply]
              · rw [if_neg hb]
                have hne : b = !(g.symm a₀).2 := by
                  cases b <;> cases h : (g.symm a₀).2 <;> simp_all
                have hy_eq : g ((g.symm a₀).1, !(g.symm a₀).2) = y := by
                  have := congrArg (fun τ : Pairing α => τ.1 a₀) hg
                  dsimp [y]; rw [← this]; rfl
                rw [hi, hne, hy_eq]
            · rw [dif_neg hi, insIdx_dropIdx _ i hi]
          right_inv := fun ⟨p0, ⟨g', hg'⟩⟩ => by
            let g : Fin (E + 1) × Bool ≃ α :=
              (bwd (p0, ⟨g', hg'⟩)).1
            have hp0_eq : g.symm a₀ = p0 := by
              change (if hz : a₀ = a₀ then p0 else _) = p0
              exact dif_pos rfl
            apply Prod.ext
            · exact hp0_eq
            · apply Subtype.ext
              apply Equiv.ext
              intro ⟨k, b⟩
              apply Subtype.ext
              change g (insIdx (g.symm a₀).1 k, b) = (g' (k, b)).1
              rw [hp0_eq]
              have hne := insIdx_ne p0.1 k
              change (if hi : insIdx p0.1 k = p0.1 then _ else
                (g' (dropIdx p0.1 (insIdx p0.1 k) hi, b)).1) = (g' (k, b)).1
              rw [dif_neg hne, dropIdx_insIdx] }⟩
    obtain ⟨e⟩ := hbij
    have hcard_eq : Fintype.card Fiber = Fintype.card (Slot × Fiber') := Fintype.card_congr e
    have hfib : Fintype.card Fiber =
        (Finset.univ.filter fun g : Fin (E + 1) × Bool ≃ α => equivToPairing g = σ).card := by
      rw [Fintype.card_subtype]
    have hfib' : Fintype.card Fiber' =
        (Finset.univ.filter fun g' : Fin E × Bool ≃ α' => equivToPairing g' = σ').card := by
      rw [Fintype.card_subtype]
    have hslot : Fintype.card Slot = 2 * (E + 1) := by
      simp [Slot, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    rw [← hfib, hcard_eq, Fintype.card_prod, hslot, hfib', ih α' hcard' σ']
    rw [pow_succ', Nat.factorial_succ]
    ring

lemma card_pairing_mul (E : ℕ) {α : Type} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 2 * E) :
    Fintype.card (Pairing α) * (2 ^ E * E.factorial) = (2 * E).factorial := by
  have h1 : (Finset.univ : Finset (Fin E × Bool ≃ α)).card =
      ∑ σ : Pairing α, (Finset.univ.filter fun g : Fin E × Bool ≃ α => equivToPairing g = σ).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := equivToPairing) (s := Finset.univ) (t := Finset.univ)
      (fun g _ => Finset.mem_univ _)]
  have h2 : ∑ σ : Pairing α, (Finset.univ.filter fun g : Fin E × Bool ≃ α => equivToPairing g = σ).card =
      Fintype.card (Pairing α) * (2 ^ E * E.factorial) := by
    rw [Finset.sum_congr rfl fun σ _ => card_fiber_equivToPairing E α hcard σ]
    simp [Finset.sum_const, smul_eq_mul]
  have hcard_dom : Fintype.card (Fin E × Bool) = 2 * E := by
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  obtain ⟨e⟩ := Fintype.card_eq.mp (hcard_dom.trans hcard.symm)
  have h3 : (Finset.univ : Finset (Fin E × Bool ≃ α)).card = (2 * E).factorial := by
    rw [Finset.card_univ, Fintype.card_equiv e, hcard_dom]
  linarith

lemma card_filter_pairing_mul (E : ℕ) {α : Type} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2 * E) (P : Pairing α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card * (2 ^ E * E.factorial) =
      (Finset.univ.filter fun g : Fin E × Bool ≃ α => P (equivToPairing g)).card := by
  have hfib :
      (Finset.univ.filter fun g : Fin E × Bool ≃ α => P (equivToPairing g)).card =
      ∑ σ ∈ Finset.univ.filter P,
        ((Finset.univ.filter fun g : Fin E × Bool ≃ α => P (equivToPairing g)).filter
          fun g => equivToPairing g = σ).card :=
    Finset.card_eq_sum_card_fiberwise (f := equivToPairing)
      (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
  rw [hfib]
  have hsum :
      ∑ σ ∈ Finset.univ.filter P,
        ((Finset.univ.filter fun g : Fin E × Bool ≃ α => P (equivToPairing g)).filter
          fun g => equivToPairing g = σ).card =
      ∑ σ ∈ Finset.univ.filter P, 2 ^ E * E.factorial := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hP : P σ := (Finset.mem_filter.mp hσ).2
    have hfilt :
        ((Finset.univ.filter fun g : Fin E × Bool ≃ α => P (equivToPairing g)).filter
          fun g => equivToPairing g = σ) =
        Finset.univ.filter fun g : Fin E × Bool ≃ α => equivToPairing g = σ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hP, h⟩⟩
    rw [hfilt, card_fiber_equivToPairing E α hcard σ]
  rw [hsum, Finset.sum_const, smul_eq_mul]

private lemma card_subtype_ne_two {α : Type} [Fintype α] [DecidableEq α]
    {u v : α} (huv : u ≠ v) :
    Fintype.card { z : α // z ≠ u ∧ z ≠ v } = Fintype.card α - 2 := by
  have h1 : Fintype.card { z : α // z ≠ u } = Fintype.card α - 1 := card_subtype_ne u
  have e : { z : α // z ≠ u ∧ z ≠ v } ≃ { z : { z : α // z ≠ u } // z.1 ≠ v } :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : Fintype.card { z : { z : α // z ≠ u } // z.1 ≠ v } =
      Fintype.card { z : α // z ≠ u } - 1 := by
    let v' : { z : α // z ≠ u } := ⟨v, huv.symm⟩
    have e' : { z : { z : α // z ≠ u } // z.1 ≠ v } ≃ { z : { z : α // z ≠ u } // z ≠ v' } :=
      { toFun := fun z => ⟨z.1, fun h => z.2 (congrArg Subtype.val h)⟩
        invFun := fun z => ⟨z.1, fun h => z.2 (Subtype.ext h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e', card_subtype_ne v']
  rw [Fintype.card_congr e, h2, h1]
  omega

private def fixPairEquiv {α : Type} [DecidableEq α] {u v : α} (huv : u ≠ v) :
    { σ : Pairing α // σ.1 u = v } ≃ Pairing { z : α // z ≠ u ∧ z ≠ v } where
  toFun s :=
    let σ := s.1
    have hvu : σ.1 v = u := (pairing_apply_eq_iff σ u v).mp s.2
    have hcl : ∀ z : { z : α // z ≠ u ∧ z ≠ v }, σ.1 z.1 ≠ u ∧ σ.1 z.1 ≠ v := by
      intro z
      refine ⟨fun h => z.2.2 ?_, fun h => z.2.1 ?_⟩
      · exact ((pairing_apply_eq_iff σ z.1 u).mp h).symm.trans s.2
      · exact ((pairing_apply_eq_iff σ z.1 v).mp h).symm.trans hvu
    { val :=
        { toFun := fun z => ⟨σ.1 z.1, hcl z⟩
          invFun := fun z => ⟨σ.1 z.1, hcl z⟩
          left_inv := fun z => Subtype.ext (pairing_symm σ z.1)
          right_inv := fun z => Subtype.ext (pairing_symm σ z.1) }
      property := fun z => ⟨Subtype.ext (pairing_symm σ z.1),
        fun h => pairing_ne σ z.1 (congrArg Subtype.val h)⟩ }
  invFun τ :=
    let σf : α → α := fun x =>
      if hx : x = u then v
      else if hy : x = v then u
      else (τ.1 ⟨x, hx, hy⟩).1
    have hinv : ∀ x, σf (σf x) = x := by
      intro x
      by_cases hx : x = u
      · rw [hx]; dsimp only [σf]; rw [dif_pos rfl, dif_neg huv.symm, dif_pos rfl]
      · by_cases hy : x = v
        · rw [hy]; dsimp only [σf]; rw [dif_neg huv.symm, dif_pos rfl, dif_pos rfl]
        · dsimp only [σf]
          rw [dif_neg hx, dif_neg hy]
          have hm := (τ.1 ⟨x, hx, hy⟩).2
          rw [dif_neg hm.1, dif_neg hm.2]
          exact congrArg Subtype.val (pairing_symm τ ⟨x, hx, hy⟩)
    have hne : ∀ x, σf x ≠ x := by
      intro x
      dsimp only [σf]
      split_ifs with hx hy
      · exact fun h => huv (hx ▸ h.symm)
      · exact fun h => huv (h ▸ hy)
      · exact fun h => pairing_ne τ ⟨x, hx, hy⟩ (Subtype.ext h)
    ⟨{ val := ⟨σf, σf, hinv, hinv⟩, property := fun x => ⟨hinv x, hne x⟩ }, by
      change σf u = v
      simp [σf]⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    change (if hx : x = u then v else if hy : x = v then u else s.1.1 x) = s.1.1 x
    split_ifs with hx hy
    · rw [hx, s.2]
    · rw [hy, (pairing_apply_eq_iff s.1 u v).mp s.2]
    · rfl
  right_inv τ := by
    apply Subtype.ext
    ext ⟨x, hx, hy⟩
    change (if hx' : x = u then v else if hy' : x = v then u else (τ.1 ⟨x, hx', hy'⟩).1) =
      (τ.1 ⟨x, hx, hy⟩).1
    rw [dif_neg hx, dif_neg hy]

lemma card_pairing_fix_pair (E : ℕ) {α : Type} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2 * (E + 1)) {u v : α} (huv : u ≠ v) :
    (Finset.univ.filter fun σ : Pairing α => σ.1 u = v).card * (2 * E + 1) =
      Fintype.card (Pairing α) := by
  let α' := { z : α // z ≠ u ∧ z ≠ v }
  have hcard' : Fintype.card α' = 2 * E := by
    rw [card_subtype_ne_two huv, hcard]; omega
  have hsub : (Finset.univ.filter fun σ : Pairing α => σ.1 u = v).card =
      Fintype.card (Pairing α') := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (fixPairEquiv huv)
  have hm1 := card_pairing_mul (E + 1) hcard
  have hm2 := card_pairing_mul E hcard'
  have hpos : 0 < 2 ^ (E + 1) * (E + 1).factorial := by positivity
  rw [hsub]
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc Fintype.card (Pairing α') * (2 * E + 1) * (2 ^ (E + 1) * (E + 1).factorial)
      = (Fintype.card (Pairing α') * (2 ^ E * E.factorial)) * (2 * E + 1) * (2 * (E + 1)) := by
          rw [pow_succ', Nat.factorial_succ]; ring
    _ = (2 * E).factorial * (2 * E + 1) * (2 * E + 2) := by rw [hm2]; ring
    _ = (2 * E + 2).factorial := by
          rw [show 2 * E + 2 = (2 * E + 1) + 1 by omega, Nat.factorial_succ,
            show 2 * E + 1 = (2 * E) + 1 by omega, Nat.factorial_succ]
          ring
    _ = (2 * (E + 1)).factorial := by ring_nf
    _ = Fintype.card (Pairing α) * (2 ^ (E + 1) * (E + 1).factorial) := hm1.symm

lemma card_pairing_fix_two_pairs (E : ℕ) {α : Type} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 2 * (E + 2)) {u₁ v₁ u₂ v₂ : α}
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (hu : u₂ ≠ u₁) (huv1 : u₂ ≠ v₁) (hv : v₂ ≠ u₁) (hvv1 : v₂ ≠ v₁) :
    (Finset.univ.filter fun σ : Pairing α => σ.1 u₁ = v₁ ∧ σ.1 u₂ = v₂).card *
        ((2 * E + 1) * (2 * E + 3)) =
      Fintype.card (Pairing α) := by
  let α₁ := { z : α // z ≠ u₁ ∧ z ≠ v₁ }
  have hcard1 : Fintype.card α₁ = 2 * (E + 1) := by
    rw [card_subtype_ne_two h1, hcard]; omega
  let u₂' : α₁ := ⟨u₂, hu, huv1⟩
  let v₂' : α₁ := ⟨v₂, hv, hvv1⟩
  have hne' : u₂' ≠ v₂' := fun h => h2 (congrArg Subtype.val h)
  have e : { σ : Pairing α // σ.1 u₁ = v₁ ∧ σ.1 u₂ = v₂ } ≃
      { τ : Pairing α₁ // τ.1 u₂' = v₂' } :=
    { toFun := fun s =>
        ⟨fixPairEquiv h1 ⟨s.1, s.2.1⟩, Subtype.ext <| by
          change s.1.1 u₂ = v₂
          exact s.2.2⟩
      invFun := fun t =>
        let s := (fixPairEquiv h1).symm t.1
        ⟨s.1, s.2, by
          have ht : (t.1.1 u₂').1 = v₂ := congrArg Subtype.val t.2
          have hs : s.1.1 u₂ = (t.1.1 u₂').1 := by
            change (if hx : u₂ = u₁ then v₁ else if hy : u₂ = v₁ then u₁ else (t.1.1 ⟨u₂, hx, hy⟩).1) = _
            rw [dif_neg hu, dif_neg huv1]
          exact hs.trans ht⟩
      left_inv := fun s => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val ((fixPairEquiv h1).symm_apply_apply ⟨s.1, s.2.1⟩)
      right_inv := fun t => by
        apply Subtype.ext
        exact (fixPairEquiv h1).apply_symm_apply t.1 }
  have hstep2 := card_pairing_fix_pair E hcard1 hne'
  have hstep1 := card_pairing_fix_pair (E + 1) hcard h1
  have hsub2 : (Finset.univ.filter fun τ : Pairing α₁ => τ.1 u₂' = v₂').card =
      (Finset.univ.filter fun σ : Pairing α => σ.1 u₁ = v₁ ∧ σ.1 u₂ = v₂).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr e.symm
  have hsub1 : (Finset.univ.filter fun σ : Pairing α => σ.1 u₁ = v₁).card = Fintype.card (Pairing α₁) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (fixPairEquiv h1)
  rw [← hsub2]
  calc (Finset.univ.filter fun τ : Pairing α₁ => τ.1 u₂' = v₂').card * ((2 * E + 1) * (2 * E + 3))
      = ((Finset.univ.filter fun τ : Pairing α₁ => τ.1 u₂' = v₂').card * (2 * E + 1)) * (2 * (E + 1) + 1) := by ring
    _ = Fintype.card (Pairing α₁) * (2 * (E + 1) + 1) := by rw [hstep2]
    _ = (Finset.univ.filter fun σ : Pairing α => σ.1 u₁ = v₁).card * (2 * (E + 1) + 1) := by rw [hsub1]
    _ = Fintype.card (Pairing α) := hstep1

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h 6
      _ = Real.exp ((6 : ℕ) * (-1 / 6)) := (Real.exp_nat_mul (-1 / 6) 6).symm
      _ = Real.exp (-1) := by norm_num
  rw [Real.exp_neg] at h6
  have h13 : (3 : ℝ)⁻¹ < (Real.exp 1)⁻¹ := lt_of_lt_of_le (by norm_num) h6
  exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).mp h13

/-! ### Section 2: Induced Simple Graph, Loop-Freeness, and Simplicity -/

def toGraph {m d : ℕ} (σ : Pairing (HalfEdge m d)) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ a b : Fin d, σ.1 (u, a) = (v, b)
  symm := ⟨fun _ _ ⟨hne, a, b, h⟩ => ⟨hne.symm, b, a, (pairing_apply_eq_iff σ _ _).mp h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance {m d : ℕ} (σ : Pairing (HalfEdge m d)) : DecidableRel (toGraph σ).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ ∃ _ _ : Fin d, _))

def IsLoopFree {m d : ℕ} (σ : Pairing (HalfEdge m d)) : Prop :=
  ∀ h : HalfEdge m d, (σ.1 h).1 ≠ h.1

instance {m d : ℕ} (σ : Pairing (HalfEdge m d)) : Decidable (IsLoopFree σ) :=
  inferInstanceAs (Decidable (∀ h : HalfEdge m d, (σ.1 h).1 ≠ h.1))

def IsSimple {m d : ℕ} (σ : Pairing (HalfEdge m d)) : Prop :=
  IsLoopFree σ ∧
    ∀ h₁ h₂ : HalfEdge m d, h₁.1 = h₂.1 → (σ.1 h₁).1 = (σ.1 h₂).1 → h₁ = h₂

instance {m d : ℕ} (σ : Pairing (HalfEdge m d)) : Decidable (IsSimple σ) :=
  inferInstanceAs (Decidable (IsLoopFree σ ∧ _))

lemma adj_toGraph_iff {m d : ℕ} (σ : Pairing (HalfEdge m d)) (u v : Fin m) :
    (toGraph σ).Adj u v ↔ u ≠ v ∧ ∃ a : Fin d, (σ.1 (u, a)).1 = v := by
  constructor
  · rintro ⟨hne, a, b, h⟩
    exact ⟨hne, a, congrArg Prod.fst h⟩
  · rintro ⟨hne, a, h⟩
    exact ⟨hne, a, (σ.1 (u, a)).2, h ▸ Prod.mk.eta.symm⟩

lemma degree_toGraph_le {m d : ℕ} (σ : Pairing (HalfEdge m d)) (u : Fin m) :
    (toGraph σ).degree u ≤ d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (toGraph σ).neighborFinset u ⊆ Finset.image (fun a : Fin d => (σ.1 (u, a)).1) Finset.univ := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset, adj_toGraph_iff] at hv
    rcases hv with ⟨_, a, ha⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
  calc ((toGraph σ).neighborFinset u).card
      ≤ (Finset.image (fun a : Fin d => (σ.1 (u, a)).1) Finset.univ).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = d := Fintype.card_fin d

lemma isSimple_degree {m d : ℕ} (σ : Pairing (HalfEdge m d)) (hs : IsSimple σ) (u : Fin m) :
    (toGraph σ).degree u = d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (toGraph σ).neighborFinset u = Finset.image (fun a : Fin d => (σ.1 (u, a)).1) Finset.univ := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, adj_toGraph_iff, Finset.mem_image]
    constructor
    · rintro ⟨_, a, ha⟩
      exact ⟨a, Finset.mem_univ a, ha⟩
    · rintro ⟨a, _, rfl⟩
      exact ⟨(hs.1 (u, a)).symm, a, rfl⟩
  rw [heq, Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro a b hab
  have := hs.2 (u, a) (u, b) rfl hab
  exact congrArg Prod.snd this

lemma isSimple_edgeFinset_card {m d : ℕ} (σ : Pairing (HalfEdge m d)) (hs : IsSimple σ) :
    2 * (toGraph σ).edgeFinset.card = m * d := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (toGraph σ)
  have hdeg : ∑ u : Fin m, (toGraph σ).degree u = m * d := by
    rw [Finset.sum_congr rfl fun u _ => isSimple_degree σ hs u]
    simp [Finset.sum_const, smul_eq_mul]
  omega

lemma isSimple_edgeSet_ncard {m d : ℕ} (σ : Pairing (HalfEdge m d)) (hs : IsSimple σ) :
    2 * (toGraph σ).edgeSet.ncard = m * d := by
  have h := isSimple_edgeFinset_card σ hs
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  exact h

lemma loopFree_edgeFinset_card_le {m d : ℕ} (σ : Pairing (HalfEdge m d)) :
    2 * (toGraph σ).edgeFinset.card ≤ m * d := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (toGraph σ)
  have hle : ∑ u : Fin m, (toGraph σ).degree u ≤ ∑ _u : Fin m, d :=
    Finset.sum_le_sum fun u _ => degree_toGraph_le σ u
  simp [Finset.sum_const, smul_eq_mul] at hle
  omega

lemma isSimple_iff_edgeFinset_card {m d : ℕ} (σ : Pairing (HalfEdge m d)) (hlf : IsLoopFree σ) :
    IsSimple σ ↔ 2 * (toGraph σ).edgeFinset.card = m * d := by
  refine ⟨isSimple_edgeFinset_card σ, fun hcard => ⟨hlf, ?_⟩⟩
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (toGraph σ)
  have hdeg_eq : ∀ u : Fin m, (toGraph σ).degree u = d := by
    by_contra h
    push Not at h
    rcases h with ⟨u0, hu0⟩
    have hlt : (toGraph σ).degree u0 < d := lt_of_le_of_ne (degree_toGraph_le σ u0) hu0
    have hlt_sum : ∑ u : Fin m, (toGraph σ).degree u < ∑ _u : Fin m, d :=
      Finset.sum_lt_sum (fun u _ => degree_toGraph_le σ u) ⟨u0, Finset.mem_univ u0, hlt⟩
    simp [Finset.sum_const, smul_eq_mul] at hlt_sum
    omega
  intro h₁ h₂ hfst hpfst
  have hfst' : h₂.1 = h₁.1 := hfst.symm
  let u := h₁.1
  have hinj : Function.Injective (fun a : Fin d => (σ.1 (u, a)).1) := by
    have himg : (Finset.image (fun a : Fin d => (σ.1 (u, a)).1) Finset.univ).card = d := by
      have hsub : (toGraph σ).neighborFinset u ⊆ Finset.image (fun a : Fin d => (σ.1 (u, a)).1) Finset.univ := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset, adj_toGraph_iff] at hv
        rcases hv with ⟨_, a, ha⟩
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
      have hc := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_eq u] at hc
      exact le_antisymm (Finset.card_image_le.trans (by simp)) hc
    have hc2 : (Finset.image (fun a : Fin d => (σ.1 (u, a)).1) Finset.univ).card =
        (Finset.univ : Finset (Fin d)).card := by
      rw [himg, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    exact Finset.card_image_iff.mp hc2 (Finset.mem_univ a) (Finset.mem_univ b) hab
  have ha : h₁.2 = h₂.2 := hinj (by
    change (σ.1 (h₁.1, h₁.2)).1 = (σ.1 (h₁.1, h₂.2)).1
    have hp1 : (h₁.1, h₁.2) = h₁ := Prod.mk.eta
    have hp2 : (h₁.1, h₂.2) = h₂ := Prod.ext hfst rfl
    rw [hp1, hp2, hpfst])
  exact Prod.ext hfst ha

/-! ### Section 3: Switching Bounds for Loop-Freeness and Simplicity -/

def conjPairing {α : Type*} (π : Equiv.Perm α) (σ : Pairing α) : Pairing α :=
  let f : α → α := fun x => π (σ.1 (π.symm x))
  have hf : ∀ x, f (f x) = x := fun x => by
    dsimp only [f]
    rw [Equiv.symm_apply_apply, pairing_symm, Equiv.apply_symm_apply]
  have hne : ∀ x, f x ≠ x := fun x h => by
    dsimp only [f] at h
    have h1 : σ.1 (π.symm x) = π.symm x := by
      have := congrArg π.symm h
      rwa [Equiv.symm_apply_apply] at this
    exact pairing_ne σ (π.symm x) h1
  { val := ⟨f, f, hf, hf⟩
    property := fun x => ⟨hf x, hne x⟩ }

lemma conjPairing_swap_self {α : Type*} [DecidableEq α] (a b : α) (σ : Pairing α) :
    conjPairing (Equiv.swap a b) (conjPairing (Equiv.swap a b) σ) = σ := by
  apply Subtype.ext
  ext x
  change Equiv.swap a b (Equiv.swap a b (σ.1 (Equiv.swap a b (Equiv.swap a b x)))) = σ.1 x
  simp [Equiv.swap_apply_self]

def switchPairing {α : Type*} [DecidableEq α] (σ : Pairing α) (h₁ x : α) : Pairing α :=
  conjPairing (Equiv.swap (σ.1 h₁) x) σ

section SwitchEval

lemma switchPairing_h1 {α : Type*} [DecidableEq α] (σ : Pairing α) {h₁ x : α}
    (hx1 : x ≠ h₁) (_hx2 : x ≠ σ.1 h₁) : (switchPairing σ h₁ x).1 h₁ = x := by
  change Equiv.swap (σ.1 h₁) x (σ.1 ((Equiv.swap (σ.1 h₁) x).symm h₁)) = x
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (pairing_ne σ h₁).symm hx1.symm,
    Equiv.swap_apply_left]

lemma switchPairing_x {α : Type*} [DecidableEq α] (σ : Pairing α) {h₁ x : α}
    (hx1 : x ≠ h₁) (hx2 : x ≠ σ.1 h₁) : (switchPairing σ h₁ x).1 x = h₁ :=
  (pairing_apply_eq_iff _ _ _).mp (switchPairing_h1 σ hx1 hx2)

lemma switchPairing_h2 {α : Type*} [DecidableEq α] (σ : Pairing α) {h₁ x : α}
    (hx1 : x ≠ h₁) (_hx2 : x ≠ σ.1 h₁) : (switchPairing σ h₁ x).1 (σ.1 h₁) = σ.1 x := by
  change Equiv.swap (σ.1 h₁) x (σ.1 ((Equiv.swap (σ.1 h₁) x).symm (σ.1 h₁))) = σ.1 x
  rw [Equiv.symm_swap, Equiv.swap_apply_left]
  have hne1 : σ.1 x ≠ σ.1 h₁ := fun h => hx1 (pairing_apply_inj σ h)
  have hne2 : σ.1 x ≠ x := pairing_ne σ x
  exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

lemma switchPairing_y {α : Type*} [DecidableEq α] (σ : Pairing α) {h₁ x : α}
    (hx1 : x ≠ h₁) (hx2 : x ≠ σ.1 h₁) : (switchPairing σ h₁ x).1 (σ.1 x) = σ.1 h₁ :=
  (pairing_apply_eq_iff _ _ _).mp (switchPairing_h2 σ hx1 hx2)

lemma switchPairing_other {α : Type*} [DecidableEq α] (σ : Pairing α) {h₁ x : α}
    (_hx1 : x ≠ h₁) (_hx2 : x ≠ σ.1 h₁) {z : α} (hz1 : z ≠ h₁) (hz2 : z ≠ σ.1 h₁)
    (hzx : z ≠ x) (hzy : z ≠ σ.1 x) : (switchPairing σ h₁ x).1 z = σ.1 z := by
  change Equiv.swap (σ.1 h₁) x (σ.1 ((Equiv.swap (σ.1 h₁) x).symm z)) = σ.1 z
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hz2 hzx]
  have hsz1 : σ.1 z ≠ σ.1 h₁ := fun h => hz1 (pairing_apply_inj σ h)
  have hszx : σ.1 z ≠ x := fun h => hzy (by rw [← h, pairing_symm])
  exact Equiv.swap_apply_of_ne_of_ne hsz1 hszx

end SwitchEval

def loopHE {m d : ℕ} (σ : Pairing (HalfEdge m d)) : Finset (HalfEdge m d) :=
  Finset.univ.filter fun h => (σ.1 h).1 = h.1

lemma isLoopFree_iff_loopHE_empty {m d : ℕ} (σ : Pairing (HalfEdge m d)) :
    IsLoopFree σ ↔ loopHE σ = ∅ := by
  simp only [IsLoopFree, loopHE, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter,
    Finset.mem_univ, true_and]

lemma loopHE_closed {m d : ℕ} (σ : Pairing (HalfEdge m d)) {h : HalfEdge m d}
    (hh : h ∈ loopHE σ) : σ.1 h ∈ loopHE σ := by
  simp only [loopHE, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  rw [pairing_symm, hh]

private lemma card_even_of_closed {α : Type*} [DecidableEq α] (σ : Pairing α) :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n → (∀ x ∈ s, σ.1 x ∈ s) → ∃ k, s.card = 2 * k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs hcl
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · exact ⟨0, rfl⟩
    · let y := σ.1 x
      have hy : y ∈ s := hcl x hx
      have hxy : y ≠ x := pairing_ne σ x
      let s' := (s.erase x).erase y
      have hcard' : s.card = s'.card + 2 := by
        have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
        have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hy'
        omega
      have hcl' : ∀ z ∈ s', σ.1 z ∈ s' := by
        intro z hz
        simp only [s', Finset.mem_erase] at hz ⊢
        refine ⟨fun h => hz.2.1 ?_, fun h => hz.1 ?_, hcl z hz.2.2⟩
        · dsimp only [y] at h
          exact ((pairing_apply_eq_iff σ z (σ.1 x)).mp h).symm.trans (pairing_symm σ x)
        · exact ((pairing_apply_eq_iff σ z x).mp h).symm
      obtain ⟨k, hk⟩ := ih s'.card (by omega) s' rfl hcl'
      exact ⟨k + 1, by omega⟩

lemma loopHE_card_even {m d : ℕ} (σ : Pairing (HalfEdge m d)) :
    ∃ k : ℕ, (loopHE σ).card = 2 * k :=
  card_even_of_closed σ (loopHE σ).card (loopHE σ) rfl (fun _ h => loopHE_closed σ h)

lemma sum_loopHE_card (r : ℕ) (hr : 1 ≤ r) :
    (22 * r - 1) * (∑ σ : Pairing (HalfEdge (2 * r) 11), (loopHE σ).card) =
      220 * r * Fintype.card (Pairing (HalfEdge (2 * r) 11)) := by
  have hswap :
      ∑ σ : Pairing (HalfEdge (2 * r) 11), (loopHE σ).card =
      ∑ h : HalfEdge (2 * r) 11,
        (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (σ.1 h).1 = h.1).card := by
    simp only [loopHE, Finset.card_filter]
    exact Finset.sum_comm
  have hfix : ∀ h : HalfEdge (2 * r) 11,
      (22 * r - 1) *
        (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (σ.1 h).1 = h.1).card =
      10 * Fintype.card (Pairing (HalfEdge (2 * r) 11)) := by
    intro h
    let partners := Finset.univ.filter fun h' : HalfEdge (2 * r) 11 => h'.1 = h.1 ∧ h' ≠ h
    have hsplit :
        (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (σ.1 h).1 = h.1).card =
        ∑ h' ∈ partners,
          (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => σ.1 h = h').card := by
      have hfw := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (σ.1 h).1 = h.1)
        (t := partners) (f := fun σ : Pairing (HalfEdge (2 * r) 11) => σ.1 h)
        (fun σ hσ => by
          have hσ' : (σ.1 h).1 = h.1 := (Finset.mem_filter.mp hσ).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ', pairing_ne σ h⟩)
      rw [hfw]
      refine Finset.sum_congr rfl fun h' hh' => ?_
      have hh'' := (Finset.mem_filter.mp hh').2
      rw [Finset.filter_filter]
      refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
      exact ⟨fun h1 => h1.2, fun h1 => ⟨h1 ▸ hh''.1, h1⟩⟩
    have hpart_card : partners.card = 10 := by
      have e : { b : Fin 11 // b ≠ h.2 } ≃ partners :=
        { toFun := fun b => ⟨(h.1, b.1), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, rfl, fun heq => b.2 (congrArg Prod.snd heq)⟩⟩
          invFun := fun p => ⟨p.1.2, fun heq => (Finset.mem_filter.mp p.2).2.2
            (Prod.ext (Finset.mem_filter.mp p.2).2.1 heq)⟩
          left_inv := fun b => Subtype.ext rfl
          right_inv := fun p => Subtype.ext (Prod.ext (Finset.mem_filter.mp p.2).2.1.symm rfl) }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, card_subtype_ne, Fintype.card_fin]
    have hcardHE : Fintype.card (HalfEdge (2 * r) 11) = 2 * ((11 * r - 1) + 1) := by
      simp [HalfEdge, Fintype.card_prod, Fintype.card_fin]; omega
    rw [hsplit, Finset.mul_sum]
    have hterm : ∀ h' ∈ partners,
        (22 * r - 1) * (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => σ.1 h = h').card =
        Fintype.card (Pairing (HalfEdge (2 * r) 11)) := by
      intro h' hh'
      have hne : h ≠ h' := (Finset.mem_filter.mp hh').2.2.symm
      have hfixp := card_pairing_fix_pair (11 * r - 1) hcardHE hne
      have heq2 : 2 * (11 * r - 1) + 1 = 22 * r - 1 := by omega
      rw [mul_comm, ← heq2]
      exact hfixp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hpart_card, smul_eq_mul]
  rw [hswap, Finset.mul_sum, Finset.sum_congr rfl fun h _ => hfix h, Finset.sum_const]
  have hhe : (Finset.univ : Finset (HalfEdge (2 * r) 11)).card = 22 * r := by
    simp [HalfEdge, Fintype.card_prod, Fintype.card_fin]; omega
  rw [hhe, smul_eq_mul]
  ring

lemma card_loopHE_le20_ge (r : ℕ) (hr : 1 ≤ r) :
    Fintype.card (Pairing (HalfEdge (2 * r) 11)) ≤
      2 * (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card ≤ 20).card := by
  let Ω := (Finset.univ : Finset (Pairing (HalfEdge (2 * r) 11)))
  let A := Ω.filter fun σ => (loopHE σ).card ≤ 20
  by_contra hlt
  push Not at hlt
  have hΩ : Ω.card = Fintype.card (Pairing (HalfEdge (2 * r) 11)) := Finset.card_univ
  have hA : A = Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card ≤ 20 := rfl
  have hcomp : Ω.card + 1 ≤ 2 * (Ω \ A).card := by
    have hpart : (Ω \ A).card + A.card = Ω.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hlt' : 2 * A.card < Ω.card := by simpa [Ω, A] using hlt
    omega
  have hsum_ge : 21 * (Ω \ A).card ≤ ∑ σ ∈ Ω, (loopHE σ).card := by
    have h1 : 21 * (Ω \ A).card = ∑ _σ ∈ Ω \ A, 21 := by simp [smul_eq_mul, mul_comm]
    have h2 : ∑ _σ ∈ Ω \ A, 21 ≤ ∑ σ ∈ Ω \ A, (loopHE σ).card := by
      refine Finset.sum_le_sum fun σ hσ => ?_
      simp only [Finset.mem_sdiff, A, Finset.mem_filter, not_and] at hσ
      have hgt := hσ.2 hσ.1
      omega
    have h3 : ∑ σ ∈ Ω \ A, (loopHE σ).card ≤ ∑ σ ∈ Ω, (loopHE σ).card :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    omega
  have hsum_le := sum_loopHE_card r hr
  have h22 : 220 * r ≤ 11 * (22 * r - 1) := by omega
  have hmul : 2 * (∑ σ ∈ Ω, (loopHE σ).card) ≤ 21 * Ω.card := by
    have h20 : 2 * (220 * r) ≤ 21 * (22 * r - 1) := by omega
    have hpos : 0 < 22 * r - 1 := by omega
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (22 * r - 1) * (2 * ∑ σ ∈ Ω, (loopHE σ).card)
        = 2 * ((22 * r - 1) * ∑ σ ∈ Ω, (loopHE σ).card) := by ring
      _ = 2 * (220 * r * Ω.card) := by rw [hsum_le, hΩ]
      _ = (2 * (220 * r)) * Ω.card := by ring
      _ ≤ (21 * (22 * r - 1)) * Ω.card := Nat.mul_le_mul_right _ h20
      _ = (22 * r - 1) * (21 * Ω.card) := by ring
  omega

lemma card_loopHE_step (r : ℕ) (hr : 100 ≤ r) (L : ℕ) (hL1 : 1 ≤ L) (hL20 : L ≤ 20) :
    L * (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card = L).card ≤
      11 * (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card = L - 2).card := by
  let SL := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card = L
  let SL2 := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card = L - 2
  let ValidX (σ : Pairing (HalfEdge (2 * r) 11)) (h₁ : HalfEdge (2 * r) 11) :
      Finset (HalfEdge (2 * r) 11) :=
    Finset.univ.filter fun x => x ∉ loopHE σ ∧ x.1 ≠ h₁.1 ∧ (σ.1 x).1 ≠ h₁.1
  have hValid_card : ∀ σ ∈ SL, ∀ h₁ : HalfEdge (2 * r) 11, 20 * r ≤ (ValidX σ h₁).card := by
    intro σ hσ h₁
    have hLσ : (loopHE σ).card = L := (Finset.mem_filter.mp hσ).2
    let B1 := Finset.univ.filter fun x : HalfEdge (2 * r) 11 => x.1 = h₁.1
    let B2 := Finset.univ.filter fun x : HalfEdge (2 * r) 11 => (σ.1 x).1 = h₁.1
    have hB1 : B1.card = 11 := by
      have e : Fin 11 ≃ B1 :=
        { toFun := fun a => ⟨(h₁.1, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          invFun := fun x => x.1.2
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (Prod.ext (Finset.mem_filter.mp x.2).2.symm rfl) }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
    have hB2 : B2.card = 11 := by
      have e : B1 ≃ B2 :=
        { toFun := fun x => ⟨σ.1 x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [pairing_symm]; exact (Finset.mem_filter.mp x.2).2⟩⟩
          invFun := fun x => ⟨σ.1 x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩
          left_inv := fun x => Subtype.ext (pairing_symm σ x.1)
          right_inv := fun x => Subtype.ext (pairing_symm σ x.1) }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_coe, hB1]
    have hcomp : Finset.univ \ (loopHE σ ∪ (B1 ∪ B2)) ⊆ ValidX σ h₁ := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, B1, B2,
        Finset.mem_filter, true_and, true_and, not_or] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1, hx.2.1, hx.2.2⟩
    have hunion : (loopHE σ ∪ (B1 ∪ B2)).card ≤ L + 22 := by
      have hbu := Finset.card_union_le B1 B2
      calc (loopHE σ ∪ (B1 ∪ B2)).card
          ≤ (loopHE σ).card + (B1 ∪ B2).card := Finset.card_union_le _ _
        _ ≤ L + (B1.card + B2.card) := by omega
        _ = L + 22 := by rw [hB1, hB2]
    have huniv : (Finset.univ : Finset (HalfEdge (2 * r) 11)).card = 22 * r := by
      simp [HalfEdge, Fintype.card_prod, Fintype.card_fin]; omega
    have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (HalfEdge (2 * r) 11))
      (loopHE σ ∪ (B1 ∪ B2))
    have hinter : Finset.univ ∩ (loopHE σ ∪ (B1 ∪ B2)) = loopHE σ ∪ (B1 ∪ B2) :=
      Finset.univ_inter _
    rw [hinter, huniv] at hsdiff
    have hle := Finset.card_le_card hcomp
    omega
  -- Map Sigma triple `(σ, h₁, x)` -> `(σ', h₁, σ.1 h₁)`
  let Dom := Σ (σ : SL) (h₁ : loopHE σ.1), ValidX σ.1 h₁.1
  let SameV := Finset.univ.filter fun p : HalfEdge (2 * r) 11 × HalfEdge (2 * r) 11 =>
    p.1.1 = p.2.1 ∧ p.1 ≠ p.2
  have hSameV_card : SameV.card = 220 * r := by
    have h1 : SameV.card = ∑ u : Fin (2 * r),
        (Finset.univ.filter fun ab : Fin 11 × Fin 11 => ab.1 ≠ ab.2).card := by
      have e : SameV ≃ (Σ u : Fin (2 * r), { ab : Fin 11 × Fin 11 // ab.1 ≠ ab.2 }) :=
        { toFun := fun p => ⟨p.1.1.1, ⟨(p.1.1.2, p.1.2.2), fun heq => by
            have hf := (Finset.mem_filter.mp p.2).2.1
            exact (Finset.mem_filter.mp p.2).2.2 (Prod.ext hf heq)⟩⟩
          invFun := fun ⟨u, ⟨⟨a, b⟩, hab⟩⟩ => ⟨((u, a), (u, b)), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, rfl, fun heq => hab (congrArg Prod.snd heq)⟩⟩
          left_inv := fun p => by
            apply Subtype.ext
            ext <;> simp [(Finset.mem_filter.mp p.2).2.1]
          right_inv := fun ⟨u, ⟨⟨a, b⟩, hab⟩⟩ => rfl }
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun u _ => by rw [Fintype.card_subtype]
    have h2 : (Finset.univ.filter fun ab : Fin 11 × Fin 11 => ab.1 ≠ ab.2).card = 110 := by
      decide
    rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hloop_switch : ∀ (σ : Pairing (HalfEdge (2 * r) 11)) (h₁ : HalfEdge (2 * r) 11),
      h₁ ∈ loopHE σ → ∀ x ∈ ValidX σ h₁,
        loopHE (switchPairing σ h₁ x) = ((loopHE σ).erase h₁).erase (σ.1 h₁) := by
    intro σ h₁ hh₁ x hx
    simp only [ValidX, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx1 : x ≠ h₁ := fun h => hx.2.1 (congrArg Prod.fst h)
    have hx2 : x ≠ σ.1 h₁ := by
      intro h
      apply hx.2.1
      have hh1_fst : (σ.1 h₁).1 = h₁.1 := (Finset.mem_filter.mp hh₁).2
      rw [h, hh1_fst]
    ext z
    simp only [Finset.mem_erase, loopHE, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hz1 : z = h₁
    · rw [hz1]
      simp [switchPairing_h1 σ hx1 hx2, hx.2.1]
    · by_cases hz2 : z = σ.1 h₁
      · rw [hz2]
        have hne : σ.1 h₁ ≠ h₁ := pairing_ne σ h₁
        have hfst : (σ.1 h₁).1 = h₁.1 := (Finset.mem_filter.mp hh₁).2
        simp [switchPairing_h2 σ hx1 hx2, hne, hfst, hx.2.2]
      · by_cases hzx : z = x
        · rw [hzx]
          have h1 : (σ.1 x).1 ≠ x.1 := by simpa [loopHE] using hx.1
          simp [switchPairing_x σ hx1 hx2, hx.2.1.symm, h1]
        · by_cases hzy : z = σ.1 x
          · rw [hzy]
            have h1 : (σ.1 (σ.1 x)).1 ≠ (σ.1 x).1 := by
              rw [pairing_symm]
              have := hx.1; simp only [loopHE, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact Ne.symm this
            have hfst : (σ.1 h₁).1 = h₁.1 := (Finset.mem_filter.mp hh₁).2
            simp [switchPairing_y σ hx1 hx2, hfst, Ne.symm hx.2.2, h1]
          · simp [switchPairing_other σ hx1 hx2 hz1 hz2 hzx hzy, hz1, hz2]
  let fwd : Dom → (↥SL2 × ↥SameV) := fun ⟨⟨σ, hσ⟩, ⟨h₁, hh₁⟩, ⟨x, hx⟩⟩ =>
    have hx1 : x ≠ h₁ := fun h => (Finset.mem_filter.mp hx).2.2.1 (congrArg Prod.fst h)
    have hx2 : x ≠ σ.1 h₁ := fun h => (Finset.mem_filter.mp hx).2.2.1 <| by
      rw [h]; exact (Finset.mem_filter.mp hh₁).2
    let σ' := switchPairing σ h₁ x
    have hσ' : σ' ∈ SL2 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq_set := hloop_switch σ h₁ hh₁ x hx
      have h2mem : σ.1 h₁ ∈ (loopHE σ).erase h₁ :=
        Finset.mem_erase.mpr ⟨pairing_ne σ h₁, loopHE_closed σ hh₁⟩
      have h1 := Finset.card_erase_add_one hh₁
      have h2 := Finset.card_erase_add_one h2mem
      have hLσ : (loopHE σ).card = L := (Finset.mem_filter.mp hσ).2
      have h1L : ((loopHE σ).erase h₁).card + 1 = L := h1.trans hLσ
      have h2L : (loopHE σ').card + 1 = ((loopHE σ).erase h₁).card := by
        change (loopHE (switchPairing σ h₁ x)).card + 1 = ((loopHE σ).erase h₁).card
        rw [heq_set]
        exact h2
      omega
    have hp : (h₁, σ.1 h₁) ∈ SameV :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh₁).2.symm,
        (pairing_ne σ h₁).symm⟩
    (⟨σ', hσ'⟩, ⟨(h₁, σ.1 h₁), hp⟩)
  have hinj : Function.Injective fwd := by
    rintro ⟨⟨σ1, hσ1⟩, ⟨h1, hh1⟩, ⟨x1, hx1⟩⟩ ⟨⟨σ2, hσ2⟩, ⟨h2, hh2⟩, ⟨x2, hx2⟩⟩ heq
    have hfst : h1 = h2 := congrArg (fun p => p.2.1.1) heq
    subst hfst
    have hh2_eq : σ1.1 h1 = σ2.1 h1 := congrArg (fun p => p.2.1.2) heq
    have hσ'_eq : switchPairing σ1 h1 x1 = switchPairing σ2 h1 x2 :=
      congrArg (fun p => p.1.1) heq
    have hx1' : x1 ≠ h1 := fun h => (Finset.mem_filter.mp hx1).2.2.1 (congrArg Prod.fst h)
    have hx1'' : x1 ≠ σ1.1 h1 := fun h => (Finset.mem_filter.mp hx1).2.2.1 <| by
      rw [h]; exact (Finset.mem_filter.mp hh1).2
    have hx2' : x2 ≠ h1 := fun h => (Finset.mem_filter.mp hx2).2.2.1 (congrArg Prod.fst h)
    have hx2'' : x2 ≠ σ2.1 h1 := fun h => (Finset.mem_filter.mp hx2).2.2.1 <| by
      rw [h]; exact (Finset.mem_filter.mp hh2).2
    have hx_eq : x1 = x2 := by
      have h1_val := congrArg (fun τ : Pairing (HalfEdge (2 * r) 11) => τ.1 h1) hσ'_eq
      rw [switchPairing_h1 σ1 hx1' hx1'', switchPairing_h1 σ2 hx2' hx2''] at h1_val
      exact h1_val
    subst hx_eq
    have hσ_eq : σ1 = σ2 := by
      have h1 := congrArg (conjPairing (Equiv.swap (σ1.1 h1) x1)) hσ'_eq
      unfold switchPairing at h1
      rw [hh2_eq] at h1
      simpa [conjPairing_swap_self, hh2_eq] using h1
    subst hσ_eq
    rfl
  have hcard_le := Fintype.card_le_of_injective fwd hinj
  have hdom_ge : SL.card * L * (20 * r) ≤ Fintype.card Dom := by
    simp only [Dom, Fintype.card_sigma]
    calc SL.card * L * (20 * r)
        = ∑ σ : ↥SL, (L * (20 * r)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe]; ring
      _ ≤ ∑ σ : ↥SL, ∑ _h₁ : ↥(loopHE σ.1), (20 * r) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hc : (loopHE σ.1).card = L := (Finset.mem_filter.mp σ.2).2
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hc, smul_eq_mul]
      _ ≤ ∑ σ : ↥SL, ∑ h₁ : ↥(loopHE σ.1), Fintype.card ↥(ValidX σ.1 h₁.1) := by
            refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun h₁ _ => ?_
            rw [Fintype.card_coe]
            exact hValid_card σ.1 σ.2 h₁.1
  have hcod : Fintype.card (↥SL2 × ↥SameV) = SL2.card * (220 * r) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hSameV_card]
  have hr_pos : 0 < 20 * r := by omega
  apply Nat.le_of_mul_le_mul_right _ hr_pos
  calc (L * SL.card) * (20 * r) = SL.card * L * (20 * r) := by ring
    _ ≤ Fintype.card Dom := hdom_ge
    _ ≤ Fintype.card (↥SL2 × ↥SameV) := hcard_le
    _ = SL2.card * (220 * r) := hcod
    _ = (11 * SL2.card) * (20 * r) := by ring

lemma card_loopFree_ge (r : ℕ) (hr : 100 ≤ r) :
    (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) ≤
      2 * Real.exp 6 *
        ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => IsLoopFree σ).card : ℝ) := by
  let S : ℕ → ℕ := fun L =>
    (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card = L).card
  have hstep : ∀ k : ℕ, k ≤ 10 → (S (2 * k) : ℝ) ≤ (6 : ℝ) ^ k / (k.factorial : ℝ) * (S 0 : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      norm_num
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hst := card_loopHE_step r hr (2 * (k + 1)) (by omega) (by omega)
      have hst_r : 2 * ((k + 1 : ℕ) : ℝ) * (S (2 * (k + 1)) : ℝ) ≤ 11 * (S (2 * k) : ℝ) := by
        exact_mod_cast hst
      have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hdiv : (S (2 * (k + 1)) : ℝ) ≤ 6 / ((k + 1 : ℝ)) * (S (2 * k) : ℝ) := by
        have h1 : 2 * (k + 1 : ℝ) * (S (2 * (k + 1)) : ℝ) ≤ 12 * (S (2 * k) : ℝ) := by
          push_cast at hst_r
          linarith [show (0 : ℝ) ≤ S (2 * k) from Nat.cast_nonneg _]
        rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
        linarith
      calc (S (2 * (k + 1)) : ℝ)
          ≤ 6 / (k + 1 : ℝ) * (S (2 * k) : ℝ) := hdiv
        _ ≤ 6 / (k + 1 : ℝ) * ((6 : ℝ) ^ k / (k.factorial : ℝ) * (S 0 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left ih' (by positivity)
        _ = (6 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) * (S 0 : ℝ) := by
            rw [Nat.factorial_succ, pow_succ]
            push_cast
            field_simp [hk_pos.ne', (show (k.factorial : ℝ) ≠ 0 by positivity)]
  have hsum_le20 :
      ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card ≤ 20).card : ℝ) ≤
        Real.exp 6 * (S 0 : ℝ) := by
    have hsplit :
        (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card ≤ 20).card =
        ∑ k ∈ Finset.range 11, S (2 * k) := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card ≤ 20)
        (t := Finset.image (fun k => 2 * k) (Finset.range 11))
        (f := fun σ => (loopHE σ).card)
        (fun σ hσ => by
          obtain ⟨k, hk⟩ := loopHE_card_even σ
          have hle := (Finset.mem_filter.mp hσ).2
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hk.symm⟩)
      rw [hfib, Finset.sum_image (fun a _ b _ hab => by omega)]
      refine Finset.sum_congr rfl fun k hk => ?_
      congr 1
      ext σ
      have hk10 : 2 * k ≤ 20 := by have := Finset.mem_range.mp hk; omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hk10, h⟩⟩
    rw [hsplit]
    push_cast
    calc ∑ k ∈ Finset.range 11, (S (2 * k) : ℝ)
        ≤ ∑ k ∈ Finset.range 11, ((6 : ℝ) ^ k / (k.factorial : ℝ) * (S 0 : ℝ)) :=
            Finset.sum_le_sum fun k hk => hstep k (by have := Finset.mem_range.mp hk; omega)
      _ = (∑ k ∈ Finset.range 11, (6 : ℝ) ^ k / (k.factorial : ℝ)) * (S 0 : ℝ) := by
            rw [← Finset.sum_mul]
      _ ≤ Real.exp 6 * (S 0 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 11) (Nat.cast_nonneg _)
  have hS0 : S 0 = (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => IsLoopFree σ).card := by
    dsimp only [S]
    refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
    rw [isLoopFree_iff_loopHE_empty, Finset.card_eq_zero]
  have hmk := card_loopHE_le20_ge r (by omega)
  have hmk_r : (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) ≤
      2 * ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => (loopHE σ).card ≤ 20).card : ℝ) := by
    exact_mod_cast hmk
  rw [← hS0]
  linarith

def excess (r : ℕ) (σ : Pairing (HalfEdge (2 * r) 11)) : ℕ :=
  11 * r - (toGraph σ).edgeFinset.card

def parallelPairs {r : ℕ} (σ : Pairing (HalfEdge (2 * r) 11)) :
    Finset (HalfEdge (2 * r) 11 × HalfEdge (2 * r) 11) :=
  Finset.univ.filter fun p =>
    p.1.1 = p.2.1 ∧ p.1 ≠ p.2 ∧ (σ.1 p.1).1 = (σ.1 p.2).1 ∧ (σ.1 p.1).1 ≠ p.1.1

def multiHE {r : ℕ} (σ : Pairing (HalfEdge (2 * r) 11)) : Finset (HalfEdge (2 * r) 11) :=
  Finset.univ.filter fun h₁ =>
    ∃ h₂ : HalfEdge (2 * r) 11, h₂.1 = h₁.1 ∧ h₂ ≠ h₁ ∧ (σ.1 h₂).1 = (σ.1 h₁).1

lemma isSimple_iff_excess_zero {r : ℕ} (σ : Pairing (HalfEdge (2 * r) 11)) (hlf : IsLoopFree σ) :
    IsSimple σ ↔ excess r σ = 0 := by
  have hle := loopFree_edgeFinset_card_le σ
  have hle' : (toGraph σ).edgeFinset.card ≤ 11 * r := by omega
  rw [isSimple_iff_edgeFinset_card σ hlf, excess]
  omega

lemma loopFree_excess_bounds {r : ℕ} (σ : Pairing (HalfEdge (2 * r) 11)) (hlf : IsLoopFree σ) :
    4 * excess r σ ≤ (parallelPairs σ).card ∧
      2 * excess r σ ≤ (multiHE σ).card ∧ (multiHE σ).card ≤ 4 * excess r σ := by
  have hvertex : ∀ u : Fin (2 * r),
      2 * (11 - (toGraph σ).degree u) ≤ ((parallelPairs σ).filter fun p => p.1.1 = u).card ∧
      11 - (toGraph σ).degree u ≤ ((multiHE σ).filter fun h => h.1 = u).card ∧
      ((multiHE σ).filter fun h => h.1 = u).card ≤ 2 * (11 - (toGraph σ).degree u) := by
    intro u
    let img := Finset.image (fun a : Fin 11 => (σ.1 (u, a)).1) Finset.univ
    let fib : Fin (2 * r) → Finset (Fin 11) := fun v =>
      Finset.univ.filter fun a : Fin 11 => (σ.1 (u, a)).1 = v
    have himg_deg : img.card = (toGraph σ).degree u := by
      have heq : img = (toGraph σ).neighborFinset u := by
        ext v
        rw [Finset.mem_image, SimpleGraph.mem_neighborFinset, adj_toGraph_iff]
        constructor
        · rintro ⟨a, _, rfl⟩
          exact ⟨(hlf (u, a)).symm, a, rfl⟩
        · rintro ⟨_, a, ha⟩
          exact ⟨a, Finset.mem_univ a, ha⟩
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
    have hsum_fib : ∑ v ∈ img, (fib v).card = 11 := by
      have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 11)))
        (t := img) (f := fun a => (σ.1 (u, a)).1)
        (fun a _ => Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      calc ∑ v ∈ img, (fib v).card
          = ∑ b ∈ img, ({a : Fin 11 | (σ.1 (u, a)).1 = b} : Finset (Fin 11)).card := by
              refine Finset.sum_congr rfl fun v _ => congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
        _ = 11 := h1.symm
    have hfib_pos : ∀ v ∈ img, 1 ≤ (fib v).card := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
    have hdiff : 11 - (toGraph σ).degree u = ∑ v ∈ img, ((fib v).card - 1) := by
      have hadd : ∑ v ∈ img, ((fib v).card - 1 + 1) = ∑ v ∈ img, (fib v).card :=
        Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hfib_pos v hv)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, himg_deg, hsum_fib] at hadd
      have hle_deg := degree_toGraph_le σ u
      omega
    have hpar_eq : ((parallelPairs σ).filter fun p => p.1.1 = u).card =
        ∑ v ∈ img, ((fib v).card * (fib v).card - (fib v).card) := by
      let P_u := Finset.univ.filter fun ab : Fin 11 × Fin 11 =>
        ab.1 ≠ ab.2 ∧ (σ.1 (u, ab.1)).1 = (σ.1 (u, ab.2)).1
      have e : P_u ≃ ((parallelPairs σ).filter fun p => p.1.1 = u) :=
        { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
            have h1 := (Finset.mem_filter.mp hab).2
            ⟨((u, a), (u, b)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              rfl, fun h => h1.1 (congrArg Prod.snd h), h1.2, hlf (u, a)⟩, rfl⟩⟩
          invFun := fun ⟨p, hp⟩ =>
            have hp' := Finset.mem_filter.mp hp
            have hpar := (Finset.mem_filter.mp hp'.1).2
            ⟨(p.1.2, p.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h => hpar.2.1 (Prod.ext hpar.1 h),
              by
                have hp1 : (u, p.1.2) = p.1 := Prod.ext hp'.2.symm rfl
                have hp2 : (u, p.2.2) = p.2 := Prod.ext (hp'.2.symm.trans hpar.1) rfl
                rw [hp1, hp2]; exact hpar.2.2.1⟩⟩
          left_inv := fun ⟨⟨a, b⟩, _⟩ => rfl
          right_inv := fun ⟨p, hp⟩ => by
            have hp' := Finset.mem_filter.mp hp
            have hpar := (Finset.mem_filter.mp hp'.1).2
            apply Subtype.ext; ext <;> simp [← hp'.2, hpar.1] }
      have hPu_card : P_u.card = ∑ v ∈ img, (fib v).offDiag.card := by
        rw [Finset.card_eq_sum_card_fiberwise (s := P_u) (t := img)
          (f := fun ab => (σ.1 (u, ab.1)).1)
          (fun ab _ => Finset.mem_image.mpr ⟨ab.1, Finset.mem_univ ab.1, rfl⟩)]
        refine Finset.sum_congr rfl fun v _ => congrArg Finset.card ?_
        ext ⟨a, b⟩
        simp only [P_u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, fib]
        constructor
        · rintro ⟨⟨hne, heq⟩, rfl⟩
          exact ⟨rfl, heq.symm, hne⟩
        · rintro ⟨rfl, hb, hne⟩
          exact ⟨⟨hne, hb.symm⟩, rfl⟩
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_coe, hPu_card]
      refine Finset.sum_congr rfl fun v _ => Finset.offDiag_card (fib v)
    have hmul_eq : ((multiHE σ).filter fun h => h.1 = u).card =
        ∑ v ∈ img, if 2 ≤ (fib v).card then (fib v).card else 0 := by
      let M_u := Finset.univ.filter fun a : Fin 11 =>
        ∃ b : Fin 11, b ≠ a ∧ (σ.1 (u, b)).1 = (σ.1 (u, a)).1
      have e : M_u ≃ ((multiHE σ).filter fun h => h.1 = u) :=
        { toFun := fun ⟨a, ha⟩ =>
            ⟨(u, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rcases (Finset.mem_filter.mp ha).2 with ⟨b, hb, hbeq⟩
              exact ⟨(u, b), rfl, fun h => hb (congrArg Prod.snd h), hbeq⟩⟩, rfl⟩⟩
          invFun := fun ⟨h, hh⟩ =>
            ⟨h.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hh' := Finset.mem_filter.mp hh
              rcases (Finset.mem_filter.mp hh'.1).2 with ⟨h₂, h2f, h2ne, h2eq⟩
              refine ⟨h₂.2, fun hba => h2ne (Prod.ext h2f hba), ?_⟩
              have hp1 : (u, h₂.2) = h₂ := Prod.ext (hh'.2.symm.trans h2f.symm) rfl
              have hp2 : (u, h.2) = h := Prod.ext hh'.2.symm rfl
              rw [hp1, hp2]; exact h2eq⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨h, hh⟩ =>
            Subtype.ext (Prod.ext (Finset.mem_filter.mp hh).2.symm rfl) }
      have hMu_card : M_u.card = ∑ v ∈ img, (M_u.filter fun a => (σ.1 (u, a)).1 = v).card :=
        Finset.card_eq_sum_card_fiberwise (s := M_u) (t := img)
          (f := fun a => (σ.1 (u, a)).1)
          (fun a _ => Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_coe, hMu_card]
      refine Finset.sum_congr rfl fun v hv => ?_
      by_cases h2 : 2 ≤ (fib v).card
      · rw [if_pos h2]
        refine congrArg Finset.card (Finset.ext fun a => ?_)
        simp only [M_u, fib, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ha⟩; exact ha
        · intro ha
          have hc : 1 < (fib v).card := by omega
          obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp hc
          have hx' : (σ.1 (u, x)).1 = v := (Finset.mem_filter.mp hx).2
          have hy' : (σ.1 (u, y)).1 = v := (Finset.mem_filter.mp hy).2
          by_cases hax : a = x
          · exact ⟨⟨y, fun heq => hxy (hax ▸ heq.symm), hy'.trans ha.symm⟩, ha⟩
          · exact ⟨⟨x, fun heq => hax heq.symm, hx'.trans ha.symm⟩, ha⟩
      · rw [if_neg h2, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [M_u, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rcases ha with ⟨⟨b, hbne, hbeq⟩, haeq⟩
        have h1 : a ∈ fib v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haeq⟩
        have h2' : b ∈ fib v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbeq.trans haeq⟩
        have hlt := Finset.one_lt_card.mpr ⟨a, h1, b, h2', hbne.symm⟩
        omega
    rw [hdiff, hpar_eq, hmul_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hc := hfib_pos v hv
      rcases le_or_gt 2 (fib v).card with h2 | h1
      · calc 2 * ((fib v).card - 1)
            ≤ (fib v).card * ((fib v).card - 1) := Nat.mul_le_mul_right _ h2
          _ = (fib v).card * (fib v).card - (fib v).card := Nat.mul_sub_one _ _
      · have heq1 : (fib v).card = 1 := by omega
        simp [heq1]
    · refine Finset.sum_le_sum fun v hv => ?_
      have hc := hfib_pos v hv
      split_ifs <;> omega
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hc := hfib_pos v hv
      split_ifs <;> omega
  have hsum_deg := SimpleGraph.sum_degrees_eq_twice_card_edges (toGraph σ)
  have hle_deg := loopFree_edgeFinset_card_le σ
  have hex_sum : 2 * excess r σ = ∑ u : Fin (2 * r), (11 - (toGraph σ).degree u) := by
    have hadd : ∑ u : Fin (2 * r), (11 - (toGraph σ).degree u + (toGraph σ).degree u) =
        ∑ _u : Fin (2 * r), 11 :=
      Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (degree_toGraph_le σ u)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hsum_deg] at hadd
    rw [excess]
    omega
  have hpar_part : (parallelPairs σ).card =
      ∑ u : Fin (2 * r), ((parallelPairs σ).filter fun p => p.1.1 = u).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := parallelPairs σ) (t := Finset.univ)
      (f := fun p => p.1.1) (fun _ _ => Finset.mem_univ _)]
  have hmul_part : (multiHE σ).card =
      ∑ u : Fin (2 * r), ((multiHE σ).filter fun h => h.1 = u).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := multiHE σ) (t := Finset.univ)
      (f := fun h => h.1) (fun _ _ => Finset.mem_univ _)]
  have h1 : 4 * excess r σ ≤ (parallelPairs σ).card := by
    rw [show 4 * excess r σ = 2 * (2 * excess r σ) by ring, hex_sum, hpar_part, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => (hvertex u).1
  have h2 : 2 * excess r σ ≤ (multiHE σ).card := by
    rw [hex_sum, hmul_part]
    exact Finset.sum_le_sum fun u _ => (hvertex u).2.1
  have h3 : (multiHE σ).card ≤ 4 * excess r σ := by
    rw [hmul_part, show 4 * excess r σ = 2 * (2 * excess r σ) by ring, hex_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => (hvertex u).2.2
  exact ⟨h1, h2, h3⟩

lemma sum_parallelPairs_le (r : ℕ) (hr : 1 ≤ r) :
    ∑ σ : Pairing (HalfEdge (2 * r) 11), (parallelPairs σ).card ≤
      100 * Fintype.card (Pairing (HalfEdge (2 * r) 11)) := by
  let P0 := Finset.univ.filter fun p : HalfEdge (2 * r) 11 × HalfEdge (2 * r) 11 =>
    p.1.1 = p.2.1 ∧ p.1 ≠ p.2
  have hP0_card : P0.card = 220 * r := by
    have e : P0 ≃ (Σ u : Fin (2 * r), { ab : Fin 11 × Fin 11 // ab.1 ≠ ab.2 }) :=
      { toFun := fun p => ⟨p.1.1.1, ⟨(p.1.1.2, p.1.2.2), fun heq =>
          (Finset.mem_filter.mp p.2).2.2 (Prod.ext (Finset.mem_filter.mp p.2).2.1 heq)⟩⟩
        invFun := fun ⟨u, ⟨⟨a, b⟩, hab⟩⟩ => ⟨((u, a), (u, b)), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl, fun heq => hab (congrArg Prod.snd heq)⟩⟩
        left_inv := fun p => by
          apply Subtype.ext; ext <;> simp [(Finset.mem_filter.mp p.2).2.1]
        right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
    have h110 : (Finset.univ.filter fun ab : Fin 11 × Fin 11 => ab.1 ≠ ab.2).card = 110 := by decide
    simp_rw [Fintype.card_subtype]
    rw [h110, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hswap :
      ∑ σ : Pairing (HalfEdge (2 * r) 11), (parallelPairs σ).card =
      ∑ p ∈ P0, ∑ q ∈ P0.filter (fun q => q.1.1 ≠ p.1.1),
        (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
          σ.1 p.1 = q.1 ∧ σ.1 p.2 = q.2).card := by
    have h1 : ∀ σ : Pairing (HalfEdge (2 * r) 11),
        (parallelPairs σ).card =
        ∑ p ∈ P0, ∑ q ∈ P0.filter (fun q => q.1.1 ≠ p.1.1),
          if σ.1 p.1 = q.1 ∧ σ.1 p.2 = q.2 then 1 else 0 := by
      intro σ
      rw [parallelPairs, Finset.card_filter]
      have hsplit : (Finset.univ : Finset (HalfEdge (2 * r) 11 × HalfEdge (2 * r) 11)).sum
          (fun p => if p.1.1 = p.2.1 ∧ p.1 ≠ p.2 ∧
            (σ.1 p.1).1 = (σ.1 p.2).1 ∧ (σ.1 p.1).1 ≠ p.1.1 then 1 else 0) =
          ∑ p ∈ P0, if (σ.1 p.1).1 = (σ.1 p.2).1 ∧ (σ.1 p.1).1 ≠ p.1.1 then 1 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1.1 = p.2.1 ∧ p.1 ≠ p.2
        · simp [hp]
        · rw [if_neg (fun h => hp ⟨h.1, h.2.1⟩), if_neg hp]
      rw [hsplit]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp0 := (Finset.mem_filter.mp hp).2
      by_cases hcond : (σ.1 p.1).1 = (σ.1 p.2).1 ∧ (σ.1 p.1).1 ≠ p.1.1
      · rw [if_pos hcond]
        have hmem : (σ.1 p.1, σ.1 p.2) ∈ P0.filter (fun q => q.1.1 ≠ p.1.1) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.1, ?_⟩, hcond.2⟩
          exact fun h => hp0.2 (pairing_apply_inj σ h)
        rw [Finset.sum_eq_single (σ.1 p.1, σ.1 p.2)]
        · simp
        · intro q _ hqne; split_ifs with hq; exact absurd (Prod.ext hq.1.symm hq.2.symm) hqne; rfl
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg hcond]
        symm
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [if_neg]
        rintro ⟨hq1, hq2⟩
        have hq' := Finset.mem_filter.mp hq
        have hq0 := (Finset.mem_filter.mp hq'.1).2
        apply hcond
        exact ⟨by rw [hq1, hq2]; exact hq0.1, by rw [hq1]; exact hq'.2⟩
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
  have hQ_card : ∀ p ∈ P0, (P0.filter fun q => q.1.1 ≠ p.1.1).card = 220 * r - 110 := by
    intro p _
    let B := P0.filter fun q => q.1.1 = p.1.1
    have hB : B.card = 110 := by
      have e : { ab : Fin 11 × Fin 11 // ab.1 ≠ ab.2 } ≃ B :=
        { toFun := fun ⟨⟨a, b⟩, hab⟩ => ⟨((p.1.1, a), (p.1.1, b)),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
              fun heq => hab (congrArg Prod.snd heq)⟩, rfl⟩⟩
          invFun := fun q =>
            have hq := Finset.mem_filter.mp q.2
            have hq0 := (Finset.mem_filter.mp hq.1).2
            ⟨(q.1.1.2, q.1.2.2), fun heq => hq0.2 (Prod.ext hq0.1 heq)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun q => by
            have hq := Finset.mem_filter.mp q.2
            have hq0 := (Finset.mem_filter.mp hq.1).2
            apply Subtype.ext; ext <;> simp [← hq.2, hq0.1] }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_subtype]
      decide
    have hsplit := Finset.card_filter_add_card_filter_not
      (p := fun q => q.1.1 = p.1.1) (s := P0)
    have hsplit' : 110 + (P0.filter fun q => q.1.1 ≠ p.1.1).card = 220 * r := by
      simpa [B, hB, hP0_card, ne_eq] using hsplit
    omega
  have hcardHE : Fintype.card (HalfEdge (2 * r) 11) = 2 * ((11 * r - 2) + 2) := by
    simp [HalfEdge, Fintype.card_prod, Fintype.card_fin]; omega
  have hmul :
      (22 * r - 1) * (22 * r - 3) *
        ∑ σ : Pairing (HalfEdge (2 * r) 11), (parallelPairs σ).card =
      (220 * r) * (220 * r - 110) * Fintype.card (Pairing (HalfEdge (2 * r) 11)) := by
    rw [hswap, Finset.mul_sum]
    have hinner : ∀ p ∈ P0,
        (22 * r - 1) * (22 * r - 3) *
          ∑ q ∈ P0.filter (fun q => q.1.1 ≠ p.1.1),
            (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
              σ.1 p.1 = q.1 ∧ σ.1 p.2 = q.2).card =
        (220 * r - 110) * Fintype.card (Pairing (HalfEdge (2 * r) 11)) := by
      intro p hp
      have hp0 := (Finset.mem_filter.mp hp).2
      rw [Finset.mul_sum]
      have hterm : ∀ q ∈ P0.filter (fun q => q.1.1 ≠ p.1.1),
          (22 * r - 1) * (22 * r - 3) *
            (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
              σ.1 p.1 = q.1 ∧ σ.1 p.2 = q.2).card =
          Fintype.card (Pairing (HalfEdge (2 * r) 11)) := by
        intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hq0 := (Finset.mem_filter.mp hq'.1).2
        have hne_fst : q.1.1 ≠ p.1.1 := hq'.2
        have hp1q1 : p.1 ≠ q.1 := fun h => hne_fst (congrArg Prod.fst h).symm
        have hp2q2 : p.2 ≠ q.2 := fun h =>
          hne_fst (hq0.1.trans ((congrArg Prod.fst h).symm.trans hp0.1.symm))
        have hp2p1 : p.2 ≠ p.1 := hp0.2.symm
        have hp2q1 : p.2 ≠ q.1 := fun h => hne_fst ((congrArg Prod.fst h).symm.trans hp0.1.symm)
        have hq2p1 : q.2 ≠ p.1 := fun h => hne_fst (hq0.1.trans (congrArg Prod.fst h))
        have hq2q1 : q.2 ≠ q.1 := hq0.2.symm
        have hfix := card_pairing_fix_two_pairs (11 * r - 2) hcardHE hp1q1 hp2q2 hp2p1 hp2q1 hq2p1 hq2q1
        have heq1 : 2 * (11 * r - 2) + 1 = 22 * r - 3 := by omega
        have heq2 : 2 * (11 * r - 2) + 3 = 22 * r - 1 := by omega
        rw [heq1, heq2, mul_comm (22 * r - 3) (22 * r - 1), mul_comm] at hfix
        exact hfix
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hQ_card p hp, smul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hP0_card, smul_eq_mul]
    ring
  have hbound : (220 * r) * (220 * r - 110) ≤ 100 * ((22 * r - 1) * (22 * r - 3)) := by
    have hdiv : 220 * r - 110 = 110 * (2 * r - 1) := by omega
    rw [hdiv]
    have h22_1 : 1 ≤ 22 * r := by omega
    have h22_3 : 3 ≤ 22 * r := by omega
    have h2_1 : 1 ≤ 2 * r := by omega
    zify [h22_1, h22_3, h2_1]
    nlinarith
  have hpos : 0 < (22 * r - 1) * (22 * r - 3) := by
    have h1 : 0 < 22 * r - 1 := by omega
    have h2 : 0 < 22 * r - 3 := by omega
    exact mul_pos h1 h2
  nlinarith

lemma card_excess_le72900_ge (r : ℕ) (hr : 100 ≤ r) :
    ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => IsLoopFree σ).card : ℝ) ≤
      2 * ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
        IsLoopFree σ ∧ excess r σ ≤ 72900).card : ℝ) := by
  let LF := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => IsLoopFree σ
  let B := LF.filter fun σ => excess r σ ≤ 72900
  have hsum_4ex :
      (4 * ∑ σ ∈ LF, excess r σ : ℝ) ≤
        100 * (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) := by
    have h1 : 4 * ∑ σ ∈ LF, excess r σ ≤ ∑ σ ∈ LF, (parallelPairs σ).card := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun σ hσ =>
        (loopFree_excess_bounds σ (Finset.mem_filter.mp hσ).2).1
    have h2 : ∑ σ ∈ LF, (parallelPairs σ).card ≤
        ∑ σ : Pairing (HalfEdge (2 * r) 11), (parallelPairs σ).card :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 := sum_parallelPairs_le r (by omega)
    exact_mod_cast h1.trans (h2.trans h3)
  have hlf_bound := card_loopFree_ge r hr
  have hexp6 : Real.exp 6 < 729 := by
    calc Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 6 := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by decide)
      _ = 729 := by norm_num
  have hsum_ex : (∑ σ ∈ LF, excess r σ : ℝ) ≤ 36450 * (LF.card : ℝ) := by
    have h100 : (100 * Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) ≤
        100 * (2 * Real.exp 6 * (LF.card : ℝ)) := by linarith
    have h729 : 100 * (2 * Real.exp 6 * (LF.card : ℝ)) ≤ 145800 * (LF.card : ℝ) := by
      have hpos : (0 : ℝ) ≤ LF.card := Nat.cast_nonneg _
      nlinarith
    have h4 : (4 : ℝ) * (∑ σ ∈ LF, (excess r σ : ℝ)) ≤ 145800 * (LF.card : ℝ) := by
      have hsum_4ex' : (4 : ℝ) * ∑ σ ∈ LF, (excess r σ : ℝ) ≤
          100 * (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_sum] using hsum_4ex
      linarith [hsum_4ex', h100, h729]
    linarith [h4]
  have hB_eq : B = Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
      IsLoopFree σ ∧ excess r σ ≤ 72900 := by
    ext σ; simp [B, LF, Finset.mem_filter]
  rw [← hB_eq]
  by_contra hlt
  push Not at hlt
  have hcomp : (LF.card : ℝ) < 2 * ((LF \ B).card : ℝ) := by
    have hpart : (LF \ B).card + B.card = LF.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hpart_r : ((LF \ B).card : ℝ) + (B.card : ℝ) = (LF.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hsum_ge : (72901 : ℝ) * ((LF \ B).card : ℝ) ≤ (∑ σ ∈ LF, excess r σ : ℝ) := by
    have h1 : 72901 * (LF \ B).card ≤ ∑ σ ∈ LF \ B, excess r σ := by
      calc 72901 * (LF \ B).card = ∑ _σ ∈ LF \ B, 72901 := by simp [mul_comm]
        _ ≤ ∑ σ ∈ LF \ B, excess r σ := by
            refine Finset.sum_le_sum fun σ hσ => ?_
            simp only [Finset.mem_sdiff, B, Finset.mem_filter, not_and] at hσ
            have hgt := hσ.2 hσ.1
            omega
    have h2 : ∑ σ ∈ LF \ B, excess r σ ≤ ∑ σ ∈ LF, excess r σ :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    exact_mod_cast h1.trans h2
  nlinarith

lemma card_excess_step (r : ℕ) (hr : 30000 ≤ r) (k : ℕ) (hk1 : 1 ≤ k) (hkMax : k ≤ 72900) :
    k * (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
      IsLoopFree σ ∧ excess r σ = k).card ≤
    121 * (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
      IsLoopFree σ ∧ excess r σ = k - 1).card := by
  let Sk := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
    IsLoopFree σ ∧ excess r σ = k
  let Sk1 := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
    IsLoopFree σ ∧ excess r σ = k - 1
  let ValidX2 (σ : Pairing (HalfEdge (2 * r) 11)) (h₁ : HalfEdge (2 * r) 11) :
      Finset (HalfEdge (2 * r) 11) :=
    Finset.univ.filter fun x =>
      x ∉ multiHE σ ∧
      x.1 ≠ h₁.1 ∧ x.1 ≠ (σ.1 h₁).1 ∧
      ¬ (toGraph σ).Adj h₁.1 x.1 ∧ ¬ (toGraph σ).Adj (σ.1 h₁).1 x.1 ∧
      (σ.1 x).1 ≠ h₁.1 ∧ (σ.1 x).1 ≠ (σ.1 h₁).1 ∧
      ¬ (toGraph σ).Adj h₁.1 (σ.1 x).1 ∧ ¬ (toGraph σ).Adj (σ.1 h₁).1 (σ.1 x).1
  have hValid_card : ∀ σ ∈ Sk, ∀ h₁ : HalfEdge (2 * r) 11, 11 * r ≤ (ValidX2 σ h₁).card := by
    intro σ hσ h₁
    have hσ' := (Finset.mem_filter.mp hσ).2
    let u := h₁.1
    let v := (σ.1 h₁).1
    let ForbV : Finset (Fin (2 * r)) :=
      {u, v} ∪ (toGraph σ).neighborFinset u ∪ (toGraph σ).neighborFinset v
    have hForbV_card : ForbV.card ≤ 24 := by
      have hu := degree_toGraph_le σ u
      have hv := degree_toGraph_le σ v
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hu hv
      have huv : ({u, v} : Finset (Fin (2 * r))).card ≤ 2 := Finset.card_le_two
      calc ForbV.card
          ≤ ({u, v} ∪ (toGraph σ).neighborFinset u).card + ((toGraph σ).neighborFinset v).card :=
              Finset.card_union_le _ _
        _ ≤ ({u, v} : Finset (Fin (2 * r))).card + ((toGraph σ).neighborFinset u).card +
              ((toGraph σ).neighborFinset v).card := by
              have := Finset.card_union_le ({u, v} : Finset (Fin (2 * r))) ((toGraph σ).neighborFinset u)
              omega
        _ ≤ 2 + 11 + 11 := by omega
    let B1 := Finset.univ.filter fun x : HalfEdge (2 * r) 11 => x.1 ∈ ForbV
    let B2 := Finset.univ.filter fun x : HalfEdge (2 * r) 11 => (σ.1 x).1 ∈ ForbV
    have hB1_card : B1.card ≤ 24 * 11 := by
      have hpart : B1.card = ∑ w ∈ ForbV, (B1.filter fun x => x.1 = w).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (s := B1) (t := ForbV)
          (f := fun x => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)]
      have hle_11 : ∀ w ∈ ForbV, (B1.filter fun x => x.1 = w).card ≤ 11 := by
        intro w _
        let F := Finset.univ.filter fun x : HalfEdge (2 * r) 11 => x.1 = w
        have hF : F.card = 11 := by
          have e : Fin 11 ≃ F :=
            { toFun := fun a => ⟨(w, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
              invFun := fun x => x.1.2
              left_inv := fun _ => rfl
              right_inv := fun x => Subtype.ext (Prod.ext (Finset.mem_filter.mp x.2).2.symm rfl) }
          rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
        exact (Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)).trans hF.le
      rw [hpart]
      calc ∑ w ∈ ForbV, (B1.filter fun x => x.1 = w).card
          ≤ ∑ _w ∈ ForbV, 11 := Finset.sum_le_sum hle_11
        _ = ForbV.card * 11 := by simp [smul_eq_mul]
        _ ≤ 24 * 11 := Nat.mul_le_mul_right 11 hForbV_card
    have hB2_card : B2.card ≤ 24 * 11 := by
      have e : B1 ≃ B2 :=
        { toFun := fun x => ⟨σ.1 x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [pairing_symm]; exact (Finset.mem_filter.mp x.2).2⟩⟩
          invFun := fun x => ⟨σ.1 x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩
          left_inv := fun x => Subtype.ext (pairing_symm σ x.1)
          right_inv := fun x => Subtype.ext (pairing_symm σ x.1) }
      rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_coe]
      exact hB1_card
    have hmul_card : (multiHE σ).card ≤ 4 * 72900 := by
      have := (loopFree_excess_bounds σ hσ'.1).2.2
      omega
    have hsub : Finset.univ \ (multiHE σ ∪ (B1 ∪ B2)) ⊆ ValidX2 σ h₁ := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, B1, B2,
        Finset.mem_filter, true_and, true_and, not_or] at hx
      simp only [ValidX2, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx_not_forb : x.1 ∉ ForbV := hx.2.1
      have hsx_not_forb : (σ.1 x).1 ∉ ForbV := hx.2.2
      simp only [ForbV, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset, not_or] at hx_not_forb hsx_not_forb
      exact ⟨hx.1, hx_not_forb.1.1.1, hx_not_forb.1.1.2, hx_not_forb.1.2, hx_not_forb.2,
        hsx_not_forb.1.1.1, hsx_not_forb.1.1.2, hsx_not_forb.1.2, hsx_not_forb.2⟩
    have hunion : (multiHE σ ∪ (B1 ∪ B2)).card ≤ 4 * 72900 + 24 * 11 + 24 * 11 := by
      have h1 := Finset.card_union_le (multiHE σ) (B1 ∪ B2)
      have h2 := Finset.card_union_le B1 B2
      omega
    have huniv : (Finset.univ : Finset (HalfEdge (2 * r) 11)).card = 22 * r := by
      simp [HalfEdge, Fintype.card_prod, Fintype.card_fin]; omega
    have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (HalfEdge (2 * r) 11))
      (multiHE σ ∪ (B1 ∪ B2))
    rw [Finset.univ_inter, huniv] at hsdiff
    have hle := Finset.card_le_card hsub
    omega
  have hswitch_spec : ∀ σ ∈ Sk, ∀ h₁ ∈ multiHE σ, ∀ x ∈ ValidX2 σ h₁,
      IsLoopFree (switchPairing σ h₁ x) ∧
      (toGraph (switchPairing σ h₁ x)).edgeFinset.card = (toGraph σ).edgeFinset.card + 1 := by
    intro σ hσ h₁ hh₁ x hx
    have hlf : IsLoopFree σ := (Finset.mem_filter.mp hσ).2.1
    simp only [ValidX2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hx_nmulti, hxu, hxv, haxu, haxv, hzu, hzv, hazu, hazv⟩
    have hx1 : x ≠ h₁ := fun h => hxu (congrArg Prod.fst h)
    have hx2 : x ≠ σ.1 h₁ := fun h => hxv (congrArg Prod.fst h)
    let σ' := switchPairing σ h₁ x
    let u := h₁.1
    let y := σ.1 h₁
    let v := y.1
    let w := x.1
    let yx := σ.1 x
    let z := yx.1
    have huv : u ≠ v := (hlf h₁).symm
    have hwz : w ≠ z := (hlf x).symm
    have hlf' : IsLoopFree σ' := by
      intro t
      by_cases ht1 : t = h₁
      · rw [ht1, switchPairing_h1 σ hx1 hx2]; exact hxu
      · by_cases ht2 : t = y
        · rw [ht2, switchPairing_h2 σ hx1 hx2]; exact hzv
        · by_cases htx : t = x
          · rw [htx, switchPairing_x σ hx1 hx2]; exact hxu.symm
          · by_cases hty : t = yx
            · rw [hty, switchPairing_y σ hx1 hx2]; exact hzv.symm
            · rw [switchPairing_other σ hx1 hx2 ht1 ht2 htx hty]; exact hlf t
    refine ⟨hlf', ?_⟩
    obtain ⟨h₂, h2_fst, h2_ne, h2_pfst⟩ := (Finset.mem_filter.mp hh₁).2
    have h2_not_y : h₂ ≠ y := fun h => huv (h2_fst.symm.trans (congrArg Prod.fst h))
    have h2_not_x : h₂ ≠ x := fun h => hxu (h2_fst ▸ congrArg Prod.fst h.symm)
    have h2_not_yx : h₂ ≠ yx := fun h => hzu (h2_fst ▸ congrArg Prod.fst h.symm)
    have hσ'h2 : σ'.1 h₂ = σ.1 h₂ := switchPairing_other σ hx1 hx2 h2_ne h2_not_y h2_not_x h2_not_yx
    have h_not_wz : ¬ (toGraph σ').Adj w z := by
      rintro ⟨_, c, b, hc⟩
      have hne1 : (w, c) ≠ h₁ := fun h => by have hf := congrArg Prod.fst h; exact hxu hf
      have hne2 : (w, c) ≠ y := fun h => by have hf := congrArg Prod.fst h; exact hxv hf
      have hney : (w, c) ≠ yx := fun h => by have hf := congrArg Prod.fst h; exact hwz hf
      by_cases hcx : (w, c) = x
      · rw [hcx, switchPairing_x σ hx1 hx2] at hc
        exact hzu (congrArg Prod.fst hc).symm
      · rw [switchPairing_other σ hx1 hx2 hne1 hne2 hcx hney] at hc
        apply hx_nmulti
        have hce : (σ.1 (w, c)).1 = (σ.1 x).1 := by
          have hf := congrArg Prod.fst hc
          exact hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(w, c), rfl, hcx, hce⟩⟩
    have h_adj_uw : (toGraph σ').Adj u w := by
      rw [adj_toGraph_iff]
      exact ⟨hxu.symm, h₁.2, by rw [show (u, h₁.2) = h₁ from Prod.mk.eta, switchPairing_h1 σ hx1 hx2]⟩
    have h_adj_vz : (toGraph σ').Adj v z := by
      rw [adj_toGraph_iff]
      exact ⟨hzv.symm, y.2, by rw [show (v, y.2) = y from Prod.mk.eta, switchPairing_h2 σ hx1 hx2]⟩
    have h_adj_uv : (toGraph σ').Adj u v := by
      rw [adj_toGraph_iff]
      exact ⟨huv, h₂.2, by
        rw [show (u, h₂.2) = h₂ from Prod.ext h2_fst.symm rfl, hσ'h2]
        exact h2_pfst⟩
    have h_edge_wz : s(w, z) ∈ (toGraph σ).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, adj_toGraph_iff]
      exact ⟨hwz, x.2, by rw [show (w, x.2) = x from Prod.mk.eta]⟩
    have heq_adj : ∀ a b : Fin (2 * r), (toGraph σ').Adj a b ↔
        (a = u ∧ b = w) ∨ (a = w ∧ b = u) ∨ (a = v ∧ b = z) ∨ (a = z ∧ b = v) ∨
        (¬((a = w ∧ b = z) ∨ (a = z ∧ b = w)) ∧ (toGraph σ).Adj a b) := by
      intro a b
      by_cases he_uw : (a = u ∧ b = w) ∨ (a = w ∧ b = u)
      · rcases he_uw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [h_adj_uw]
        · simp [h_adj_uw.symm]
      · by_cases he_vz : (a = v ∧ b = z) ∨ (a = z ∧ b = v)
        · rcases he_vz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [h_adj_vz]
          · simp [h_adj_vz.symm]
        · by_cases he_wz : (a = w ∧ b = z) ∨ (a = z ∧ b = w)
          · have hnot : ¬ (toGraph σ').Adj a b := by
              rcases he_wz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h_not_wz
              · exact fun h => h_not_wz h.symm
            constructor
            · intro h; exact absurd h hnot
            · intro h; rcases h with h1 | h2 | h3 | h4 | ⟨hn, _⟩
              · exact absurd (Or.inl h1) he_uw
              · exact absurd (Or.inr h2) he_uw
              · exact absurd (Or.inl h3) he_vz
              · exact absurd (Or.inr h4) he_vz
              · exact absurd he_wz hn
          · have hiff : (toGraph σ').Adj a b ↔ (toGraph σ).Adj a b := by
              constructor
              · intro hadj
                rw [adj_toGraph_iff] at hadj ⊢
                rcases hadj with ⟨hab, c, hc⟩
                refine ⟨hab, c, ?_⟩
                by_cases h1c : (a, c) = h₁
                · rw [h1c, switchPairing_h1 σ hx1 hx2] at hc
                  have ha : a = u := congrArg Prod.fst h1c
                  exact absurd (Or.inl ⟨ha, hc.symm⟩) he_uw
                · by_cases h2c : (a, c) = y
                  · rw [h2c, switchPairing_h2 σ hx1 hx2] at hc
                    have ha : a = v := congrArg Prod.fst h2c
                    exact absurd (Or.inl ⟨ha, hc.symm⟩) he_vz
                  · by_cases hxc : (a, c) = x
                    · rw [hxc, switchPairing_x σ hx1 hx2] at hc
                      have ha : a = w := congrArg Prod.fst hxc
                      exact absurd (Or.inr ⟨ha, hc.symm⟩) he_uw
                    · by_cases hyc : (a, c) = yx
                      · rw [hyc, switchPairing_y σ hx1 hx2] at hc
                        have ha : a = z := congrArg Prod.fst hyc
                        exact absurd (Or.inr ⟨ha, hc.symm⟩) he_vz
                      · rwa [switchPairing_other σ hx1 hx2 h1c h2c hxc hyc] at hc
              · intro hadj
                rw [adj_toGraph_iff] at hadj ⊢
                rcases hadj with ⟨hab, c, hc⟩
                by_cases he_uv : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
                · rcases he_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (adj_toGraph_iff σ' u v).mp h_adj_uv
                  · exact (adj_toGraph_iff σ' v u).mp h_adj_uv.symm
                · refine ⟨hab, c, ?_⟩
                  have h1c : (a, c) ≠ h₁ := fun h => by
                    have ha : a = u := congrArg Prod.fst h
                    have hb : b = v := by rw [← hc, h]
                    exact he_uv (Or.inl ⟨ha, hb⟩)
                  have h2c : (a, c) ≠ y := fun h => by
                    have ha : a = v := congrArg Prod.fst h
                    have hb : b = u := by rw [← hc, h]; exact congrArg Prod.fst (pairing_symm σ h₁)
                    exact he_uv (Or.inr ⟨ha, hb⟩)
                  have hxc : (a, c) ≠ x := fun h => by
                    have ha : a = w := congrArg Prod.fst h
                    have hb : b = z := by rw [← hc, h]
                    exact he_wz (Or.inl ⟨ha, hb⟩)
                  have hyc : (a, c) ≠ yx := fun h => by
                    have ha : a = z := congrArg Prod.fst h
                    have hb : b = w := by rw [← hc, h]; exact congrArg Prod.fst (pairing_symm σ x)
                    exact he_wz (Or.inr ⟨ha, hb⟩)
                  rwa [switchPairing_other σ hx1 hx2 h1c h2c hxc hyc]
            constructor
            · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨he_wz, hiff.mp h⟩)))
            · intro h; rcases h with h1 | h2 | h3 | h4 | ⟨_, h5⟩
              · exact absurd (Or.inl h1) he_uw
              · exact absurd (Or.inr h2) he_uw
              · exact absurd (Or.inl h3) he_vz
              · exact absurd (Or.inr h4) he_vz
              · exact hiff.mpr h5
    have hedg_eq : (toGraph σ').edgeFinset =
        insert s(u, w) (insert s(v, z) ((toGraph σ).edgeFinset.erase s(w, z))) := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_erase,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, heq_adj]
      by_cases huw : s(a, b) = s(u, w)
      · rw [Sym2.eq_iff] at huw
        have hLHS : (a = u ∧ b = w) ∨ (a = w ∧ b = u) ∨ (a = v ∧ b = z) ∨ (a = z ∧ b = v) ∨
            (¬((a = w ∧ b = z) ∨ (a = z ∧ b = w)) ∧ (toGraph σ).Adj a b) := by
          rcases huw with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        have hRHS : s(a, b) = s(u, w) ∨ s(a, b) = s(v, z) ∨
            (s(a, b) ≠ s(w, z) ∧ (toGraph σ).Adj a b) := Or.inl (Sym2.eq_iff.mpr huw)
        exact iff_of_true hLHS hRHS
      · by_cases hvz : s(a, b) = s(v, z)
        · rw [Sym2.eq_iff] at hvz
          have hLHS : (a = u ∧ b = w) ∨ (a = w ∧ b = u) ∨ (a = v ∧ b = z) ∨ (a = z ∧ b = v) ∨
              (¬((a = w ∧ b = z) ∨ (a = z ∧ b = w)) ∧ (toGraph σ).Adj a b) := by
            rcases hvz with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          have hRHS : s(a, b) = s(u, w) ∨ s(a, b) = s(v, z) ∨
              (s(a, b) ≠ s(w, z) ∧ (toGraph σ).Adj a b) := Or.inr (Or.inl (Sym2.eq_iff.mpr hvz))
          exact iff_of_true hLHS hRHS
        · simp only [Sym2.eq_iff, ne_eq] at huw hvz ⊢
          constructor
          · rintro (h | h | h | h | ⟨hnw, hadj⟩)
            · exact absurd (Or.inl h) huw
            · exact absurd (Or.inr h) huw
            · exact absurd (Or.inl h) hvz
            · exact absurd (Or.inr h) hvz
            · exact Or.inr (Or.inr ⟨hnw, hadj⟩)
          · rintro (h | h | ⟨hnw, hadj⟩)
            · exact absurd h huw
            · exact absurd h hvz
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hnw, hadj⟩)))
    rw [hedg_eq]
    have hnot_vz : s(v, z) ∉ (toGraph σ).edgeFinset.erase s(w, z) := by
      intro hmem
      have h1 := (Finset.mem_erase.mp hmem).2
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h1
      dsimp only [v, z, y, yx] at h1
      exact hazv h1
    have hnot_uw : s(u, w) ∉ insert s(v, z) ((toGraph σ).edgeFinset.erase s(w, z)) := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmem2
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hu1, hw1⟩ | ⟨hu1, hw1⟩
        · exact huv hu1
        · dsimp only [u, z] at hu1
          exact hzu hu1.symm
      · have h1 := (Finset.mem_erase.mp hmem2).2
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h1
        exact haxu h1
    rw [Finset.card_insert_of_notMem hnot_uw, Finset.card_insert_of_notMem hnot_vz]
    have hcard_er := Finset.card_erase_add_one h_edge_wz
    omega
  -- Construct injective map into Sk1 × HalfEdge × Fin 11 × Fin 11
  let Dom := Σ (σ : Sk) (h₁ : multiHE σ.1), ValidX2 σ.1 h₁.1
  let fwd : Dom → (↥Sk1 × HalfEdge (2 * r) 11 × Fin 11 × Fin 11) :=
    fun ⟨⟨σ, hσ⟩, ⟨h₁, hh₁⟩, ⟨x, hx⟩⟩ =>
      have hlf : IsLoopFree σ := (Finset.mem_filter.mp hσ).2.1
      have hexk : excess r σ = k := (Finset.mem_filter.mp hσ).2.2
      let σ' := switchPairing σ h₁ x
      have hsp := hswitch_spec σ hσ h₁ hh₁ x hx
      have hσ' : σ' ∈ Sk1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.1, ?_⟩
        have hle := loopFree_edgeFinset_card_le σ'
        rw [excess, hsp.2]
        rw [excess] at hexk
        omega
      let candB : Finset (Fin 11) :=
        Finset.univ.filter fun b => b ≠ h₁.2 ∧ (σ.1 (h₁.1, b)).1 = (σ.1 h₁).1
      have hcandB : candB.Nonempty := by
        obtain ⟨h₂, h2f, h2ne, h2eq⟩ := (Finset.mem_filter.mp hh₁).2
        refine ⟨h₂.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · exact fun hb => h2ne (Prod.ext h2f hb)
        · have hp : (h₁.1, h₂.2) = h₂ := Prod.ext h2f.symm rfl
          rw [hp]; exact h2eq
      (⟨σ', hσ'⟩, h₁, candB.min' hcandB, (σ.1 h₁).2)
  have hinj : Function.Injective fwd := by
    rintro ⟨⟨σ1, hσ1⟩, ⟨h1, hh1⟩, ⟨x1, hx1⟩⟩ ⟨⟨σ2, hσ2⟩, ⟨h2, hh2⟩, ⟨x2, hx2⟩⟩ heq
    have hh_eq : h1 = h2 := congrArg (fun p => p.2.1) heq
    subst hh_eq
    have hb_eq : (fwd ⟨⟨σ1, hσ1⟩, ⟨h1, hh1⟩, ⟨x1, hx1⟩⟩).2.2.1 =
        (fwd ⟨⟨σ2, hσ2⟩, ⟨h1, hh2⟩, ⟨x2, hx2⟩⟩).2.2.1 := by
      exact congrArg (fun p => p.2.2.1) heq
    have hc_eq : (σ1.1 h1).2 = (σ2.1 h1).2 := congrArg (fun p => p.2.2.2) heq
    have hσ'_eq : switchPairing σ1 h1 x1 = switchPairing σ2 h1 x2 := congrArg (fun p => p.1.1) heq
    have hx1_spec := Finset.mem_filter.mp hx1 |>.2
    have hx2_spec := Finset.mem_filter.mp hx2 |>.2
    have hx1a : x1 ≠ h1 := fun h => hx1_spec.2.1 (congrArg Prod.fst h)
    have hx1b : x1 ≠ σ1.1 h1 := fun h => hx1_spec.2.2.1 (congrArg Prod.fst h)
    have hx2a : x2 ≠ h1 := fun h => hx2_spec.2.1 (congrArg Prod.fst h)
    have hx2b : x2 ≠ σ2.1 h1 := fun h => hx2_spec.2.2.1 (congrArg Prod.fst h)
    have hx_eq : x1 = x2 := by
      have h1_val := congrArg (fun τ : Pairing (HalfEdge (2 * r) 11) => τ.1 h1) hσ'_eq
      rw [switchPairing_h1 σ1 hx1a hx1b, switchPairing_h1 σ2 hx2a hx2b] at h1_val
      exact h1_val
    subst hx_eq
    let b := (fwd ⟨⟨σ1, hσ1⟩, ⟨h1, hh1⟩, ⟨x1, hx1⟩⟩).2.2.1
    have hb1 : b ≠ h1.2 ∧ (σ1.1 (h1.1, b)).1 = (σ1.1 h1).1 := by
      let candB1 : Finset (Fin 11) :=
        Finset.univ.filter fun b => b ≠ h1.2 ∧ (σ1.1 (h1.1, b)).1 = (σ1.1 h1).1
      have hcandB1 : candB1.Nonempty := by
        obtain ⟨h₂, h2_fst, h2_ne, h2_pfst⟩ := (Finset.mem_filter.mp hh1).2
        refine ⟨h₂.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · exact fun h => h2_ne (Prod.ext h2_fst h)
        · rw [show (h1.1, h₂.2) = h₂ from Prod.ext h2_fst.symm rfl]; exact h2_pfst
      exact (Finset.mem_filter.mp (Finset.min'_mem candB1 hcandB1)).2
    have hb2 : b ≠ h1.2 ∧ (σ2.1 (h1.1, b)).1 = (σ2.1 h1).1 := by
      let candB2 : Finset (Fin 11) :=
        Finset.univ.filter fun b => b ≠ h1.2 ∧ (σ2.1 (h1.1, b)).1 = (σ2.1 h1).1
      have hcandB2 : candB2.Nonempty := by
        obtain ⟨h₂, h2_fst, h2_ne, h2_pfst⟩ := (Finset.mem_filter.mp hh2).2
        refine ⟨h₂.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
        · exact fun h => h2_ne (Prod.ext h2_fst h)
        · rw [show (h1.1, h₂.2) = h₂ from Prod.ext h2_fst.symm rfl]; exact h2_pfst
      have hb2' : (fwd ⟨⟨σ2, hσ2⟩, ⟨h1, hh2⟩, ⟨x1, hx2⟩⟩).2.2.1 ≠ h1.2 ∧
          (σ2.1 (h1.1, (fwd ⟨⟨σ2, hσ2⟩, ⟨h1, hh2⟩, ⟨x1, hx2⟩⟩).2.2.1)).1 = (σ2.1 h1).1 :=
        (Finset.mem_filter.mp (Finset.min'_mem candB2 hcandB2)).2
      change (fwd ⟨⟨σ1, hσ1⟩, ⟨h1, hh1⟩, ⟨x1, hx1⟩⟩).2.2.1 ≠ h1.2 ∧
          (σ2.1 (h1.1, (fwd ⟨⟨σ1, hσ1⟩, ⟨h1, hh1⟩, ⟨x1, hx1⟩⟩).2.2.1)).1 = (σ2.1 h1).1
      rw [hb_eq]
      exact hb2'
    have hlf1 : IsLoopFree σ1 := (Finset.mem_filter.mp hσ1).2.1
    have hlf2 : IsLoopFree σ2 := (Finset.mem_filter.mp hσ2).2.1
    have h2_other1 : (switchPairing σ1 h1 x1).1 (h1.1, b) = σ1.1 (h1.1, b) := by
      apply switchPairing_other σ1 hx1a hx1b
      · exact fun h => by have hf := congrArg Prod.snd h; exact hb1.1 hf
      · exact fun h => by have hf := congrArg Prod.fst h; exact (hlf1 h1).symm hf
      · exact fun h => by have hf := congrArg Prod.fst h; exact hx1_spec.2.1 hf.symm
      · exact fun h => by have hf := congrArg Prod.fst h; exact hx1_spec.2.2.2.2.2.1 hf.symm
    have h2_other2 : (switchPairing σ2 h1 x1).1 (h1.1, b) = σ2.1 (h1.1, b) := by
      apply switchPairing_other σ2 hx2a hx2b
      · exact fun h => by have hf := congrArg Prod.snd h; exact hb2.1 hf
      · exact fun h => by have hf := congrArg Prod.fst h; exact (hlf2 h1).symm hf
      · exact fun h => by have hf := congrArg Prod.fst h; exact hx2_spec.2.1 hf.symm
      · exact fun h => by have hf := congrArg Prod.fst h; exact hx2_spec.2.2.2.2.2.1 hf.symm
    have hv_eq : (σ1.1 h1).1 = (σ2.1 h1).1 := by
      rw [← hb1.2, ← hb2.2, ← h2_other1, ← h2_other2, hσ'_eq]
    have hy_eq : σ1.1 h1 = σ2.1 h1 := Prod.ext hv_eq hc_eq
    have hσ_eq : σ1 = σ2 := by
      have h1' := congrArg (conjPairing (Equiv.swap (σ1.1 h1) x1)) hσ'_eq
      unfold switchPairing at h1'
      rw [hy_eq] at h1'
      simpa [conjPairing_swap_self, hy_eq] using h1'
    subst hσ_eq
    rfl
  have hcard_le := Fintype.card_le_of_injective fwd hinj
  have hdom_ge : Sk.card * (2 * k) * (11 * r) ≤ Fintype.card Dom := by
    simp only [Dom, Fintype.card_sigma]
    calc Sk.card * (2 * k) * (11 * r)
        = ∑ _σ : ↥Sk, (2 * k) * (11 * r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe]; ring
      _ ≤ ∑ σ : ↥Sk, ∑ _h₁ : ↥(multiHE σ.1), (11 * r) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hσ' := (Finset.mem_filter.mp σ.2).2
            have hm := (loopFree_excess_bounds σ.1 hσ'.1).2.1
            rw [hσ'.2] at hm
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
            exact Nat.mul_le_mul_right (11 * r) hm
      _ ≤ ∑ σ : ↥Sk, ∑ h₁ : ↥(multiHE σ.1), Fintype.card ↥(ValidX2 σ.1 h₁.1) := by
            refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun h₁ _ => ?_
            rw [Fintype.card_coe]
            exact hValid_card σ.1 σ.2 h₁.1
  have hcod : Fintype.card (↥Sk1 × HalfEdge (2 * r) 11 × Fin 11 × Fin 11) =
      Sk1.card * (22 * r * 11 * 11) := by
    simp only [Fintype.card_prod, Fintype.card_coe, HalfEdge, Fintype.card_fin]
    ring
  have hr_pos : 0 < r := by omega
  have hineq : Sk.card * (2 * k) * (11 * r) ≤ Sk1.card * (22 * r * 11 * 11) :=
    hdom_ge.trans (hcard_le.trans_eq hcod)
  have hmul1 : Sk.card * (2 * k) * (11 * r) = (22 * r) * (k * Sk.card) := by ring
  have hmul2 : Sk1.card * (22 * r * 11 * 11) = (22 * r) * (121 * Sk1.card) := by ring
  rw [hmul1, hmul2] at hineq
  exact Nat.le_of_mul_le_mul_left hineq (by omega)

lemma card_simple_ge (r : ℕ) (hr : 30000 ≤ r) :
    (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) ≤
      4 * Real.exp 127 *
        ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => IsSimple σ).card : ℝ) := by
  let S : ℕ → ℕ := fun k =>
    (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
      IsLoopFree σ ∧ excess r σ = k).card
  have hstep : ∀ k : ℕ, k ≤ 72900 → (S k : ℝ) ≤ (121 : ℝ) ^ k / (k.factorial : ℝ) * (S 0 : ℝ) := by
    intro k
    induction k with
    | zero => intro _; norm_num
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hst : ((k + 1 : ℕ) : ℝ) * (S (k + 1) : ℝ) ≤ 121 * (S k : ℝ) := by
        exact_mod_cast card_excess_step r hr (k + 1) (by omega) hk
      have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hdiv : (S (k + 1) : ℝ) ≤ 121 / (k + 1 : ℝ) * (S k : ℝ) := by
        have hhst : ((k : ℝ) + 1) * (S (k + 1) : ℝ) ≤ 121 * (S k : ℝ) := by
          simpa using hst
        rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
        linarith
      calc (S (k + 1) : ℝ)
          ≤ 121 / (k + 1 : ℝ) * (S k : ℝ) := hdiv
        _ ≤ 121 / (k + 1 : ℝ) * ((121 : ℝ) ^ k / (k.factorial : ℝ) * (S 0 : ℝ)) :=
            mul_le_mul_of_nonneg_left ih' (by positivity)
        _ = (121 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) * (S 0 : ℝ) := by
            rw [Nat.factorial_succ, pow_succ]
            push_cast
            field_simp [hk_pos.ne', (show (k.factorial : ℝ) ≠ 0 by positivity)]
  have hsum_le :
      ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
        IsLoopFree σ ∧ excess r σ ≤ 72900).card : ℝ) ≤ Real.exp 121 * (S 0 : ℝ) := by
    have hsplit :
        (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
          IsLoopFree σ ∧ excess r σ ≤ 72900).card =
        ∑ k ∈ Finset.range 72901, S k := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
          IsLoopFree σ ∧ excess r σ ≤ 72900)
        (t := Finset.range 72901)
        (f := fun σ => excess r σ)
        (fun σ hσ => Finset.mem_range.mpr (by
          have hle := (Finset.mem_filter.mp hσ).2.2
          dsimp only
          omega))
      rw [hfib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ 72900 := by have := Finset.mem_range.mp hk; omega
      rw [Finset.filter_filter]
      refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hk_le⟩, h.2⟩⟩
    rw [hsplit]
    push_cast
    calc ∑ k ∈ Finset.range 72901, (S k : ℝ)
        ≤ ∑ k ∈ Finset.range 72901, ((121 : ℝ) ^ k / (k.factorial : ℝ) * (S 0 : ℝ)) :=
            Finset.sum_le_sum fun k hk => hstep k (by have := Finset.mem_range.mp hk; omega)
      _ = (∑ k ∈ Finset.range 72901, (121 : ℝ) ^ k / (k.factorial : ℝ)) * (S 0 : ℝ) := by
            rw [← Finset.sum_mul]
      _ ≤ Real.exp 121 * (S 0 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 121) 72901) (Nat.cast_nonneg _)
  have hS0 : S 0 = (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => IsSimple σ).card := by
    dsimp only [S]
    refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
    exact ⟨fun ⟨hlf, hex⟩ => (isSimple_iff_excess_zero σ hlf).mpr hex,
      fun hs => ⟨hs.1, (isSimple_iff_excess_zero σ hs.1).mp hs⟩⟩
  have hlf := card_loopFree_ge r (by omega)
  have hmk := card_excess_le72900_ge r (by omega)
  rw [← hS0]
  have hexp_eq : Real.exp 6 * Real.exp 121 = Real.exp 127 := by
    rw [← Real.exp_add]; norm_num
  calc (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ)
      ≤ 2 * Real.exp 6 *
          ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => IsLoopFree σ).card : ℝ) := hlf
    _ ≤ 2 * Real.exp 6 * (2 * (Real.exp 121 * (S 0 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (hmk.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = 4 * Real.exp 127 * (S 0 : ℝ) := by
          rw [← hexp_eq]; ring

/-! ### Section 4: Vandermonde + Log-Concavity Connectivity Bound -/

private lemma choose_step_symm (r a b : ℕ) (hab : a + 1 ≤ b) (hbr : b ≤ r) :
    r.choose a * r.choose b ≤ r.choose (a + 1) * r.choose (b - 1) := by
  have hb1 : 1 ≤ b := by omega
  have h1 : r.choose (a + 1) * (a + 1) = r.choose a * (r - a) := by
    simpa [mul_comm] using Nat.choose_succ_right_eq r a
  have h2 : r.choose b * b = r.choose (b - 1) * (r - (b - 1)) := by
    have := Nat.choose_succ_right_eq r (b - 1)
    rw [show b - 1 + 1 = b by omega] at this
    simpa [mul_comm] using this
  have hfac : (r.choose a * r.choose b) * ((r - a) * b) =
      (r.choose (a + 1) * r.choose (b - 1)) * ((a + 1) * (r - (b - 1))) := by
    calc (r.choose a * r.choose b) * ((r - a) * b)
        = (r.choose a * (r - a)) * (r.choose b * b) := by ring
      _ = (r.choose (a + 1) * (a + 1)) * (r.choose (b - 1) * (r - (b - 1))) := by rw [h1, h2]
      _ = (r.choose (a + 1) * r.choose (b - 1)) * ((a + 1) * (r - (b - 1))) := by ring
  have hcmp : (a + 1) * (r - (b - 1)) ≤ (r - a) * b := by
    zify [show a ≤ r by omega, show b - 1 ≤ r by omega, hb1]
    nlinarith
  have hpos : 0 < (r - a) * b := by
    have h1' : 0 < r - a := by omega
    exact mul_pos h1' hb1
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [hfac]
  exact Nat.mul_le_mul_left _ hcmp

lemma choose_add_log_concave (r j : ℕ) :
    ∀ k a b : ℕ, a + b = 2 * j → a ≤ r → b ≤ r → (a ≤ j → j - a ≤ k) → (b ≤ j → j - b ≤ k) →
      r.choose a * r.choose b ≤ (r.choose j) ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro a b hab _ _ ha hb
    have haj : a = j := by omega
    have hbj : b = j := by omega
    subst haj; subst hbj
    ring_nf; rfl
  | succ k ih =>
    intro a b hab har hbr ha hb
    by_cases heq : a = j
    · have hbj : b = j := by omega
      subst heq; subst hbj
      ring_nf; rfl
    · by_cases hlt : a < j
      · have hab_lt : a + 1 ≤ b := by omega
        have hstep := choose_step_symm r a b hab_lt hbr
        have ih' := ih (a + 1) (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact hstep.trans ih'
      · have hblt : b < j := by omega
        have hba_lt : b + 1 ≤ a := by omega
        have hstep := choose_step_symm r b a hba_lt har
        have ih' := ih (a - 1) (b + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [mul_comm (r.choose a) (r.choose b)]
        exact hstep.trans (by rw [mul_comm]; exact ih')

lemma choose_two_mul_le (r j : ℕ) (hjr : j ≤ r) :
    (2 * r).choose (2 * j) ≤ (2 * r + 1) * (r.choose j) ^ 2 := by
  have hv := Nat.add_choose_eq r r (2 * j)
  rw [show r + r = 2 * r by ring] at hv
  rw [hv]
  calc ∑ p ∈ Finset.antidiagonal (2 * j), r.choose p.1 * r.choose p.2
      ≤ ∑ _p ∈ Finset.antidiagonal (2 * j), (r.choose j) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_sum : p.1 + p.2 = 2 * j := Finset.mem_antidiagonal.mp hp
        by_cases h1 : p.1 ≤ r
        · by_cases h2 : p.2 ≤ r
          · exact choose_add_log_concave r j (p.1 + p.2) p.1 p.2 hp_sum h1 h2
              (fun _ => by omega) (fun _ => by omega)
          · simp [Nat.choose_eq_zero_of_lt (by omega : r < p.2)]
        · simp [Nat.choose_eq_zero_of_lt (by omega : r < p.1)]
    _ = (Finset.antidiagonal (2 * j)).card * (r.choose j) ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * r + 1) * (r.choose j) ^ 2 := by
        rw [Finset.Nat.card_antidiagonal]
        exact Nat.mul_le_mul_right _ (by omega)

lemma choose_add_ge_mul (m₁ m₂ k₁ k₂ : ℕ) :
    m₁.choose k₁ * m₂.choose k₂ ≤ (m₁ + m₂).choose (k₁ + k₂) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => m₁.choose ij.1 * m₂.choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (Finset.mem_antidiagonal.mpr (rfl : (k₁, k₂).1 + (k₁, k₂).2 = k₁ + k₂))

lemma choose_mul_ge_pow (r j : ℕ) :
    ∀ a : ℕ, (r.choose j) ^ a ≤ (a * r).choose (a * j) := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact (Nat.mul_le_mul_right (r.choose j) ih).trans (choose_add_ge_mul (a * r) r (a * j) j)

lemma choose_ge_self (r j : ℕ) (hj1 : 1 ≤ j) (hjr : 2 * j ≤ r) :
    r ≤ r.choose j := by
  have hmono : ∀ k : ℕ, 2 * k + 1 ≤ r → r.choose k ≤ r.choose (k + 1) := by
    intro k hk
    have h := Nat.choose_succ_right_eq r k
    have hle : k + 1 ≤ r - k := by omega
    have hmul : r.choose k * (k + 1) ≤ r.choose k * (r - k) := Nat.mul_le_mul_left _ hle
    rw [← h] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hind : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ r → r ≤ r.choose k := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have ih' := ih (by omega) (by omega)
        exact ih'.trans (hmono k (by omega))
  exact hind j hj1 hjr

lemma card_pairing_closed_subset (r j : ℕ) (hjr : j ≤ r) (T : Finset (Fin (2 * r)))
    (hT : T.card = 2 * j) :
    (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
        ∀ h : HalfEdge (2 * r) 11, h.1 ∈ T → (σ.1 h).1 ∈ T).card *
      (22 * r).choose (22 * j) =
    Fintype.card (Pairing (HalfEdge (2 * r) 11)) * (11 * r).choose (11 * j) := by
  let H := HalfEdge (2 * r) 11
  let HT := Finset.univ.filter fun h : H => h.1 ∈ T
  let HTc := Finset.univ.filter fun h : H => h.1 ∉ T
  have hHT_card : Fintype.card ↥HT = 2 * (11 * j) := by
    have e : ↥HT ≃ (↥T × Fin 11) :=
      { toFun := fun h => (⟨h.1.1, (Finset.mem_filter.mp h.2).2⟩, h.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hT]
    ring
  have hHTc_card : Fintype.card ↥HTc = 2 * (11 * (r - j)) := by
    have e : ↥HTc ≃ (↥(Finset.univ \ T) × Fin 11) :=
      { toFun := fun h => (⟨h.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h.2).2⟩⟩, h.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp p.1.2).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (2 * r))) T
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hT] at hsdiff
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega
  have e : { σ : Pairing H // ∀ h : H, h.1 ∈ T → (σ.1 h).1 ∈ T } ≃
      (Pairing ↥HT × Pairing ↥HTc) :=
    { toFun := fun ⟨σ, hcl⟩ =>
        have hcl_c : ∀ h : H, h.1 ∉ T → (σ.1 h).1 ∉ T := by
          intro h hh hmem
          have h1 := hcl (σ.1 h) hmem
          rw [pairing_symm] at h1
          exact hh h1
        let σ1 : Pairing ↥HT :=
          { val :=
              { toFun := fun x => ⟨σ.1 x.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hcl x.1 (Finset.mem_filter.mp x.2).2⟩⟩
                invFun := fun x => ⟨σ.1 x.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hcl x.1 (Finset.mem_filter.mp x.2).2⟩⟩
                left_inv := fun x => Subtype.ext (pairing_symm σ x.1)
                right_inv := fun x => Subtype.ext (pairing_symm σ x.1) }
            property := fun x => ⟨Subtype.ext (pairing_symm σ x.1),
              fun h => pairing_ne σ x.1 (congrArg Subtype.val h)⟩ }
        let σ2 : Pairing ↥HTc :=
          { val :=
              { toFun := fun x => ⟨σ.1 x.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hcl_c x.1 (Finset.mem_filter.mp x.2).2⟩⟩
                invFun := fun x => ⟨σ.1 x.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hcl_c x.1 (Finset.mem_filter.mp x.2).2⟩⟩
                left_inv := fun x => Subtype.ext (pairing_symm σ x.1)
                right_inv := fun x => Subtype.ext (pairing_symm σ x.1) }
            property := fun x => ⟨Subtype.ext (pairing_symm σ x.1),
              fun h => pairing_ne σ x.1 (congrArg Subtype.val h)⟩ }
        (σ1, σ2)
      invFun := fun ⟨σ1, σ2⟩ =>
        let f : H → H := fun x =>
          if hx : x.1 ∈ T then (σ1.1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
          else (σ2.1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
        have hinv : ∀ x, f (f x) = x := by
          intro x
          dsimp only [f]
          by_cases hx : x.1 ∈ T
          · rw [dif_pos hx]
            have hmem : (σ1.1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).1.1 ∈ T :=
              (Finset.mem_filter.mp (σ1.1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
            rw [dif_pos hmem]
            exact congrArg Subtype.val (pairing_symm σ1 _)
          · rw [dif_neg hx]
            have hmem : (σ2.1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).1.1 ∉ T :=
              (Finset.mem_filter.mp (σ2.1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
            rw [dif_neg hmem]
            exact congrArg Subtype.val (pairing_symm σ2 _)
        have hne : ∀ x, f x ≠ x := by
          intro x
          dsimp only [f]
          by_cases hx : x.1 ∈ T
          · rw [dif_pos hx]
            exact fun h => pairing_ne σ1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
              (Subtype.ext h)
          · rw [dif_neg hx]
            exact fun h => pairing_ne σ2 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
              (Subtype.ext h)
        ⟨{ val := ⟨f, f, hinv, hinv⟩, property := fun x => ⟨hinv x, hne x⟩ },
          fun h hh => by
            show (f h).1 ∈ T
            dsimp only [f]
            rw [dif_pos hh]
            exact (Finset.mem_filter.mp (σ1.1 ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩).2).2⟩
      left_inv := fun ⟨σ, hcl⟩ => by
        apply Subtype.ext; apply Pairing.ext; intro x
        change (if hx : x.1 ∈ T then σ.1 x else σ.1 x) = σ.1 x
        split_ifs <;> rfl
      right_inv := fun ⟨σ1, σ2⟩ => by
        apply Prod.ext
        · exact Pairing.ext fun x => by
            have hx : x.1.1 ∈ T := (Finset.mem_filter.mp x.2).2
            apply Subtype.ext
            change (if h : x.1.1 ∈ T then (σ1.1 ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).1
              else (σ2.1 ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).1) = (σ1.1 x).1
            rw [dif_pos hx]
        · exact Pairing.ext fun x => by
            have hx : x.1.1 ∉ T := (Finset.mem_filter.mp x.2).2
            apply Subtype.ext
            change (if h : x.1.1 ∈ T then (σ1.1 ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).1
              else (σ2.1 ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).1) = (σ2.1 x).1
            rw [dif_neg hx] }
  have hsub : (Finset.univ.filter fun σ : Pairing H =>
      ∀ h : H, h.1 ∈ T → (σ.1 h).1 ∈ T).card =
      Fintype.card (Pairing ↥HT) * Fintype.card (Pairing ↥HTc) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod]
  have hcardH : Fintype.card H = 2 * (11 * r) := by
    simp [H, HalfEdge, Fintype.card_prod, Fintype.card_fin]; ring
  have hm0 := card_pairing_mul (11 * r) hcardH
  have hm1 := card_pairing_mul (11 * j) hHT_card
  have hm2 := card_pairing_mul (11 * (r - j)) hHTc_card
  have hpow : (2 ^ (11 * j) * (11 * j).factorial) *
      (2 ^ (11 * (r - j)) * (11 * (r - j)).factorial) * (11 * r).choose (11 * j) =
      (2 ^ (11 * r) * (11 * r).factorial) := by
    have hch := Nat.add_choose_mul_factorial_mul_factorial (11 * (r - j)) (11 * j)
    have hsum1 : 11 * (r - j) + 11 * j = 11 * r := by omega
    rw [hsum1] at hch
    calc (2 ^ (11 * j) * (11 * j).factorial) *
          (2 ^ (11 * (r - j)) * (11 * (r - j)).factorial) * (11 * r).choose (11 * j)
        = (2 ^ (11 * j) * 2 ^ (11 * (r - j))) *
            ((11 * r).choose (11 * j) * (11 * (r - j)).factorial * (11 * j).factorial) := by ring
      _ = 2 ^ (11 * r) * (11 * r).factorial := by
            rw [hch, ← pow_add, show 11 * j + 11 * (r - j) = 11 * r by omega]
  have hch22 := Nat.add_choose_mul_factorial_mul_factorial (22 * (r - j)) (22 * j)
  have hsum2 : 22 * (r - j) + 22 * j = 22 * r := by omega
  rw [hsum2] at hch22
  have hpos : 0 < 2 ^ (11 * r) * (11 * r).factorial := by positivity
  rw [hsub]
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc Fintype.card (Pairing ↥HT) * Fintype.card (Pairing ↥HTc) *
          (22 * r).choose (22 * j) * (2 ^ (11 * r) * (11 * r).factorial)
      = Fintype.card (Pairing ↥HT) * Fintype.card (Pairing ↥HTc) * (22 * r).choose (22 * j) *
          ((2 ^ (11 * j) * (11 * j).factorial) *
            (2 ^ (11 * (r - j)) * (11 * (r - j)).factorial) * (11 * r).choose (11 * j)) := by
          rw [hpow]
    _ = (Fintype.card (Pairing ↥HT) * (2 ^ (11 * j) * (11 * j).factorial)) *
          (Fintype.card (Pairing ↥HTc) * (2 ^ (11 * (r - j)) * (11 * (r - j)).factorial)) *
          (22 * r).choose (22 * j) * (11 * r).choose (11 * j) := by ring
    _ = (2 * (11 * j)).factorial * (2 * (11 * (r - j))).factorial *
          (22 * r).choose (22 * j) * (11 * r).choose (11 * j) := by
          rw [hm1, hm2]
    _ = ((22 * r).choose (22 * j) * (22 * (r - j)).factorial * (22 * j).factorial) *
          (11 * r).choose (11 * j) := by
          rw [show 2 * (11 * j) = 22 * j by ring, show 2 * (11 * (r - j)) = 22 * (r - j) by ring]
          ring
    _ = (22 * r).factorial * (11 * r).choose (11 * j) := by rw [hch22]
    _ = (Fintype.card (Pairing H) * (2 ^ (11 * r) * (11 * r).factorial)) *
          (11 * r).choose (11 * j) := by rw [show 2 * (11 * r) = 22 * r by ring] at hm0; rw [hm0]
    _ = Fintype.card (Pairing H) * (11 * r).choose (11 * j) * (2 ^ (11 * r) * (11 * r).factorial) := by
          ring

lemma disconnected_has_closed_even_subset (r : ℕ) (hr : 1 ≤ r)
    (σ : Pairing (HalfEdge (2 * r) 11)) (hs : IsSimple σ) (hdisc : ¬ (toGraph σ).Connected) :
    ∃ T : Finset (Fin (2 * r)), (∃ j : ℕ, 1 ≤ j ∧ 2 * j ≤ r ∧ T.card = 2 * j) ∧
      ∀ h : HalfEdge (2 * r) 11, h.1 ∈ T → (σ.1 h).1 ∈ T := by
  classical
  have hne : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  have hnot_pre : ¬ (toGraph σ).Preconnected := fun h => hdisc ⟨h⟩
  rw [SimpleGraph.Preconnected] at hnot_pre
  push Not at hnot_pre
  rcases hnot_pre with ⟨u, v, huv⟩
  let S := Finset.univ.filter fun w : Fin (2 * r) => (toGraph σ).Reachable u w
  have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
  have hv : v ∉ S := fun h => huv (Finset.mem_filter.mp h).2
  have hS_closed : ∀ h : HalfEdge (2 * r) 11, h.1 ∈ S → (σ.1 h).1 ∈ S := by
    intro h hh
    have hh_reach := (Finset.mem_filter.mp hh).2
    have hadj : (toGraph σ).Adj h.1 (σ.1 h).1 := by
      rw [adj_toGraph_iff]
      exact ⟨(hs.1 h).symm, h.2, by rw [show (h.1, h.2) = h from Prod.mk.eta]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_reach.trans hadj.reachable⟩
  let HS := Finset.univ.filter fun h : HalfEdge (2 * r) 11 => h.1 ∈ S
  have hHS_card : HS.card = 11 * S.card := by
    have e : ↥HS ≃ (↥S × Fin 11) :=
      { toFun := fun h => (⟨h.1.1, (Finset.mem_filter.mp h.2).2⟩, h.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, mul_comm]
  obtain ⟨k, hk⟩ := card_even_of_closed σ HS.card HS rfl fun h hh => by
    simp only [HS, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact hS_closed h hh
  have hS_even : ∃ m : ℕ, S.card = 2 * m := by
    rw [hHS_card] at hk
    have h2 : 2 ∣ 11 * S.card := ⟨k, hk⟩
    rcases (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 2 11) h2) with ⟨m, hm⟩
    exact ⟨m, hm⟩
  rcases hS_even with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    have := Finset.card_pos.mpr ⟨u, hu⟩
    omega
  let Sc := Finset.univ \ S
  have hSc_card : Sc.card + S.card = 2 * r := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (2 * r))) S
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hv_Sc : v ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
  by_cases hmr : 2 * m ≤ r
  · exact ⟨S, ⟨m, hm_pos, hmr, hm⟩, hS_closed⟩
  · have hSc_even : Sc.card = 2 * (r - m) := by omega
    have hSc_pos : 1 ≤ r - m := by
      have := Finset.card_pos.mpr ⟨v, hv_Sc⟩
      omega
    have hSc_closed : ∀ h : HalfEdge (2 * r) 11, h.1 ∈ Sc → (σ.1 h).1 ∈ Sc := by
      intro h hh
      have hh' := (Finset.mem_sdiff.mp hh).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => hh' ?_⟩
      have h1 := hS_closed (σ.1 h) hmem
      rwa [pairing_symm] at h1
    exact ⟨Sc, ⟨r - m, hSc_pos, by omega, hSc_even⟩, hSc_closed⟩

open Classical in
lemma card_simple_disconnected_le (r : ℕ) (hr : 4 ≤ r) :
    ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
        IsSimple σ ∧ ¬ (toGraph σ).Connected).card : ℝ) ≤
      (3 : ℝ) / (r : ℝ) ^ 7 * (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) := by
  classical
  let Bad := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
    IsSimple σ ∧ ¬ (toGraph σ).Connected
  let Term (j : ℕ) := (Finset.univ.filter fun T : Finset (Fin (2 * r)) => T.card = 2 * j).biUnion
    fun T => Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
      ∀ h : HalfEdge (2 * r) 11, h.1 ∈ T → (σ.1 h).1 ∈ T
  have hsub : Bad ⊆ (Finset.Icc 1 (r / 2)).biUnion Term := by
    intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    obtain ⟨T, ⟨j, hj1, hjr, hT⟩, hcl⟩ := disconnected_has_closed_even_subset r (by omega) σ hσ'.1 hσ'.2
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
  have hTerm_bound : ∀ j ∈ Finset.Icc 1 (r / 2),
      ((Term j).card : ℝ) ≤
        ((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ^ 9 * (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) := by
    intro j hj
    obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
    have hjr' : 2 * j ≤ r := by omega
    have hjr_le : j ≤ r := by omega
    have hT_count : (Finset.univ.filter fun T : Finset (Fin (2 * r)) => T.card = 2 * j).card =
        (2 * r).choose (2 * j) := by
      have heq : (Finset.univ.filter fun T : Finset (Fin (2 * r)) => T.card = 2 * j) =
          Finset.powersetCard (2 * j) (Finset.univ : Finset (Fin (2 * r))) := by
        ext T; simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hbi := Finset.card_biUnion_le
      (s := Finset.univ.filter fun T : Finset (Fin (2 * r)) => T.card = 2 * j)
      (t := fun T => Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
        ∀ h : HalfEdge (2 * r) 11, h.1 ∈ T → (σ.1 h).1 ∈ T)
    have hsingle : ∀ T : Finset (Fin (2 * r)), T.card = 2 * j →
        ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
          ∀ h : HalfEdge (2 * r) 11, h.1 ∈ T → (σ.1 h).1 ∈ T).card : ℝ) =
        ((11 * r).choose (11 * j) : ℝ) / ((22 * r).choose (22 * j) : ℝ) *
          (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) := by
      intro T hT
      have hpos_ch : (0 : ℝ) < ((22 * r).choose (22 * j) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : 22 * j ≤ 22 * r)
      have heq_r : ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
            ∀ h : HalfEdge (2 * r) 11, h.1 ∈ T → (σ.1 h).1 ∈ T).card : ℝ) *
          ((22 * r).choose (22 * j) : ℝ) =
          (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) * ((11 * r).choose (11 * j) : ℝ) := by
        exact_mod_cast card_pairing_closed_subset r j hjr_le T hT
      field_simp [hpos_ch.ne']
      linarith
    have hsum_eq : (∑ T ∈ Finset.univ.filter fun T : Finset (Fin (2 * r)) => T.card = 2 * j,
        ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
          ∀ h : HalfEdge (2 * r) 11, h.1 ∈ T → (σ.1 h).1 ∈ T).card : ℝ)) =
        ((2 * r).choose (2 * j) : ℝ) *
          (((11 * r).choose (11 * j) : ℝ) / ((22 * r).choose (22 * j) : ℝ)) *
          (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) := by
      calc _ = ∑ _T ∈ Finset.univ.filter (fun T : Finset (Fin (2 * r)) => T.card = 2 * j),
            (((11 * r).choose (11 * j) : ℝ) / ((22 * r).choose (22 * j) : ℝ) *
              (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ)) := by
            refine Finset.sum_congr rfl fun T hT => hsingle T (Finset.mem_filter.mp hT).2
        _ = _ := by
            rw [Finset.sum_const, hT_count, nsmul_eq_mul]; ring
    have hbi_r : ((Term j).card : ℝ) ≤
        ((2 * r).choose (2 * j) : ℝ) *
          (((11 * r).choose (11 * j) : ℝ) / ((22 * r).choose (22 * j) : ℝ)) *
          (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) := by
      rw [← hsum_eq]
      exact_mod_cast hbi
    have h22_ge : ((11 * r).choose (11 * j)) ^ 2 ≤ (22 * r).choose (22 * j) := by
      simpa [pow_two, show 11 * r + 11 * r = 22 * r by ring, show 11 * j + 11 * j = 22 * j by ring]
        using choose_add_ge_mul (11 * r) (11 * r) (11 * j) (11 * j)
    have h11_ge : (r.choose j) ^ 11 ≤ (11 * r).choose (11 * j) := choose_mul_ge_pow r j 11
    have hr_le_ch : r ≤ r.choose j := choose_ge_self r j hj1 hjr'
    have h2r_le : (2 * r).choose (2 * j) ≤ (2 * r + 1) * (r.choose j) ^ 2 :=
      choose_two_mul_le r j hjr_le
    have hch_pos : (0 : ℝ) < (r.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjr_le
    have h11_pos : (0 : ℝ) < ((11 * r).choose (11 * j) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 11 * j ≤ 11 * r)
    have h22_pos : (0 : ℝ) < ((22 * r).choose (22 * j) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 22 * j ≤ 22 * r)
    have hratio : ((2 * r).choose (2 * j) : ℝ) *
        (((11 * r).choose (11 * j) : ℝ) / ((22 * r).choose (22 * j) : ℝ)) ≤
        ((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ^ 9 := by
      have h22_r : ((11 * r).choose (11 * j) : ℝ) ^ 2 ≤ ((22 * r).choose (22 * j) : ℝ) := by
        exact_mod_cast h22_ge
      have h11_r : (r.choose j : ℝ) ^ 11 ≤ ((11 * r).choose (11 * j) : ℝ) := by
        exact_mod_cast h11_ge
      have hr_r : (r : ℝ) ≤ (r.choose j : ℝ) := by exact_mod_cast hr_le_ch
      have h2r_r : ((2 * r).choose (2 * j) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) * (r.choose j : ℝ) ^ 2 := by
        exact_mod_cast h2r_le
      have hdiv1 : ((11 * r).choose (11 * j) : ℝ) / ((22 * r).choose (22 * j) : ℝ) ≤
          1 / ((11 * r).choose (11 * j) : ℝ) := by
        rw [div_le_div_iff₀ h22_pos h11_pos]
        nlinarith
      have hdiv2 : (1 : ℝ) / ((11 * r).choose (11 * j) : ℝ) ≤ 1 / (r.choose j : ℝ) ^ 11 :=
        one_div_le_one_div_of_le (by positivity) h11_r
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      calc ((2 * r).choose (2 * j) : ℝ) *
            (((11 * r).choose (11 * j) : ℝ) / ((22 * r).choose (22 * j) : ℝ))
          ≤ (((2 * r + 1 : ℕ) : ℝ) * (r.choose j : ℝ) ^ 2) * (1 / (r.choose j : ℝ) ^ 11) := by
            exact mul_le_mul h2r_r (hdiv1.trans hdiv2) (by positivity) (by positivity)
        _ = ((2 * r + 1 : ℕ) : ℝ) / (r.choose j : ℝ) ^ 9 := by
            field_simp [hch_pos.ne']
        _ ≤ ((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ^ 9 := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ hr_pos.le hr_r 9)
    exact hbi_r.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))
  have hBad_card : (Bad.card : ℝ) ≤
      ((Finset.Icc 1 (r / 2)).card : ℝ) *
        (((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ^ 9 * (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ)) := by
    have h1 : Bad.card ≤ ((Finset.Icc 1 (r / 2)).biUnion Term).card := Finset.card_le_card hsub
    have h2 : ((Finset.Icc 1 (r / 2)).biUnion Term).card ≤
        ∑ j ∈ Finset.Icc 1 (r / 2), (Term j).card := Finset.card_biUnion_le
    have h12 : (Bad.card : ℝ) ≤ ∑ j ∈ Finset.Icc 1 (r / 2), ((Term j).card : ℝ) := by
      exact_mod_cast h1.trans h2
    calc (Bad.card : ℝ)
        ≤ ∑ j ∈ Finset.Icc 1 (r / 2), ((Term j).card : ℝ) := h12
      _ ≤ ∑ _j ∈ Finset.Icc 1 (r / 2),
            (((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ^ 9 *
              (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ)) :=
          Finset.sum_le_sum hTerm_bound
      _ = ((Finset.Icc 1 (r / 2)).card : ℝ) *
            (((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ^ 9 *
              (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hIcc : ((Finset.Icc 1 (r / 2)).card : ℝ) ≤ (r : ℝ) / 2 := by
    have h1 : (Finset.Icc 1 (r / 2)).card = r / 2 := by simp
    rw [h1]
    have h2 : 2 * (r / 2) ≤ r := by omega
    have h2_r : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hcoeff : ((Finset.Icc 1 (r / 2)).card : ℝ) * (((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ^ 9) ≤
      3 / (r : ℝ) ^ 7 := by
    have hnum : (r : ℝ) / 2 * (2 * (r : ℝ) + 1) ≤ 3 * (r : ℝ) ^ 2 := by
      have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    calc ((Finset.Icc 1 (r / 2)).card : ℝ) * (((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ^ 9)
        ≤ ((r : ℝ) / 2) * ((2 * (r : ℝ) + 1) / (r : ℝ) ^ 9) := by
            push_cast
            exact mul_le_mul_of_nonneg_right hIcc (by positivity)
      _ = ((r : ℝ) / 2 * (2 * (r : ℝ) + 1)) / (r : ℝ) ^ 9 := by ring
      _ ≤ (3 * (r : ℝ) ^ 2) / (r : ℝ) ^ 9 :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ = 3 / (r : ℝ) ^ 7 := by field_simp [hr_pos.ne']
  calc (Bad.card : ℝ)
      ≤ (((Finset.Icc 1 (r / 2)).card : ℝ) * (((2 * r + 1 : ℕ) : ℝ) / (r : ℝ) ^ 9)) *
          (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) := by
          linarith [hBad_card]
    _ ≤ 3 / (r : ℝ) ^ 7 * (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)

open Classical in
lemma card_simple_connected_ge (r : ℕ) (hr : 10 ^ 9 ≤ r) :
    (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) ≤
      8 * Real.exp 127 *
        ((Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
          IsSimple σ ∧ (toGraph σ).Connected).card : ℝ) := by
  let S := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) => IsSimple σ
  let SC := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
    IsSimple σ ∧ (toGraph σ).Connected
  let SD := Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
    IsSimple σ ∧ ¬ (toGraph σ).Connected
  have hpart : S.card = SC.card + SD.card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (p := fun σ => (toGraph σ).Connected) (s := S)
    have h1 : S.filter (fun σ => (toGraph σ).Connected) = SC := by
      ext σ; simp [S, SC, Finset.mem_filter]
    have h2 : S.filter (fun σ => ¬ (toGraph σ).Connected) = SD := by
      ext σ; simp [S, SD, Finset.mem_filter]
    rw [h1, h2] at hsplit
    exact hsplit.symm
  have hS := card_simple_ge r (by omega)
  have hSD := card_simple_disconnected_le r (by omega)
  have hexp127 : Real.exp 127 < (3 : ℝ) ^ 127 := by
    calc Real.exp 127 = (Real.exp 1) ^ 127 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 127 := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by decide)
  have hr7 : (24 : ℝ) * Real.exp 127 ≤ (r : ℝ) ^ 7 := by
    have hnat : 24 * 3 ^ 127 ≤ (10 ^ 9) ^ 7 := by norm_num
    have hr_le : (10 ^ 9 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc (24 : ℝ) * Real.exp 127
        ≤ 24 * (3 : ℝ) ^ 127 := by linarith
      _ ≤ ((10 ^ 9 : ℝ)) ^ 7 := by exact_mod_cast hnat
      _ ≤ (r : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hr_le 7
  have hSD_le : (SD.card : ℝ) ≤ (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) / (8 * Real.exp 127) := by
    have hdiv : (3 : ℝ) / (r : ℝ) ^ 7 ≤ 1 / (8 * Real.exp 127) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc (SD.card : ℝ)
        ≤ 3 / (r : ℝ) ^ 7 * (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) := hSD
      _ ≤ 1 / (8 * Real.exp 127) * (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
      _ = _ := by ring
  have hpart_r : (S.card : ℝ) = (SC.card : ℝ) + (SD.card : ℝ) := by exact_mod_cast hpart
  have hinv_le : (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) / (4 * Real.exp 127) ≤ (S.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hS]
  have hSC_ge : (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) / (8 * Real.exp 127) ≤ (SC.card : ℝ) := by
    have htwo : (Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) / (4 * Real.exp 127) =
        2 * ((Fintype.card (Pairing (HalfEdge (2 * r) 11)) : ℝ) / (8 * Real.exp 127)) := by ring
    linarith [htwo, hpart_r, hSD_le, hinv_le]
  rw [div_le_iff₀ (by positivity)] at hSC_ge
  linarith

/-! ### Section 5: Multinomial Generating-Function First Moment Bound -/

def validC5Seq (E : ℕ) (a : Fin 5 → ℕ) : Finset (Fin E → Fin 5 × Fin 5) :=
  Finset.univ.filter fun s =>
    (∀ t : Fin E, C5Loop (s t).1 (s t).2) ∧
    ∀ i : Fin 5, (Finset.univ.filter fun tb : Fin E × Bool =>
      (if tb.2 then (s tb.1).2 else (s tb.1).1) = i).card = 11 * a i

private lemma card_fiber_bijections {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (cα : α → Fin 5) (cβ : β → Fin 5)
    (hfib : ∀ i : Fin 5, (Finset.univ.filter fun x => cα x = i).card =
      (Finset.univ.filter fun y => cβ y = i).card) :
    (Finset.univ.filter fun g : α ≃ β => ∀ x, cβ (g x) = cα x).card =
      ∏ i : Fin 5, ((Finset.univ.filter fun x => cα x = i).card).factorial := by
  let S := { g : α ≃ β // ∀ x, cβ (g x) = cα x }
  let P := Π i : Fin 5,
    { x : α // cα x = i } ≃ { y : β // cβ y = i }
  have e : S ≃ P :=
    { toFun := fun ⟨g, hg⟩ i =>
        { toFun := fun ⟨x, hx⟩ => ⟨g x, (hg x).trans hx⟩
          invFun := fun ⟨y, hy⟩ => ⟨g.symm y, by
            have := hg (g.symm y)
            rw [Equiv.apply_symm_apply] at this
            exact this.symm.trans hy⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (g.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (g.apply_symm_apply y) }
      invFun := fun gs =>
        let f : α → β := fun x => (gs (cα x) ⟨x, rfl⟩).1
        let finv : β → α := fun y => ((gs (cβ y)).symm ⟨y, rfl⟩).1
        have hleft : ∀ x, finv (f x) = x := by
          intro x
          have hmem : cβ (f x) = cα x := (gs (cα x) ⟨x, rfl⟩).2
          have hinv_eq : ∀ i j (h : i = j) (y : { y : β // cβ y = i }),
              ((gs j).symm ⟨y.1, h ▸ y.2⟩).1 = ((gs i).symm y).1 := by
            rintro i _ rfl ⟨_, _⟩; rfl
          dsimp only [finv]
          rw [hinv_eq (cα x) (cβ (f x)) hmem.symm (gs (cα x) ⟨x, rfl⟩)]
          exact congrArg Subtype.val ((gs (cα x)).left_inv ⟨x, rfl⟩)
        have hright : ∀ y, f (finv y) = y := by
          intro y
          have hmem : cα (finv y) = cβ y := ((gs (cβ y)).symm ⟨y, rfl⟩).2
          have hfwd_eq : ∀ i j (h : i = j) (x : { x : α // cα x = i }),
              (gs j ⟨x.1, h ▸ x.2⟩).1 = (gs i x).1 := by
            rintro i _ rfl ⟨_, _⟩; rfl
          dsimp only [f]
          rw [hfwd_eq (cβ y) (cα (finv y)) hmem.symm ((gs (cβ y)).symm ⟨y, rfl⟩)]
          exact congrArg Subtype.val ((gs (cβ y)).right_inv ⟨y, rfl⟩)
        ⟨⟨f, finv, hleft, hright⟩, fun x => (gs (cα x) ⟨x, rfl⟩).2⟩
      left_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext; ext x; rfl
      right_inv := fun gs => by
        funext i
        ext ⟨x, hx⟩
        subst hx
        rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hcard_i : Fintype.card { x : α // cα x = i } = Fintype.card { y : β // cβ y = i } := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hfib i]
  obtain ⟨ei⟩ := Fintype.card_eq.mp hcard_i
  rw [Fintype.card_equiv ei, Fintype.card_subtype]

lemma card_bad_pairings_mul_multinomial (r : ℕ) (f : Fin (2 * r) → Fin 5) :
    let a : Fin 5 → ℕ := fun i => (Finset.univ.filter fun v => f v = i).card
    (Finset.univ.filter fun σ : Pairing (HalfEdge (2 * r) 11) =>
        ∀ h : HalfEdge (2 * r) 11, C5Loop (f h.1) (f (σ.1 h).1)).card *
      Nat.multinomial Finset.univ (fun i => 11 * a i) =
    Fintype.card (Pairing (HalfEdge (2 * r) 11)) * (validC5Seq (11 * r) a).card := by
  intro a
  let E := 11 * r
  let H := HalfEdge (2 * r) 11
  have hcardH : Fintype.card H = 2 * E := by
    simp [H, HalfEdge, Fintype.card_prod, Fintype.card_fin, E]; ring
  let P : Pairing H → Prop := fun σ => ∀ h : H, C5Loop (f h.1) (f (σ.1 h).1)
  have hmul_filt := card_filter_pairing_mul E hcardH P
  have hmul_tot := card_pairing_mul E hcardH
  have hsum_a : ∑ i : Fin 5, a i = 2 * r := by
    rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := f) (fun _ _ => Finset.mem_univ _)]
    simp [Fintype.card_fin]
  have hsum_11a : ∑ i : Fin 5, 11 * a i = 2 * E := by
    rw [← Finset.mul_sum, hsum_a]; ring
  have hcβ : ∀ i : Fin 5, (Finset.univ.filter fun h : H => f h.1 = i).card = 11 * a i := by
    intro i
    let Vi := Finset.univ.filter fun v : Fin (2 * r) => f v = i
    have e : ↥(Finset.univ.filter fun h : H => f h.1 = i) ≃ (↥Vi × Fin 11) :=
      { toFun := fun h => (⟨h.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp h.2).2⟩⟩, h.1.2)
        invFun := fun p => ⟨(p.1.1, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp p.1.2).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_fin, mul_comm]
  have hfib_g :
      (Finset.univ.filter fun g : Fin E × Bool ≃ H => P (equivToPairing g)).card =
      (validC5Seq E a).card * ∏ i : Fin 5, (11 * a i).factorial := by
    let S := Finset.univ.filter fun g : Fin E × Bool ≃ H => P (equivToPairing g)
    let toSeq : (Fin E × Bool ≃ H) → (Fin E → Fin 5 × Fin 5) :=
      fun g t => (f (g (t, false)).1, f (g (t, true)).1)
    have hmap : ∀ g ∈ S, toSeq g ∈ validC5Seq E a := by
      intro g hg
      have hP : P (equivToPairing g) := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro t
        have := hP (g (t, false))
        rwa [equivToPairing_apply] at this
      · intro i
        rw [← hcβ i]
        have e_i : ↥(Finset.univ.filter fun tb : Fin E × Bool =>
            (if tb.2 then (toSeq g tb.1).2 else (toSeq g tb.1).1) = i) ≃
            ↥(Finset.univ.filter fun h : H => f h.1 = i) :=
          { toFun := fun tb => ⟨g tb.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have htb := (Finset.mem_filter.mp tb.2).2
              have hfst : tb.1 = (tb.1.1, tb.1.2) := Prod.mk.eta.symm
              rw [hfst] at htb ⊢
              cases hb : tb.1.2 <;> simp [hb, toSeq] at htb <;> simpa [hb] using htb⟩⟩
            invFun := fun h => ⟨g.symm h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hh := (Finset.mem_filter.mp h.2).2
              cases hb : (g.symm h.1).2 with
              | false =>
                have hgf : g ((g.symm h.1).1, false) = h.1 := by
                  rw [← hb]; exact Equiv.apply_symm_apply g h.1
                simp [toSeq, hgf, hh]
              | true =>
                have hgt : g ((g.symm h.1).1, true) = h.1 := by
                  rw [← hb]; exact Equiv.apply_symm_apply g h.1
                simp [toSeq, hgt, hh]⟩⟩
            left_inv := fun tb => Subtype.ext (g.symm_apply_apply tb.1)
            right_inv := fun h => Subtype.ext (g.apply_symm_apply h.1) }
        rw [← Fintype.card_coe, Fintype.card_congr e_i, Fintype.card_coe]
    rw [Finset.card_eq_sum_card_fiberwise (f := toSeq) hmap]
    have hterm : ∀ s ∈ validC5Seq E a,
        (S.filter fun g => toSeq g = s).card = ∏ i : Fin 5, (11 * a i).factorial := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := (Finset.mem_filter.mp hs).2
      let cs : Fin E × Bool → Fin 5 := fun tb => if tb.2 then (s tb.1).2 else (s tb.1).1
      have hfilt : (S.filter fun g => toSeq g = s) =
          Finset.univ.filter fun g : Fin E × Bool ≃ H => ∀ tb, f (g tb).1 = cs tb := by
        ext g
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, rfl⟩ ⟨t, b⟩
          cases b <;> rfl
        · intro hcs
          have hto : toSeq g = s := by
            funext t
            exact Prod.ext (hcs (t, false)) (hcs (t, true))
          refine ⟨fun h => ?_, hto⟩
          have hp := hcs (g.symm h)
          have hq := hcs ((g.symm h).1, !(g.symm h).2)
          have hloop := hs1 (g.symm h).1
          have h1 : (equivToPairing g).1 h = g ((g.symm h).1, !(g.symm h).2) := rfl
          have h2 : g (g.symm h) = h := Equiv.apply_symm_apply g h
          rw [h1, hq]
          rw [h2] at hp
          rw [hp]
          cases hb : (g.symm h).2
          · simpa [cs, hb] using hloop
          · simpa [cs, hb] using c5Loop_symm hloop
      rw [hfilt]
      have hfb := card_fiber_bijections cs (fun h : H => f h.1) (fun i => by rw [hcβ i, hs2 i])
      rw [hfb]
      refine Finset.prod_congr rfl fun i _ => by rw [hs2 i]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hms := Nat.multinomial_spec Finset.univ (fun i : Fin 5 => 11 * a i)
  rw [hsum_11a] at hms
  have hpos : 0 < (2 ^ E * E.factorial) * ∏ i : Fin 5, (11 * a i).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (Finset.univ.filter P).card * Nat.multinomial Finset.univ (fun i => 11 * a i) *
          ((2 ^ E * E.factorial) * ∏ i : Fin 5, (11 * a i).factorial)
      = ((Finset.univ.filter P).card * (2 ^ E * E.factorial)) *
          ((∏ i : Fin 5, (11 * a i).factorial) * Nat.multinomial Finset.univ (fun i => 11 * a i)) := by ring
    _ = ((validC5Seq E a).card * ∏ i : Fin 5, (11 * a i).factorial) * (2 * E).factorial := by
          rw [hmul_filt, hfib_g, hms]
    _ = (Fintype.card (Pairing H) * (2 ^ E * E.factorial)) *
          (validC5Seq E a).card * ∏ i : Fin 5, (11 * a i).factorial := by
          rw [hmul_tot]; ring
    _ = Fintype.card (Pairing H) * (validC5Seq E a).card *
          ((2 ^ E * E.factorial) * ∏ i : Fin 5, (11 * a i).factorial) := by ring

lemma card_validC5Seq_mul_le (E : ℕ) (a : Fin 5 → ℕ) (u α : Fin 5 → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hα : ∀ i, 0 ≤ α i) :
    ((validC5Seq E a).card : ℝ) * ∏ i : Fin 5, (u i * α i) ^ (11 * a i) ≤
      (Z u α) ^ E := by
  let y : Fin 5 → ℝ := fun i => u i * α i
  have hterm_eq : ∀ s ∈ validC5Seq E a,
      (∏ t : Fin E, if C5Loop (s t).1 (s t).2 then u (s t).1 * u (s t).2 * α (s t).1 * α (s t).2 else 0) =
      ∏ i : Fin 5, (y i) ^ (11 * a i) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := (Finset.mem_filter.mp hs).2
    have hprod1 :
        (∏ t : Fin E, if C5Loop (s t).1 (s t).2 then u (s t).1 * u (s t).2 * α (s t).1 * α (s t).2 else 0) =
        ∏ t : Fin E, (y (s t).1 * y (s t).2) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [if_pos (hs1 t)]
      simp only [y]; ring
    have hprod2 :
        (∏ t : Fin E, (y (s t).1 * y (s t).2)) =
        ∏ tb : Fin E × Bool, y (if tb.2 then (s tb.1).2 else (s tb.1).1) := by
      rw [Fintype.prod_prod_type]
      simp [Finset.prod_mul_distrib, mul_comm]
    have hprod3 :
        (∏ tb : Fin E × Bool, y (if tb.2 then (s tb.1).2 else (s tb.1).1)) =
        ∏ i : Fin 5, (y i) ^ (11 * a i) := by
      rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin E × Bool))
        (fun tb => if tb.2 then (s tb.1).2 else (s tb.1).1) (fun tb => y (if tb.2 then (s tb.1).2 else (s tb.1).1))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hcongr : ∏ tb ∈ Finset.univ.filter (fun tb : Fin E × Bool =>
            (if tb.2 then (s tb.1).2 else (s tb.1).1) = i),
            y (if tb.2 then (s tb.1).2 else (s tb.1).1) =
          ∏ _tb ∈ Finset.univ.filter (fun tb : Fin E × Bool =>
            (if tb.2 then (s tb.1).2 else (s tb.1).1) = i), y i :=
        Finset.prod_congr rfl fun tb htb => by rw [(Finset.mem_filter.mp htb).2]
      rw [hcongr, Finset.prod_const, hs2 i]
    rw [hprod1, hprod2, hprod3]
  have hsum_le :
      ∑ s ∈ validC5Seq E a,
        (∏ t : Fin E, if C5Loop (s t).1 (s t).2 then u (s t).1 * u (s t).2 * α (s t).1 * α (s t).2 else 0) ≤
      ∑ s : Fin E → Fin 5 × Fin 5,
        (∏ t : Fin E, if C5Loop (s t).1 (s t).2 then u (s t).1 * u (s t).2 * α (s t).1 * α (s t).2 else 0) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => ?_
    refine Finset.prod_nonneg fun t _ => ?_
    split_ifs
    · have := hu (s t).1; have := hu (s t).2; have := hα (s t).1; have := hα (s t).2; positivity
    · exact le_rfl
  have hpow_Z :
      (∑ s : Fin E → Fin 5 × Fin 5,
        ∏ t : Fin E, if C5Loop (s t).1 (s t).2 then u (s t).1 * u (s t).2 * α (s t).1 * α (s t).2 else 0) =
      (Z u α) ^ E := by
    rw [← Fintype.prod_sum (fun t (p : Fin 5 × Fin 5) =>
      if C5Loop p.1 p.2 then u p.1 * u p.2 * α p.1 * α p.2 else 0)]
    have hZ : (∑ p : Fin 5 × Fin 5,
        if C5Loop p.1 p.2 then u p.1 * u p.2 * α p.1 * α p.2 else 0) = Z u α := by
      rw [Fintype.sum_prod_type]
      rfl
    simp [hZ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ((validC5Seq E a).card : ℝ) * ∏ i : Fin 5, (y i) ^ (11 * a i)
      = ∑ _s ∈ validC5Seq E a, ∏ i : Fin 5, (y i) ^ (11 * a i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ s ∈ validC5Seq E a,
          ∏ t : Fin E, if C5Loop (s t).1 (s t).2 then u (s t).1 * u (s t).2 * α (s t).1 * α (s t).2 else 0 := by
          exact Finset.sum_congr rfl fun s hs => (hterm_eq s hs).symm
    _ ≤ (Z u α) ^ E := hsum_le.trans_eq hpow_Z

private lemma multinomial_swap_le {N : ℕ} (c b : Fin 5 → ℕ) (_hc : ∑ i : Fin 5, c i = N)
    (hb : ∑ i : Fin 5, b i = N) {i j : Fin 5} (hij : i ≠ j)
    (hi : c i < b i) (hj : b j < c j) :
    (Nat.multinomial Finset.univ b : ℝ) * (∏ k : Fin 5, (c k : ℝ) ^ (b k)) ≤
      (Nat.multinomial Finset.univ (Function.update (Function.update b i (b i - 1)) j (b j + 1)) : ℝ) *
        (∏ k : Fin 5, (c k : ℝ) ^ (Function.update (Function.update b i (b i - 1)) j (b j + 1) k)) := by
  let b' := Function.update (Function.update b i (b i - 1)) j (b j + 1)
  by_cases hci0 : c i = 0
  · have hbi_pos : 0 < b i := by omega
    have hprod0 : ∏ k : Fin 5, (c k : ℝ) ^ (b k) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hci0, hbi_pos.ne']
    rw [hprod0, mul_zero]
    positivity
  · have hsum_b' : ∑ k : Fin 5, b' k = N := by
      let b1 : Fin 5 → ℕ := Function.update b i (b i - 1)
      have h1 : ∑ k : Fin 5, b1 k = (b i - 1) + ∑ k ∈ Finset.univ.erase i, b k := by
        simpa [Finset.sdiff_singleton_eq_erase] using
          Finset.sum_update_of_mem (Finset.mem_univ i) b (b i - 1)
      have h2 : b i + ∑ k ∈ Finset.univ.erase i, b k = ∑ k : Fin 5, b k :=
        Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
      have h3 : ∑ k : Fin 5, b' k = (b j + 1) + ∑ k ∈ Finset.univ.erase j, b1 k := by
        simpa [Finset.sdiff_singleton_eq_erase] using
          Finset.sum_update_of_mem (Finset.mem_univ j) b1 (b j + 1)
      have h4 : b1 j + ∑ k ∈ Finset.univ.erase j, b1 k = ∑ k : Fin 5, b1 k :=
        Finset.add_sum_erase Finset.univ b1 (Finset.mem_univ j)
      have hb1j : b1 j = b j := Function.update_of_ne hij.symm _ _
      have hbi_ge : 1 ≤ b i := by omega
      omega
    have hms1 := Nat.multinomial_spec Finset.univ b
    have hms2 := Nat.multinomial_spec Finset.univ b'
    rw [hb] at hms1
    rw [hsum_b'] at hms2
    have hm1_r : (∏ k : Fin 5, ((b k).factorial : ℝ)) * (Nat.multinomial Finset.univ b : ℝ) =
        (N.factorial : ℝ) := by exact_mod_cast hms1
    have hm2_r : (∏ k : Fin 5, ((b' k).factorial : ℝ)) * (Nat.multinomial Finset.univ b' : ℝ) =
        (N.factorial : ℝ) := by exact_mod_cast hms2
    have hrest_fac : ∏ k ∈ (Finset.univ.erase i).erase j, ((b' k).factorial : ℝ) =
        ∏ k ∈ (Finset.univ.erase i).erase j, ((b k).factorial : ℝ) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 := (Finset.mem_erase.mp hk).1
      have hk2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [b', hk1, hk2]
    have hrest_pow : ∏ k ∈ (Finset.univ.erase i).erase j, (c k : ℝ) ^ (b' k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, (c k : ℝ) ^ (b k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 := (Finset.mem_erase.mp hk).1
      have hk2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [b', hk1, hk2]
    have hbi1 : b' i = b i - 1 := by
      dsimp only [b']
      rw [Function.update_of_ne hij, Function.update_self]
    have hbj1 : b' j = b j + 1 := by simp [b']
    have hsplit_fac : ∀ f : Fin 5 → ℕ, ∏ k : Fin 5, ((f k).factorial : ℝ) =
        ((f i).factorial : ℝ) * ((f j).factorial : ℝ) *
          ∏ k ∈ (Finset.univ.erase i).erase j, ((f k).factorial : ℝ) := by
      intro f
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ((f k).factorial : ℝ)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => ((f k).factorial : ℝ)) hj_er]
      ring
    have hsplit_pow : ∀ f : Fin 5 → ℕ, ∏ k : Fin 5, (c k : ℝ) ^ (f k) =
        (c i : ℝ) ^ (f i) * (c j : ℝ) ^ (f j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, (c k : ℝ) ^ (f k) := by
      intro f
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun k => (c k : ℝ) ^ (f k)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => (c k : ℝ) ^ (f k)) hj_er]
      ring
    have hfac_rel : ((b i).factorial : ℝ) * ((b j).factorial : ℝ) * (Nat.multinomial Finset.univ b : ℝ) =
        ((b' i).factorial : ℝ) * ((b' j).factorial : ℝ) * (Nat.multinomial Finset.univ b' : ℝ) := by
      have hP_pos : 0 < ∏ k ∈ (Finset.univ.erase i).erase j, ((b k).factorial : ℝ) := by positivity
      have h1 := hm1_r.trans hm2_r.symm
      rw [hsplit_fac b, hsplit_fac b', hrest_fac] at h1
      nlinarith
    have hbi_eq : ((b i).factorial : ℝ) = (b i : ℝ) * ((b' i).factorial : ℝ) := by
      rw [hbi1]
      have h1 : b i = (b i - 1) + 1 := by omega
      have hbi_r : ((b i - 1 : ℕ) : ℝ) + 1 = (b i : ℝ) := by exact_mod_cast h1.symm
      conv_lhs => rw [h1, Nat.factorial_succ]
      push_cast
      rw [hbi_r]
    have hbj_eq : ((b' j).factorial : ℝ) = (b j + 1 : ℝ) * ((b j).factorial : ℝ) := by
      rw [hbj1, Nat.factorial_succ]
      push_cast; ring
    have hfac_pos : 0 < ((b' i).factorial : ℝ) * ((b j).factorial : ℝ) := by positivity
    have hmult_rel : (b i : ℝ) * (Nat.multinomial Finset.univ b : ℝ) =
        (b j + 1 : ℝ) * (Nat.multinomial Finset.univ b' : ℝ) := by
      rw [hbi_eq, hbj_eq] at hfac_rel
      nlinarith
    have hpow_rel :
        (c i : ℝ) ^ (b i) * (c j : ℝ) ^ (b j) =
        (c i : ℝ) * (c j : ℝ) ^ (b j) * (c i : ℝ) ^ (b' i) ∧
        (c i : ℝ) ^ (b' i) * (c j : ℝ) ^ (b' j) =
        (c j : ℝ) * (c j : ℝ) ^ (b j) * (c i : ℝ) ^ (b' i) := by
      rw [hbi1, hbj1]
      have hbi_p : b i = (b i - 1) + 1 := by omega
      constructor
      · (conv_lhs => rw [hbi_p, pow_succ']); ring
      · rw [pow_succ']; ring
    have hcmp : (b j + 1 : ℝ) * (c i : ℝ) ≤ (b i : ℝ) * (c j : ℝ) := by
      have hnat : (b j + 1) * c i ≤ b i * c j := by nlinarith
      exact_mod_cast hnat
    have hrest_nn : 0 ≤ ∏ k ∈ (Finset.univ.erase i).erase j, (c k : ℝ) ^ (b k) := by positivity
    rw [hsplit_pow b, hsplit_pow b', hrest_pow]
    have hpart1 :
        (Nat.multinomial Finset.univ b : ℝ) * ((c i : ℝ) ^ (b i) * (c j : ℝ) ^ (b j)) ≤
        (Nat.multinomial Finset.univ b' : ℝ) * ((c i : ℝ) ^ (b' i) * (c j : ℝ) ^ (b' j)) := by
      rw [hpow_rel.1, hpow_rel.2]
      have hbi_pos : (0 : ℝ) < (b i : ℝ) := by exact_mod_cast (by omega : 0 < b i)
      have hbj1_pos : (0 : ℝ) < (b j + 1 : ℝ) := by positivity
      have hcomm : (Nat.multinomial Finset.univ b : ℝ) =
          (b j + 1 : ℝ) / (b i : ℝ) * (Nat.multinomial Finset.univ b' : ℝ) := by
        field_simp [hbi_pos.ne']
        linarith [hmult_rel]
      rw [hcomm]
      have hfac1 : (b j + 1 : ℝ) / (b i : ℝ) * (c i : ℝ) ≤ (c j : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hbi_pos]
        linarith [hcmp]
      have hnonneg_rest : 0 ≤ (Nat.multinomial Finset.univ b' : ℝ) *
          ((c j : ℝ) ^ (b j) * (c i : ℝ) ^ (b' i)) := by positivity
      calc (b j + 1 : ℝ) / (b i : ℝ) * (Nat.multinomial Finset.univ b' : ℝ) *
            ((c i : ℝ) * (c j : ℝ) ^ (b j) * (c i : ℝ) ^ (b' i))
          = ((b j + 1 : ℝ) / (b i : ℝ) * (c i : ℝ)) *
              ((Nat.multinomial Finset.univ b' : ℝ) * ((c j : ℝ) ^ (b j) * (c i : ℝ) ^ (b' i))) := by ring
        _ ≤ (c j : ℝ) *
              ((Nat.multinomial Finset.univ b' : ℝ) * ((c j : ℝ) ^ (b j) * (c i : ℝ) ^ (b' i))) :=
            mul_le_mul_of_nonneg_right hfac1 hnonneg_rest
        _ = (Nat.multinomial Finset.univ b' : ℝ) *
              ((c j : ℝ) * (c j : ℝ) ^ (b j) * (c i : ℝ) ^ (b' i)) := by ring
    calc (Nat.multinomial Finset.univ b : ℝ) *
          ((c i : ℝ) ^ (b i) * (c j : ℝ) ^ (b j) *
            ∏ k ∈ (Finset.univ.erase i).erase j, (c k : ℝ) ^ (b k))
        = ((Nat.multinomial Finset.univ b : ℝ) * ((c i : ℝ) ^ (b i) * (c j : ℝ) ^ (b j))) *
            ∏ k ∈ (Finset.univ.erase i).erase j, (c k : ℝ) ^ (b k) := by ring
      _ ≤ ((Nat.multinomial Finset.univ b' : ℝ) * ((c i : ℝ) ^ (b' i) * (c j : ℝ) ^ (b' j))) *
            ∏ k ∈ (Finset.univ.erase i).erase j, (c k : ℝ) ^ (b k) :=
          mul_le_mul_of_nonneg_right hpart1 hrest_nn
      _ = _ := by ring

lemma multinomial_max_term (r : ℕ) (hr : 1 ≤ r) (a : Fin 5 → ℕ)
    (hsum : ∑ i : Fin 5, a i = 2 * r) :
    let α : Fin 5 → ℝ := fun i => (a i : ℝ) / (2 * r : ℝ)
    1 ≤ ((22 * r + 1 : ℕ) : ℝ) ^ 5 *
      (Nat.multinomial Finset.univ (fun i => 11 * a i) : ℝ) *
      ∏ i : Fin 5, (α i) ^ (11 * a i) := by
  intro α
  let c : Fin 5 → ℕ := fun i => 11 * a i
  have hc_sum : ∑ i : Fin 5, c i = 22 * r := by
    simp only [c, ← Finset.mul_sum, hsum]; ring
  have hdist : ∀ d : ℕ, ∀ b : Fin 5 → ℕ, ∑ i : Fin 5, b i = 22 * r →
      (∑ i : Fin 5, (b i - c i)) = d →
      (Nat.multinomial Finset.univ b : ℝ) * ∏ i : Fin 5, (c i : ℝ) ^ (b i) ≤
        (Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin 5, (c i : ℝ) ^ (c i) := by
    intro d
    induction d with
    | zero =>
      intro b hb hd
      have hle : ∀ i : Fin 5, b i ≤ c i := by
        intro i
        have hi := Finset.single_le_sum (f := fun k => b k - c k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have heq : b = c := by
        funext i
        by_contra hne
        have hlt : b i < c i := lt_of_le_of_ne (hle i) hne
        have hs : ∑ k : Fin 5, b k < ∑ k : Fin 5, c k :=
          Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      subst heq; exact le_rfl
    | succ d ih =>
      intro b hb hd
      have hex_gt : ∃ i : Fin 5, c i < b i := by
        by_contra h
        push Not at h
        have h0 : ∑ i : Fin 5, (b i - c i) = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (h i)
        omega
      rcases hex_gt with ⟨i, hi⟩
      have hex_lt : ∃ j : Fin 5, b j < c j := by
        by_contra h
        push Not at h
        have hle : ∀ j : Fin 5, c j ≤ b j := h
        have hgt : ∑ k : Fin 5, c k < ∑ k : Fin 5, b k :=
          Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_univ i, hi⟩
        omega
      rcases hex_lt with ⟨j, hj⟩
      have hij : i ≠ j := fun h => by subst h; omega
      let b' := Function.update (Function.update b i (b i - 1)) j (b j + 1)
      have hb'_sum : ∑ k : Fin 5, b' k = 22 * r := by
        let b1 : Fin 5 → ℕ := Function.update b i (b i - 1)
        have h1 : ∑ k : Fin 5, b1 k = (b i - 1) + ∑ k ∈ Finset.univ.erase i, b k := by
          simpa [Finset.sdiff_singleton_eq_erase] using
            Finset.sum_update_of_mem (Finset.mem_univ i) b (b i - 1)
        have h2 : b i + ∑ k ∈ Finset.univ.erase i, b k = ∑ k : Fin 5, b k :=
          Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
        have h3 : ∑ k : Fin 5, b' k = (b j + 1) + ∑ k ∈ Finset.univ.erase j, b1 k := by
          simpa [Finset.sdiff_singleton_eq_erase] using
            Finset.sum_update_of_mem (Finset.mem_univ j) b1 (b j + 1)
        have h4 : b1 j + ∑ k ∈ Finset.univ.erase j, b1 k = ∑ k : Fin 5, b1 k :=
          Finset.add_sum_erase Finset.univ b1 (Finset.mem_univ j)
        have hb1j : b1 j = b j := Function.update_of_ne hij.symm _ _
        have hbi_ge : 1 ≤ b i := by omega
        omega
      have hb'_dist : ∑ k : Fin 5, (b' k - c k) = d := by
        let diff : Fin 5 → ℕ := fun k => b k - c k
        have hfun : (fun k => b' k - c k) = Function.update diff i (diff i - 1) := by
          funext k
          by_cases hki : k = i
          · subst hki; simp [b', diff, hij]; omega
          · by_cases hkj : k = j
            · subst hkj; simp [b', diff, hij.symm]; omega
            · simp [b', diff, hki, hkj]
        have hs1 : ∑ k : Fin 5, Function.update diff i (diff i - 1) k =
            (diff i - 1) + ∑ k ∈ Finset.univ.erase i, diff k := by
          simpa [Finset.sdiff_singleton_eq_erase] using
            Finset.sum_update_of_mem (Finset.mem_univ i) diff (diff i - 1)
        have hs2 : diff i + ∑ k ∈ Finset.univ.erase i, diff k = ∑ k : Fin 5, diff k :=
          Finset.add_sum_erase Finset.univ diff (Finset.mem_univ i)
        have hsum_eq : ∑ k : Fin 5, (b' k - c k) = ∑ k : Fin 5, Function.update diff i (diff i - 1) k :=
          Finset.sum_congr rfl fun k _ => congrFun hfun k
        have hdiff_i : 1 ≤ diff i := by simp only [diff]; omega
        have hd' : ∑ k : Fin 5, diff k = d + 1 := hd
        omega
      exact (multinomial_swap_le c b hc_sum hb hij hi hj).trans (ih b' hb'_sum hb'_dist)
  have hα_sum : ∑ i : Fin 5, α i = 1 := by
    simp only [α, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hsum]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have hpow1 : (1 : ℝ) = ∑ b ∈ Finset.univ.piAntidiag (22 * r),
      (Nat.multinomial Finset.univ b : ℝ) * ∏ i : Fin 5, (α i) ^ (b i) := by
    calc (1 : ℝ) = (∑ i : Fin 5, α i) ^ (22 * r) := by rw [hα_sum, one_pow]
      _ = _ := Finset.sum_pow_eq_sum_piAntidiag Finset.univ α (22 * r)
  have hterm_le : ∀ b ∈ Finset.univ.piAntidiag (22 * r),
      (Nat.multinomial Finset.univ b : ℝ) * ∏ i : Fin 5, (α i) ^ (b i) ≤
        (Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin 5, (α i) ^ (c i) := by
    intro b hb
    have hb_sum : ∑ i : Fin 5, b i = 22 * r := (Finset.mem_piAntidiag.mp hb).1
    have h22_pos : (0 : ℝ) < (22 * r : ℝ) ^ (22 * r) := by positivity
    have hscale : ∀ f : Fin 5 → ℕ, ∑ i : Fin 5, f i = 22 * r →
        (∏ i : Fin 5, (α i) ^ (f i)) * ((22 * r : ℝ) ^ (22 * r)) =
          ∏ i : Fin 5, (c i : ℝ) ^ (f i) := by
      intro f hf
      have hαc : ∀ i : Fin 5, α i = (c i : ℝ) / (22 * r : ℝ) := by
        intro i; simp [α, c]; ring
      simp_rw [hαc, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hf]
      field_simp [h22_pos.ne']
    have h1 := hdist (∑ i : Fin 5, (b i - c i)) b hb_sum rfl
    rw [← hscale b hb_sum, ← hscale c hc_sum] at h1
    nlinarith
  have hpi_card : ((Finset.univ : Finset (Fin 5)).piAntidiag (22 * r)).card ≤ (22 * r + 1) ^ 5 := by
    let injMap : ↥((Finset.univ : Finset (Fin 5)).piAntidiag (22 * r)) → (Fin 5 → Fin (22 * r + 1)) :=
      fun b i => ⟨b.1 i, by
        have hs : ∑ j : Fin 5, b.1 j = 22 * r := (Finset.mem_piAntidiag.mp b.2).1
        have hle := Finset.single_le_sum (f := b.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact Nat.lt_succ_of_le (hle.trans_eq hs)⟩
    have hinj : Function.Injective injMap := by
      intro b₁ b₂ heq
      apply Subtype.ext
      funext i
      exact congrArg Fin.val (congrFun heq i)
    have hle := Fintype.card_le_of_injective injMap hinj
    simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hle
  calc (1 : ℝ)
      = ∑ b ∈ Finset.univ.piAntidiag (22 * r),
          (Nat.multinomial Finset.univ b : ℝ) * ∏ i : Fin 5, (α i) ^ (b i) := hpow1
    _ ≤ ∑ _b ∈ Finset.univ.piAntidiag (22 * r),
          (Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin 5, (α i) ^ (c i) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.univ.piAntidiag (22 * r)).card : ℝ) *
          ((Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin 5, (α i) ^ (c i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((22 * r + 1 : ℕ) : ℝ) ^ 5 *
          (Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin 5, (α i) ^ (c i) := by
        have hcr : (((Finset.univ : Finset (Fin 5)).piAntidiag (22 * r)).card : ℝ) ≤
            ((22 * r + 1 : ℕ) : ℝ) ^ 5 := by
          exact_mod_cast hpi_card
        have hnn : 0 ≤ (Nat.multinomial Finset.univ c : ℝ) * ∏ i : Fin 5, (α i) ^ (c i) := by
          positivity
        exact (mul_le_mul_of_nonneg_right hcr hnn).trans_eq (by ring)

lemma card_colorings_with_profile (r : ℕ) (a : Fin 5 → ℕ) (hsum : ∑ i : Fin 5, a i = 2 * r) :
    (Finset.univ.filter fun f : Fin (2 * r) → Fin 5 =>
        ∀ i : Fin 5, (Finset.univ.filter fun v => f v = i).card = a i).card =
      Nat.multinomial Finset.univ a := by
  let Prof := Finset.univ.filter fun f : Fin (2 * r) → Fin 5 =>
    ∀ i : Fin 5, (Finset.univ.filter fun v => f v = i).card = a i
  have hex : ∃ f₀ : Fin (2 * r) → Fin 5, f₀ ∈ Prof := by
    have hcard_eq : Fintype.card (Σ i : Fin 5, Fin (a i)) = Fintype.card (Fin (2 * r)) := by
      simp [Fintype.card_sigma, Fintype.card_fin, hsum]
    obtain ⟨e⟩ := Fintype.card_eq.mp hcard_eq
    refine ⟨fun v => (e.symm v).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩⟩
    have ei : ↥(Finset.univ.filter fun v : Fin (2 * r) => (e.symm v).1 = i) ≃ Fin (a i) :=
      { toFun := fun v =>
          let h := (Finset.mem_filter.mp v.2).2
          cast (congrArg Fin (congrArg a h)) (e.symm v.1).2
        invFun := fun k => ⟨e ⟨i, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.symm_apply_apply]⟩⟩
        left_inv := fun v => by
          apply Subtype.ext
          have h := (Finset.mem_filter.mp v.2).2
          have heq : ∀ j (hj : (e.symm v.1).1 = j),
              e ⟨j, cast (congrArg Fin (congrArg a hj)) (e.symm v.1).2⟩ = v.1 := by
            rintro _ rfl
            exact Equiv.apply_symm_apply e v.1
          exact heq i h
        right_inv := fun k => by
          have hs : ∀ p : Σ j : Fin 5, Fin (a j), p = ⟨i, k⟩ → ∀ hp : p.1 = i,
              cast (congrArg Fin (congrArg a hp)) p.2 = k := by
            rintro _ rfl _
            rfl
          exact hs (e.symm (e ⟨i, k⟩)) (e.symm_apply_apply ⟨i, k⟩)
            (congrArg Sigma.fst (e.symm_apply_apply ⟨i, k⟩)) }
    rw [← Fintype.card_coe, Fintype.card_congr ei, Fintype.card_fin]
  rcases hex with ⟨f₀, hf₀⟩
  have hf₀' := (Finset.mem_filter.mp hf₀).2
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin (2 * r)))))
    (t := Prof) (f := fun π : Equiv.Perm (Fin (2 * r)) => (f₀ ∘ π : Fin (2 * r) → Fin 5))
    (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by
      have e : ↥(Finset.univ.filter fun v => f₀ (π v) = i) ≃
          ↥(Finset.univ.filter fun v => f₀ v = i) :=
        { toFun := fun v => ⟨π v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp v.2).2⟩⟩
          invFun := fun v => ⟨π.symm v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp v.2).2⟩⟩
          left_inv := fun v => Subtype.ext (π.symm_apply_apply v.1)
          right_inv := fun v => Subtype.ext (π.apply_symm_apply v.1) }
      dsimp only [Function.comp]
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, hf₀' i]⟩)
  have hterm : ∀ f ∈ Prof,
      (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * r)) => f₀ ∘ π = f).card =
        ∏ i : Fin 5, (a i).factorial := by
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * r)) => f₀ ∘ π = f) =
        Finset.univ.filter fun π : Fin (2 * r) ≃ Fin (2 * r) => ∀ v, f₀ (π v) = f v := by
      ext π; simp [funext_iff]
    rw [hfilt]
    have hfb := card_fiber_bijections f f₀ (fun i => by rw [hf' i, hf₀' i])
    have hfb' : (Finset.univ.filter fun π : Fin (2 * r) ≃ Fin (2 * r) => ∀ v, f₀ (π v) = f v).card =
        ∏ i : Fin 5, (Finset.univ.filter fun x => f x = i).card.factorial := by
      convert hfb
    rw [hfb']
    exact Finset.prod_congr rfl fun i _ => by rw [hf' i]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hfib
  have hms := Nat.multinomial_spec Finset.univ a
  rw [hsum] at hms
  have hpos : 0 < ∏ i : Fin 5, (a i).factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← hfib, mul_comm (Nat.multinomial Finset.univ a), hms]

open Classical in
lemma exists_simple_connected_no_c5Loop :
    ∃ r₀ : ℕ, 10 ^ 9 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∃ G : SimpleGraph (Fin (2 * r)), G.Connected ∧ G.edgeSet.ncard = 11 * r ∧
        ∀ f : Fin (2 * r) → Fin 5,
          (∀ i : Fin 5, ((Finset.univ.filter fun v => f v = i).card : ℝ) ≤
            (103 / 256 : ℝ) * (2 * r : ℝ)) →
          ∃ u v : Fin (2 * r), G.Adj u v ∧ ¬ C5Loop (f u) (f v) := by
  let Cconst : ℕ := 16 * 3 ^ 5 * 23 ^ 5 * (Nat.factorial 11) * 125 ^ 11 * 3 ^ 127
  refine ⟨max (10 ^ 9) (Cconst + 1), le_max_left _ _, fun r hr => ?_⟩
  have hr9 : 10 ^ 9 ≤ r := (le_max_left _ _).trans hr
  have hrC : Cconst + 1 ≤ r := (le_max_right _ _).trans hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let H := HalfEdge (2 * r) 11
  let SC := Finset.univ.filter fun σ : Pairing H => IsSimple σ ∧ (toGraph σ).Connected
  let Balanced := Finset.univ.filter fun f : Fin (2 * r) → Fin 5 =>
    ∀ i : Fin 5, ((Finset.univ.filter fun v => f v = i).card : ℝ) ≤
      (103 / 256 : ℝ) * (2 * r : ℝ)
  let BadF (f : Fin (2 * r) → Fin 5) :=
    Finset.univ.filter fun σ : Pairing H => ∀ h : H, C5Loop (f h.1) (f (σ.1 h).1)
  let Profiles := (Finset.univ.piAntidiag (2 * r) : Finset (Fin 5 → ℕ)).filter fun a =>
    ∀ i : Fin 5, (a i : ℝ) ≤ (103 / 256 : ℝ) * (2 * r : ℝ)
  have hbad_sum_le :
      (∑ f ∈ Balanced, ((BadF f).card : ℝ)) ≤
        ((2 * r + 1 : ℕ) : ℝ) ^ 5 * ((22 * r + 1 : ℕ) : ℝ) ^ 5 *
          Real.exp (-(r : ℝ) / 125) * (Fintype.card (Pairing H) : ℝ) := by
    let prof : (Fin (2 * r) → Fin 5) → (Fin 5 → ℕ) := fun f i =>
      (Finset.univ.filter fun v => f v = i).card
    have hmap : ∀ f ∈ Balanced, prof f ∈ Profiles := by
      intro f hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ => Finset.mem_univ _⟩,
        (Finset.mem_filter.mp hf).2⟩
      rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
        (f := f) (fun _ _ => Finset.mem_univ _)]
      simp [Fintype.card_fin]
    have hsplit : ∑ f ∈ Balanced, ((BadF f).card : ℝ) =
        ∑ a ∈ Profiles, ∑ f ∈ Balanced.filter (fun f => prof f = a), ((BadF f).card : ℝ) := by
      have := Finset.sum_fiberwise_of_maps_to hmap (fun f => ((BadF f).card : ℝ))
      simpa using this.symm
    have hprof_bound : ∀ a ∈ Profiles,
        ∑ f ∈ Balanced.filter (fun f => prof f = a), ((BadF f).card : ℝ) ≤
          ((22 * r + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-(r : ℝ) / 125) *
            (Fintype.card (Pairing H) : ℝ) := by
      intro a ha
      have ha_ant := (Finset.mem_filter.mp ha).1
      have ha_sum : ∑ i : Fin 5, a i = 2 * r := (Finset.mem_piAntidiag.mp ha_ant).1
      have ha_up : ∀ i : Fin 5, (a i : ℝ) ≤ (103 / 256 : ℝ) * (2 * r : ℝ) :=
        (Finset.mem_filter.mp ha).2
      let α : Fin 5 → ℝ := fun i => (a i : ℝ) / (2 * r : ℝ)
      have hα_nn : ∀ i, 0 ≤ α i := fun i => by positivity
      have hα_up : ∀ i, α i ≤ 103 / 256 := fun i => by
        dsimp only [α]
        rw [div_le_iff₀ (by positivity)]
        exact ha_up i
      have hα_sum : ∑ i : Fin 5, α i = 1 := by
        simp only [α, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, ha_sum]
        push_cast
        exact mul_inv_cancel₀ (by positivity)
      obtain ⟨u, hu, hphi⟩ := dual_bound_on_polytope hα_nn hα_up hα_sum
      have hZ_pos : 0 < Z u α := by
        have hex : ∃ k : Fin 5, 0 < α k := by
          by_contra h
          push Not at h
          have h0 : ∑ i : Fin 5, α i = 0 :=
            Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hα_nn i)
          linarith
        rcases hex with ⟨k, hk⟩
        have hterm : 0 < if C5Loop k k then u k * u k * α k * α k else 0 := by
          split_ifs with h
          · have := hu k; positivity
          · exact absurd (Or.inl rfl) h
        refine lt_of_lt_of_le hterm ?_
        have hnn : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ,
            0 ≤ if C5Loop i j then u i * u j * α i * α j else 0 := by
          intro i _ j _
          split_ifs
          · have := hu i; have := hu j; have := hα_nn i; have := hα_nn j; positivity
          · exact le_rfl
        exact (Finset.single_le_sum (fun j hj => hnn k (Finset.mem_univ k) j hj)
          (Finset.mem_univ k)).trans (Finset.single_le_sum
          (fun i hi => Finset.sum_nonneg fun j hj => hnn i hi j hj) (Finset.mem_univ k))
      have hsingle : ∀ f ∈ Balanced.filter (fun f => prof f = a),
          ((BadF f).card : ℝ) ≤
            ((22 * r + 1 : ℕ) : ℝ) ^ 5 *
              ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i)) *
              (Fintype.card (Pairing H) : ℝ) := by
        intro f hf
        have hfeq : prof f = a := (Finset.mem_filter.mp hf).2
        have hm := card_bad_pairings_mul_multinomial r f
        dsimp only at hm
        have hfeq' : ∀ i : Fin 5, (Finset.univ.filter fun v => f v = i).card = a i :=
          fun i => congrFun hfeq i
        simp_rw [hfeq'] at hm
        have hmult_pos : (0 : ℝ) < (Nat.multinomial Finset.univ (fun i => 11 * a i) : ℝ) := by
          exact_mod_cast Nat.multinomial_pos Finset.univ (fun i => 11 * a i)
        have hprod_pos : 0 < ∏ i : Fin 5, (u i * α i) ^ (11 * a i) := by
          refine Finset.prod_pos fun i _ => ?_
          by_cases hai : a i = 0
          · simp [hai]
          · have hai_pos : 0 < a i := Nat.pos_of_ne_zero hai
            have hαi_pos : 0 < α i := by simp only [α]; positivity
            exact pow_pos (mul_pos (hu i) hαi_pos) _
        have hseq := card_validC5Seq_mul_le (11 * r) a u α (fun i => (hu i).le) hα_nn
        have hseq_div : ((validC5Seq (11 * r) a).card : ℝ) ≤
            (Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i * α i) ^ (11 * a i) :=
          (le_div_iff₀ hprod_pos).mpr hseq
        have hm_r : ((BadF f).card : ℝ) * (Nat.multinomial Finset.univ (fun i => 11 * a i) : ℝ) =
            (Fintype.card (Pairing H) : ℝ) * ((validC5Seq (11 * r) a).card : ℝ) := by
          simpa [BadF, H, HalfEdge, Prod.forall] using congrArg ((↑) : ℕ → ℝ) hm
        have hbad_eq : ((BadF f).card : ℝ) =
            ((validC5Seq (11 * r) a).card : ℝ) / (Nat.multinomial Finset.univ (fun i => 11 * a i) : ℝ) *
              (Fintype.card (Pairing H) : ℝ) := by
          field_simp [hmult_pos.ne']
          linarith
        have hmax := multinomial_max_term r (le_trans (by decide : 1 ≤ 10 ^ 9) hr9) a ha_sum
        dsimp only at hmax
        have hprod_split : ∏ i : Fin 5, (u i * α i) ^ (11 * a i) =
            (∏ i : Fin 5, (u i) ^ (11 * a i)) * (∏ i : Fin 5, (α i) ^ (11 * a i)) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]
        have hinv_mult : 1 / (Nat.multinomial Finset.univ (fun i => 11 * a i) : ℝ) ≤
            ((22 * r + 1 : ℕ) : ℝ) ^ 5 * ∏ i : Fin 5, (α i) ^ (11 * a i) := by
          rw [div_le_iff₀ hmult_pos]
          linarith
        have hu_pos_prod : 0 < ∏ i : Fin 5, (u i) ^ (11 * a i) :=
          Finset.prod_pos fun i _ => pow_pos (hu i) _
        have hα_prod_pos : 0 < ∏ i : Fin 5, (α i) ^ (11 * a i) := by
          refine Finset.prod_pos fun i _ => ?_
          by_cases hai : a i = 0
          · simp [hai]
          · simp only [α]; positivity
        have hcomb_div :
            ((validC5Seq (11 * r) a).card : ℝ) / (Nat.multinomial Finset.univ (fun i => 11 * a i) : ℝ) ≤
              ((22 * r + 1 : ℕ) : ℝ) ^ 5 *
                ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i)) := by
          calc ((validC5Seq (11 * r) a).card : ℝ) / (Nat.multinomial Finset.univ (fun i => 11 * a i) : ℝ)
              = ((validC5Seq (11 * r) a).card : ℝ) *
                  (1 / (Nat.multinomial Finset.univ (fun i => 11 * a i) : ℝ)) := by ring
            _ ≤ ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i * α i) ^ (11 * a i)) *
                  (((22 * r + 1 : ℕ) : ℝ) ^ 5 * ∏ i : Fin 5, (α i) ^ (11 * a i)) := by
                  exact mul_le_mul hseq_div hinv_mult (by positivity) (by positivity)
            _ = ((22 * r + 1 : ℕ) : ℝ) ^ 5 *
                  ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i)) := by
                  rw [hprod_split]
                  field_simp [hu_pos_prod.ne', hα_prod_pos.ne']
        rw [hbad_eq]
        exact mul_le_mul_of_nonneg_right hcomb_div (Nat.cast_nonneg _)
      have hcard_prof : (Balanced.filter (fun f => prof f = a)).card ≤
          Nat.multinomial Finset.univ a := by
        rw [← card_colorings_with_profile r a ha_sum]
        refine Finset.card_le_card fun f hf => ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
          congrFun (Finset.mem_filter.mp hf).2 i⟩
      have hmult_a_le : (Nat.multinomial Finset.univ a : ℝ) * ∏ i : Fin 5, (α i) ^ (a i) ≤ 1 := by
        have hpow1 : (1 : ℝ) = ∑ b ∈ Finset.univ.piAntidiag (2 * r),
            (Nat.multinomial Finset.univ b : ℝ) * ∏ i : Fin 5, (α i) ^ (b i) := by
          calc (1 : ℝ) = (∑ i : Fin 5, α i) ^ (2 * r) := by rw [hα_sum, one_pow]
            _ = _ := Finset.sum_pow_eq_sum_piAntidiag Finset.univ α (2 * r)
        have ha_mem : a ∈ Finset.univ.piAntidiag (2 * r) :=
          Finset.mem_piAntidiag.mpr ⟨ha_sum, fun _ _ => Finset.mem_univ _⟩
        rw [hpow1]
        exact Finset.single_le_sum (f := fun b => (Nat.multinomial Finset.univ b : ℝ) * ∏ i : Fin 5, (α i) ^ (b i))
          (fun _ _ => by positivity) ha_mem
      have hα_a_pos : 0 < ∏ i : Fin 5, (α i) ^ (a i) := by
        refine Finset.prod_pos fun i _ => ?_
        by_cases hai : a i = 0
        · simp [hai]
        · simp only [α]; positivity
      have hexp_α : (∏ i : Fin 5, (α i) ^ (a i))⁻¹ =
          Real.exp ((2 * r : ℝ) * ∑ i : Fin 5, negEnt (α i)) := by
        have hterm : ∀ i : Fin 5, (α i) ^ (a i) = Real.exp (-(2 * r : ℝ) * negEnt (α i)) := by
          intro i
          by_cases hai : a i = 0
          · have hα0 : α i = 0 := by simp [α, hai]
            simp [hai, hα0, negEnt]
          · have hα_pos : 0 < α i := by simp only [α]; positivity
            have hai_eq : (a i : ℝ) = (2 * r : ℝ) * α i := by
              dsimp only [α]
              field_simp [(by positivity : (2 * r : ℝ) ≠ 0)]
            rw [negEnt, if_neg hα_pos.ne']
            conv_lhs => rw [← Real.exp_log hα_pos, ← Real.exp_nat_mul]
            congr 1
            rw [hai_eq]
            ring
        calc (∏ i : Fin 5, (α i) ^ (a i))⁻¹
            = (∏ i : Fin 5, Real.exp (-(2 * r : ℝ) * negEnt (α i)))⁻¹ := by
                congr 1; exact Finset.prod_congr rfl fun i _ => hterm i
          _ = (Real.exp (∑ i : Fin 5, -(2 * r : ℝ) * negEnt (α i)))⁻¹ := by
                rw [Real.exp_sum]
          _ = Real.exp (-(∑ i : Fin 5, -(2 * r : ℝ) * negEnt (α i))) := by
                rw [Real.exp_neg]
          _ = Real.exp ((2 * r : ℝ) * ∑ i : Fin 5, negEnt (α i)) := by
                congr 1; simp [Finset.mul_sum]
      have hexp_u : (∏ i : Fin 5, (u i) ^ (11 * a i))⁻¹ =
          Real.exp ((2 * r : ℝ) * (-11 * ∑ i : Fin 5, α i * Real.log (u i))) := by
        have hterm : ∀ i : Fin 5, (u i) ^ (11 * a i) =
            Real.exp ((2 * r : ℝ) * (11 * (α i * Real.log (u i)))) := by
          intro i
          have hai_eq : (a i : ℝ) = (2 * r : ℝ) * α i := by
            dsimp only [α]
            field_simp [(by positivity : (2 * r : ℝ) ≠ 0)]
          conv_lhs => rw [← Real.exp_log (hu i), ← Real.exp_nat_mul]
          congr 1
          push_cast
          rw [hai_eq]
          ring
        calc (∏ i : Fin 5, (u i) ^ (11 * a i))⁻¹
            = (∏ i : Fin 5, Real.exp ((2 * r : ℝ) * (11 * (α i * Real.log (u i)))))⁻¹ := by
                congr 1; exact Finset.prod_congr rfl fun i _ => hterm i
          _ = (Real.exp (∑ i : Fin 5, (2 * r : ℝ) * (11 * (α i * Real.log (u i)))))⁻¹ := by
                rw [Real.exp_sum]
          _ = Real.exp (-(∑ i : Fin 5, (2 * r : ℝ) * (11 * (α i * Real.log (u i))))) := by
                rw [Real.exp_neg]
          _ = Real.exp ((2 * r : ℝ) * (-11 * ∑ i : Fin 5, α i * Real.log (u i))) := by
                congr 1; simp [Finset.mul_sum]
      have hexp_Z : (Z u α) ^ (11 * r) =
          Real.exp ((2 * r : ℝ) * ((11 / 2 : ℝ) * Real.log (Z u α))) := by
        conv_lhs => rw [← Real.exp_log hZ_pos, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hphi_exp :
          (Nat.multinomial Finset.univ a : ℝ) *
            ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i)) ≤
          Real.exp (-(r : ℝ) / 125) := by
        have hma : (Nat.multinomial Finset.univ a : ℝ) ≤ Real.exp ((2 * r : ℝ) * ∑ i : Fin 5, negEnt (α i)) := by
          rw [← hexp_α, inv_eq_one_div, le_div_iff₀ hα_a_pos]
          exact hmult_a_le
        have hu_pos_prod : 0 < ∏ i : Fin 5, (u i) ^ (11 * a i) :=
          Finset.prod_pos fun i _ => pow_pos (hu i) _
        have hprod_exp :
            (Nat.multinomial Finset.univ a : ℝ) *
              ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i)) ≤
            Real.exp ((2 * r : ℝ) * Phi11 α u) := by
          calc (Nat.multinomial Finset.univ a : ℝ) *
                ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i))
              = (Nat.multinomial Finset.univ a : ℝ) * (Z u α) ^ (11 * r) *
                  (∏ i : Fin 5, (u i) ^ (11 * a i))⁻¹ := by ring
            _ ≤ Real.exp ((2 * r : ℝ) * ∑ i : Fin 5, negEnt (α i)) *
                  Real.exp ((2 * r : ℝ) * ((11 / 2 : ℝ) * Real.log (Z u α))) *
                  Real.exp ((2 * r : ℝ) * (-11 * ∑ i : Fin 5, α i * Real.log (u i))) := by
                  rw [← hexp_Z, ← hexp_u]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hma (by positivity)) (by positivity)
            _ = Real.exp ((2 * r : ℝ) * Phi11 α u) := by
                  rw [← Real.exp_add, ← Real.exp_add]
                  congr 1
                  unfold Phi11
                  ring
        have hexp_le : (2 * r : ℝ) * Phi11 α u ≤ -(r : ℝ) / 125 := by
          have := mul_le_mul_of_nonneg_left hphi (by positivity : (0 : ℝ) ≤ (2 * r : ℝ))
          linarith
        exact hprod_exp.trans (Real.exp_le_exp.mpr hexp_le)
      calc ∑ f ∈ Balanced.filter (fun f => prof f = a), ((BadF f).card : ℝ)
          ≤ ∑ _f ∈ Balanced.filter (fun f => prof f = a),
              (((22 * r + 1 : ℕ) : ℝ) ^ 5 *
                ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i)) *
                (Fintype.card (Pairing H) : ℝ)) :=
              Finset.sum_le_sum hsingle
        _ = ((Balanced.filter (fun f => prof f = a)).card : ℝ) *
              (((22 * r + 1 : ℕ) : ℝ) ^ 5 *
                ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i)) *
                (Fintype.card (Pairing H) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.multinomial Finset.univ a : ℝ) *
              (((22 * r + 1 : ℕ) : ℝ) ^ 5 *
                ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i)) *
                (Fintype.card (Pairing H) : ℝ)) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_prof)
                (mul_nonneg (mul_nonneg (by positivity)
                  (div_nonneg (pow_nonneg hZ_pos.le _) (Finset.prod_nonneg fun i _ => pow_nonneg (hu i).le _)))
                  (Nat.cast_nonneg _))
        _ = ((22 * r + 1 : ℕ) : ℝ) ^ 5 *
              ((Nat.multinomial Finset.univ a : ℝ) *
                ((Z u α) ^ (11 * r) / ∏ i : Fin 5, (u i) ^ (11 * a i))) *
              (Fintype.card (Pairing H) : ℝ) := by ring
        _ ≤ ((22 * r + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-(r : ℝ) / 125) *
              (Fintype.card (Pairing H) : ℝ) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hphi_exp (by positivity)) (Nat.cast_nonneg _)
    have hProf_card : (Profiles.card : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) ^ 5 := by
      have hsub : Profiles.card ≤ (Finset.univ.piAntidiag (2 * r)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      let injMap : ↥(Finset.univ.piAntidiag (2 * r)) → (Fin 5 → Fin (2 * r + 1)) :=
        fun b i => ⟨b.1 i, by
          have hs : ∑ j : Fin 5, b.1 j = 2 * r := (Finset.mem_piAntidiag.mp b.2).1
          have hle := Finset.single_le_sum (f := b.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          exact Nat.lt_succ_of_le (hle.trans_eq hs)⟩
      have hinj : Function.Injective injMap := by
        intro b₁ b₂ heq
        apply Subtype.ext; funext i
        exact congrArg Fin.val (congrFun heq i)
      have h1 := Fintype.card_le_of_injective injMap hinj
      rw [Fintype.card_coe] at h1
      have hle := hsub.trans h1
      have hle' : Profiles.card ≤ (2 * r + 1) ^ 5 := by
        simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hle
      exact_mod_cast hle'
    calc ∑ f ∈ Balanced, ((BadF f).card : ℝ)
        = ∑ a ∈ Profiles, ∑ f ∈ Balanced.filter (fun f => prof f = a), ((BadF f).card : ℝ) := hsplit
      _ ≤ ∑ _a ∈ Profiles,
            (((22 * r + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-(r : ℝ) / 125) *
              (Fintype.card (Pairing H) : ℝ)) :=
          Finset.sum_le_sum hprof_bound
      _ = (Profiles.card : ℝ) *
            (((22 * r + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-(r : ℝ) / 125) *
              (Fintype.card (Pairing H) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * r + 1 : ℕ) : ℝ) ^ 5 * ((22 * r + 1 : ℕ) : ℝ) ^ 5 *
            Real.exp (-(r : ℝ) / 125) * (Fintype.card (Pairing H) : ℝ) := by
          have hnn : 0 ≤ ((22 * r + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-(r : ℝ) / 125) *
              (Fintype.card (Pairing H) : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_right hProf_card hnn]
  have hpoly_exp :
      ((2 * r + 1 : ℕ) : ℝ) ^ 5 * ((22 * r + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-(r : ℝ) / 125) <
        1 / (8 * Real.exp 127) := by
    have hsum12 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) / 125 by positivity) 12
    have hterm11 : ((r : ℝ) / 125) ^ 11 / ((Nat.factorial 11 : ℕ) : ℝ) ≤ Real.exp ((r : ℝ) / 125) :=
      (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_range.mpr (by decide))).trans hsum12
    have hexp_inv : Real.exp (-(r : ℝ) / 125) ≤
        ((Nat.factorial 11 : ℕ) : ℝ) * 125 ^ 11 / (r : ℝ) ^ 11 := by
      have hneg : -(r : ℝ) / 125 = -((r : ℝ) / 125) := by ring
      rw [hneg, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hterm11 (by positivity : 0 ≤ (125 : ℝ) ^ 11 * ((Nat.factorial 11 : ℕ) : ℝ))
      have hsimp : ((r : ℝ) / 125) ^ 11 / ((Nat.factorial 11 : ℕ) : ℝ) *
          ((125 : ℝ) ^ 11 * ((Nat.factorial 11 : ℕ) : ℝ)) = (r : ℝ) ^ 11 := by
        field_simp
      linarith [hmul, hsimp]
    have h2r : ((2 * r + 1 : ℕ) : ℝ) ≤ 3 * (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 10 ^ 9) hr9
      push_cast; linarith
    have h22r : ((22 * r + 1 : ℕ) : ℝ) ≤ 23 * (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 10 ^ 9) hr9
      push_cast; linarith
    have hexp127 : Real.exp 127 < (3 : ℝ) ^ 127 := by
      calc Real.exp 127 = (Real.exp 1) ^ 127 := by rw [← Real.exp_nat_mul]; norm_num
        _ < 3 ^ 127 := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by decide)
    have hlhs_le :
        ((2 * r + 1 : ℕ) : ℝ) ^ 5 * ((22 * r + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-(r : ℝ) / 125) ≤
        ((3 ^ 5 * 23 ^ 5 * (Nat.factorial 11) * 125 ^ 11 : ℕ) : ℝ) / (r : ℝ) := by
      calc ((2 * r + 1 : ℕ) : ℝ) ^ 5 * ((22 * r + 1 : ℕ) : ℝ) ^ 5 * Real.exp (-(r : ℝ) / 125)
          ≤ (3 * (r : ℝ)) ^ 5 * (23 * (r : ℝ)) ^ 5 *
              (((Nat.factorial 11 : ℕ) : ℝ) * 125 ^ 11 / (r : ℝ) ^ 11) := by
              exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) h2r 5)
                (pow_le_pow_left₀ (by positivity) h22r 5) (by positivity) (by positivity))
                hexp_inv (by positivity) (by positivity)
        _ = ((3 ^ 5 * 23 ^ 5 * (Nat.factorial 11) * 125 ^ 11 : ℕ) : ℝ) / (r : ℝ) := by
              push_cast; field_simp [hr_pos.ne']; ring
    have hrC_r : (16 * (3 ^ 5 * 23 ^ 5 * (Nat.factorial 11) * 125 ^ 11 : ℕ) * 3 ^ 127 : ℝ) < (r : ℝ) := by
      have h1 : Cconst < r := Nat.lt_of_succ_le hrC
      exact_mod_cast h1
    have hdiv_lt :
        ((3 ^ 5 * 23 ^ 5 * (Nat.factorial 11) * 125 ^ 11 : ℕ) : ℝ) / (r : ℝ) <
          1 / (8 * (3 : ℝ) ^ 127) := by
      rw [div_lt_div_iff₀ hr_pos (by positivity)]
      linarith
    have h3_le : 1 / (8 * (3 : ℝ) ^ 127) ≤ 1 / (8 * Real.exp 127) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hlhs_le.trans_lt (hdiv_lt.trans_le h3_le)
  have hSC_ge := card_simple_connected_ge r hr9
  have hH_pos : (0 : ℝ) < (Fintype.card (Pairing H) : ℝ) := by
    have hcardH : Fintype.card H = 2 * (11 * r) := by
      simp [H, HalfEdge, Fintype.card_prod, Fintype.card_fin]; ring
    have hm := card_pairing_mul (11 * r) hcardH
    have hne : 0 < Fintype.card (Pairing H) := by
      by_contra h0
      have hz : Fintype.card (Pairing H) = 0 := by omega
      rw [hz, zero_mul] at hm
      exact (Nat.factorial_pos _).ne' hm.symm
    exact_mod_cast hne
  have hlt_SC : (∑ f ∈ Balanced, ((BadF f).card : ℝ)) < (SC.card : ℝ) := by
    have h1 : ((2 * r + 1 : ℕ) : ℝ) ^ 5 * ((22 * r + 1 : ℕ) : ℝ) ^ 5 *
        Real.exp (-(r : ℝ) / 125) * (Fintype.card (Pairing H) : ℝ) <
        (1 / (8 * Real.exp 127)) * (Fintype.card (Pairing H) : ℝ) :=
      mul_lt_mul_of_pos_right hpoly_exp hH_pos
    have h2 : (1 / (8 * Real.exp 127)) * (Fintype.card (Pairing H) : ℝ) ≤ (SC.card : ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    exact hbad_sum_le.trans_lt (h1.trans_le h2)
  have hsum_swap :
      (∑ σ ∈ SC, (Balanced.filter fun f => σ ∈ BadF f).card : ℝ) < (SC.card : ℝ) := by
    have hle_sum :
        (∑ σ ∈ SC, (Balanced.filter fun f => σ ∈ BadF f).card : ℝ) ≤
        ∑ f ∈ Balanced, ((BadF f).card : ℝ) := by
      have hnat : ∑ σ ∈ SC, (Balanced.filter fun f => σ ∈ BadF f).card ≤
          ∑ f ∈ Balanced, (BadF f).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun f _ => ?_
        have : ∑ σ ∈ SC, (if σ ∈ BadF f then 1 else 0) = (SC ∩ BadF f).card := by
          rw [← Finset.card_filter]
          refine congrArg Finset.card (Finset.ext fun σ => by simp [Finset.mem_inter])
        calc ∑ σ ∈ SC, (if σ ∈ BadF f then 1 else 0)
            ≤ ∑ _σ ∈ BadF f, 1 := by
              rw [this, Finset.sum_const, smul_eq_mul, mul_one]
              exact Finset.card_le_card Finset.inter_subset_right
          _ = (BadF f).card := by simp
      exact_mod_cast hnat
    exact hle_sum.trans_lt hlt_SC
  have hex_good : ∃ σ ∈ SC, ∀ f ∈ Balanced, σ ∉ BadF f := by
    by_contra h
    push Not at h
    have hge : (SC.card : ℝ) ≤ ∑ σ ∈ SC, ((Balanced.filter fun f => σ ∈ BadF f).card : ℝ) := by
      have h1 : SC.card ≤ ∑ σ ∈ SC, (Balanced.filter fun f => σ ∈ BadF f).card := by
        have hcard_eq : SC.card = ∑ _σ ∈ SC, 1 := by simp
        rw [hcard_eq]
        refine Finset.sum_le_sum fun σ hσ => ?_
        obtain ⟨f, hf, hbad⟩ := h σ hσ
        exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hbad⟩⟩
      exact_mod_cast h1
    linarith
  rcases hex_good with ⟨σ, hσ, hgood⟩
  have hσ' := (Finset.mem_filter.mp hσ).2
  refine ⟨toGraph σ, hσ'.2, ?_, fun f hf => ?_⟩
  · have he := isSimple_edgeSet_ncard σ hσ'.1
    omega
  · have hnot : σ ∉ BadF f := hgood f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    simp only [BadF, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    rcases hnot with ⟨h, hh⟩
    refine ⟨h.1, (σ.1 h).1, ?_, hh⟩
    rw [adj_toGraph_iff]
    exact ⟨(hσ'.1.1 h).symm, h.2, by rw [show (h.1, h.2) = h from Prod.mk.eta]⟩

end Erdos1182

