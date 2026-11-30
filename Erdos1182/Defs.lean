import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat

/-!
# Definitions and $C_5$ Blow-Up Reduction for Erdős Problem 1182

This module reproduces the exact definitions of `SimpleGraph.graphRamsey`,
`Erdos1182.IsTriangleGood`, and `Erdos1182.F` from `formal-conjectures`,
and establishes the reduction from non-3-goodness to the absence of balanced
homomorphisms into the looped $5$-cycle `C5Loop`.
-/

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos1182

open SimpleGraph

/-- A graph `G` on `n` vertices is *$3$-good* if `R(K_3, G) = 2n - 1`. -/
def IsTriangleGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G = 2 * n - 1

/-- $F(n)$: the largest $q \le \binom{n}{2}$ such that every connected graph on `n` vertices with
at most `q` edges is `3`-good. -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}

/-- The looped $5$-cycle on `Fin 5`, i.e. the complement of the $5$-cycle with all self-loops. -/
def C5Loop (i j : Fin 5) : Prop :=
  i = j ∨ (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

/-- Balanced $C_5$ blow-up graph on `Fin N`. -/
def c5Blowup (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := (u.val % 5 + 1) % 5 = v.val % 5 ∨ (v.val % 5 + 1) % 5 = u.val % 5
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

private lemma mod5_two_mul_inj :
    ∀ a b : Fin 5, (2 * a.val) % 5 = (2 * b.val) % 5 → a = b := by
  decide

private lemma mod5_c5loop :
    ∀ a b : Fin 5, (a.val + 1) % 5 ≠ b.val → (b.val + 1) % 5 ≠ a.val →
      (2 * a.val) % 5 = (2 * b.val) % 5 ∨
      ((2 * a.val) % 5 + 1) % 5 = (2 * b.val) % 5 ∨
      ((2 * b.val) % 5 + 1) % 5 = (2 * a.val) % 5 := by
  decide

lemma c5Blowup_triangleFree (N : ℕ) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsContained (c5Blowup N) := by
  rintro ⟨φ⟩
  have h01 : (c5Blowup N).Adj (φ 0) (φ 1) := φ.toHom.map_adj (by decide)
  have h12 : (c5Blowup N).Adj (φ 1) (φ 2) := φ.toHom.map_adj (by decide)
  have h02 : (c5Blowup N).Adj (φ 0) (φ 2) := φ.toHom.map_adj (by decide)
  dsimp [c5Blowup] at h01 h12 h02
  omega

lemma c5Blowup_fiber_card_le (N : ℕ) (r : Fin 5) :
    (Finset.univ.filter fun v : Fin N => (2 * v.val) % 5 = r.val).card ≤ (N + 4) / 5 := by
  let S := Finset.univ.filter fun v : Fin N => (2 * v.val) % 5 = r.val
  have hmap : ∀ v ∈ S, v.val / 5 ∈ Finset.range ((N + 4) / 5) := by
    intro v _
    rw [Finset.mem_range]
    have hv : v.val < N := v.isLt
    omega
  have hinj : Set.InjOn (fun v : Fin N => v.val / 5) (S : Set (Fin N)) := by
    intro u hu v hv huv
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    dsimp only at huv
    have hu2 : (2 * (u.val % 5)) % 5 = r.val := by
      simpa [Nat.mul_mod] using hu
    have hv2 : (2 * (v.val % 5)) % 5 = r.val := by
      simpa [Nat.mul_mod] using hv
    have huvFin : (⟨u.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩ :=
      mod5_two_mul_inj _ _ (hu2.trans hv2.symm)
    have huv5 : u.val % 5 = v.val % 5 := congrArg Fin.val huvFin
    have hdu := Nat.div_add_mod u.val 5
    have hdv := Nat.div_add_mod v.val 5
    ext
    omega
  simpa [S] using Finset.card_le_card_of_injOn (fun v : Fin N => v.val / 5) hmap hinj

lemma not_isContained_compl_c5Blowup {m N : ℕ} (G : SimpleGraph (Fin m))
    (hno : ¬ ∃ f : Fin m → Fin 5,
      (∀ i : Fin 5, (Finset.univ.filter fun v : Fin m => f v = i).card ≤ (N + 4) / 5) ∧
      (∀ u v : Fin m, G.Adj u v → C5Loop (f u) (f v))) :
    ¬ G.IsContained (c5Blowup N)ᶜ := by
  rintro ⟨φ⟩
  apply hno
  let f : Fin m → Fin 5 := fun v => ⟨(2 * (φ v).val) % 5, Nat.mod_lt _ (by decide)⟩
  refine ⟨f, ?_, ?_⟩
  · intro i
    have hinj : Set.InjOn (fun v : Fin m => φ v)
        (Finset.univ.filter fun v : Fin m => f v = i : Finset (Fin m)) := by
      intro u _ v _ huv
      exact φ.injective huv
    have hmap : ∀ v ∈ (Finset.univ.filter fun v : Fin m => f v = i),
        φ v ∈ (Finset.univ.filter fun w : Fin N => (2 * w.val) % 5 = i.val) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f] at hv ⊢
      simpa using congrArg Fin.val hv
    exact (Finset.card_le_card_of_injOn (fun v => φ v) hmap hinj).trans
      (c5Blowup_fiber_card_le N i)
  · intro u v huv
    have hadj : (c5Blowup N)ᶜ.Adj (φ u) (φ v) := φ.toHom.map_adj huv
    rw [SimpleGraph.compl_adj] at hadj
    rcases hadj with ⟨_, hnot⟩
    dsimp [c5Blowup] at hnot
    push Not at hnot
    have hloop := mod5_c5loop
      ⟨(φ u).val % 5, Nat.mod_lt _ (by decide)⟩
      ⟨(φ v).val % 5, Nat.mod_lt _ (by decide)⟩ hnot.1 hnot.2
    dsimp [C5Loop, f]
    rw [Fin.ext_iff]
    simpa [Nat.mul_mod] using hloop

lemma not_triangleGood_of_not_isContained {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.IsContained (c5Blowup (2 * n - 1))ᶜ) : ¬ IsTriangleGood G := by
  intro hgood
  unfold IsTriangleGood SimpleGraph.graphRamsey at hgood
  set S : Set ℕ := { k : ℕ | ∀ C : SimpleGraph (Fin k),
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ }
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hgood
    simp only [Nat.sInf_empty] at hgood
    omega
  have hmem : 2 * n - 1 ∈ S := by
    rw [← hgood]
    exact Nat.sInf_mem hne
  rcases hmem (c5Blowup (2 * n - 1)) with hK3 | hG
  · exact c5Blowup_triangleFree (2 * n - 1) hK3
  · exact hnot hG

lemma F_lt_of_non_triangleGood {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (hpos : 0 < G.edgeSet.ncard)
    (hnot : ¬ G.IsContained (c5Blowup (2 * n - 1))ᶜ) :
    F n < G.edgeSet.ncard := by
  have hbad : ¬ IsTriangleGood G := not_triangleGood_of_not_isContained hn G hnot
  by_contra hle
  push Not at hle
  set S : Set ℕ := {q : ℕ | q ≤ n.choose 2 ∧
    ∀ H : SimpleGraph (Fin n), H.Connected → H.edgeSet.ncard ≤ q → IsTriangleGood H}
  by_cases hne : S.Nonempty
  · have hmem : F n ∈ S := Nat.sSup_mem hne ⟨n.choose 2, fun p hp => hp.1⟩
    exact hbad (hmem.2 G hconn hle)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hF0 : F n = 0 := by
      unfold F
      change sSup S = 0
      rw [hne]
      simp
    omega

/-- Attach a pendant vertex `Fin.last m` to vertex `0` of `G₀ : SimpleGraph (Fin m)`. -/
def attachPendant {m : ℕ} (hm : 1 ≤ m) (G₀ : SimpleGraph (Fin m)) :
    SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    (∃ (hu : u.val < m) (hv : v.val < m), G₀.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
    (u.val = m ∧ v.val = 0) ∨ (u.val = 0 ∧ v.val = m)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hv, hu, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, _, hadj⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G₀.loopless.irrefl ⟨u.val, hu⟩ hadj
    · omega
    · omega⟩

lemma attachPendant_connected {m : ℕ} (hm : 1 ≤ m) {G₀ : SimpleGraph (Fin m)}
    (hconn : G₀.Connected) : (attachPendant hm G₀).Connected := by
  have : Nonempty (Fin (m + 1)) := ⟨0⟩
  constructor
  let emb : G₀ →g attachPendant hm G₀ :=
    { toFun := fun v => ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩
      map_rel' := fun hadj => Or.inl ⟨_, _, hadj⟩ }
  have hreach0 : ∀ v : Fin (m + 1),
      (attachPendant hm G₀).Reachable ⟨0, Nat.lt_succ_of_lt hm⟩ v := by
    intro v
    by_cases hv : v.val < m
    · exact (hconn.preconnected ⟨0, hm⟩ ⟨v.val, hv⟩).map emb
    · have hvm : v = Fin.last m := by
        ext
        have hlt := v.isLt
        simp only [Fin.val_last]
        omega
      rw [hvm]
      exact SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, by simp [Fin.last]⟩))
  intro u v
  exact (hreach0 u).symm.trans (hreach0 v)

lemma attachPendant_not_isContained {m N : ℕ} (hm : 1 ≤ m) {G₀ : SimpleGraph (Fin m)}
    (hnot : ¬ G₀.IsContained (c5Blowup N)ᶜ) :
    ¬ (attachPendant hm G₀).IsContained (c5Blowup N)ᶜ := by
  rintro ⟨φ⟩
  apply hnot
  refine ⟨⟨⟨fun v => φ (Fin.castSucc v), ?_⟩, ?_⟩⟩
  · intro u v hadj
    exact φ.toHom.map_adj (Or.inl ⟨u.isLt, v.isLt, hadj⟩)
  · intro u v huv
    exact Fin.castSucc_injective m (φ.injective huv)

lemma attachPendant_edgeSet_ncard {m : ℕ} (hm : 1 ≤ m) (G₀ : SimpleGraph (Fin m)) :
    (attachPendant hm G₀).edgeSet.ncard = G₀.edgeSet.ncard + 1 := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let e0 : Sym2 (Fin (m + 1)) := s(⟨0, Nat.lt_succ_of_lt hm⟩, Fin.last m)
  let f : Sym2 (Fin m) → Sym2 (Fin (m + 1)) := Sym2.map (fun v => Fin.castSucc v)
  have hf_inj : Function.Injective f := Sym2.map.injective (Fin.castSucc_injective m)
  have hpart : (attachPendant hm G₀).edgeFinset = insert e0 (G₀.edgeFinset.image f) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_insert, Finset.mem_image, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, e0, f]
    constructor
    · intro hadj
      rcases hadj with ⟨hu, hv, h0⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · right
        refine ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), h0, ?_⟩
        simp [Fin.castSucc]
      · left
        rw [Sym2.eq_iff]
        right
        constructor <;> ext <;> simp [hu, hv, Fin.last]
      · left
        rw [Sym2.eq_iff]
        left
        constructor <;> ext <;> simp [hu, hv, Fin.last]
    · rintro (he | ⟨e', he', heq⟩)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, by simp [Fin.last]⟩)
        · exact Or.inr (Or.inl ⟨by simp [Fin.last], rfl⟩)
      · induction e' using Sym2.ind with | _ a b =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hua : u.val = a.val := (congrArg Fin.val ha).symm
          have hvb : v.val = b.val := (congrArg Fin.val hb).symm
          have ha' : (⟨u.val, by omega⟩ : Fin m) = a := Fin.ext hua
          have hb' : (⟨v.val, by omega⟩ : Fin m) = b := Fin.ext hvb
          refine Or.inl ⟨by omega, by omega, ?_⟩
          rw [ha', hb']
          exact he'
        · have hub : u.val = b.val := (congrArg Fin.val hb).symm
          have hva : v.val = a.val := (congrArg Fin.val ha).symm
          have hb' : (⟨u.val, by omega⟩ : Fin m) = b := Fin.ext hub
          have ha' : (⟨v.val, by omega⟩ : Fin m) = a := Fin.ext hva
          refine Or.inl ⟨by omega, by omega, ?_⟩
          rw [hb', ha']
          exact he'.symm
  have he0_not : e0 ∉ G₀.edgeFinset.image f := by
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨e', _, he'⟩
    induction e' using Sym2.ind with | _ a b =>
    simp only [f, Sym2.map_mk, e0, Sym2.eq_iff] at he'
    rcases he' with ⟨_, hb⟩ | ⟨ha, _⟩
    · have := congrArg Fin.val hb
      simp [Fin.castSucc, Fin.last] at this
      omega
    · have := congrArg Fin.val ha
      simp [Fin.castSucc, Fin.last] at this
      omega
  rw [hpart, Finset.card_insert_of_notMem he0_not, Finset.card_image_of_injective _ hf_inj, add_comm]

end Erdos1182
