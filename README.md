# Erdős Problem #1182: A Certified Upper Bound $F(n) < \frac{11}{2}n < 6n$

[![Verify Lean 4 Proof & Axiom Audit](https://github.com/sntntHb/erdos-1182-upper-bound/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/erdos-1182-upper-bound/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24689763.svg)](https://doi.org/10.5281/zenodo.24689763)

- **Zenodo Archive (v1.0.0):** [https://doi.org/10.5281/zenodo.24689763](https://doi.org/10.5281/zenodo.24689763) ([Record 24689763](https://zenodo.org/records/24689763))
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24689762](https://doi.org/10.5281/zenodo.24689762)

A **pure-Mathlib, machine-checked Lean 4 (`v4.33.1`) proof** establishing a new asymptotic upper bound on the $3$-good Ramsey edge threshold $F(n)$ in **Erdős Problem #1182**:

$$F(n) < \frac{11}{2}n < 6n \quad \text{for all sufficiently large } n.$$

This improves the previous best upper bound $F(n) < 50n$ due to Nikiforov and Rousseau (2009) (following Brandt 1996, $F(n) \le 84n$) and **resolves the upper bound half of Brandt's conjecture** ($2n < F(n) < 6n$, formalized in `formal-conjectures` as `Erdos1182.erdos_1182.variants.brandt_expects`).

> **Scope and Honesty Notice:** This repository resolves **only the upper bound** $F(n) < \frac{11}{2}n$ (and hence $F(n) < 6n$). **The conjectured lower bound $2n < F(n)$ remains OPEN**; the best known general lower bound in the literature is $\frac{17n + 1}{15} \le F(n)$ (Burr–Erdős–Faudree–Rousseau–Schelp, 1980).

---

## Main Theorems Verified in Lean 4

In [`Erdos1182/Main.lean`](Erdos1182/Main.lean):

```lean
theorem Erdos1182.erdos_1182_upper_eleven_halves :
    ∀ᶠ n : ℕ in Filter.atTop, 2 * Erdos1182.F n < 11 * n

theorem Erdos1182.erdos_1182_upper_six :
    ∀ᶠ n : ℕ in Filter.atTop, Erdos1182.F n < 6 * n
```

### Axiom Audit

Verified by [`Erdos1182/CheckAxioms.lean`](Erdos1182/CheckAxioms.lean):

```text
'Erdos1182.erdos_1182_upper_eleven_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1182.erdos_1182_upper_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Zero `sorry`**
- **Zero `native_decide`** (all certificate checking uses pure kernel `decide` over `ℕ`/`ℤ` arithmetic)
- **Zero custom axioms**

---

## Proof Overview

Let $G$ be a connected graph on $n$ vertices with $q = e(G)$ edges. A graph $G$ is *$3$-good* if $R(K_3, G) = 2n - 1$, and $F(n)$ is the largest integer $q \le \binom{n}{2}$ such that every connected $n$-vertex graph with at most $q$ edges is $3$-good.

1. **Balanced $C_5$ blow-up reduction ([`Erdos1182/Defs.lean`](Erdos1182/Defs.lean)):**
   Let $H_N$ (`c5Blowup N`) be the balanced $5$-cycle blow-up on $N = 2n - 1$ vertices. Since $H_N$ is triangle-free (`c5Blowup_triangleFree`), if $G$ fails to embed into $\overline{H_N}$, then $R(K_3, G) > 2n - 1$, so $G$ is not $3$-good and $F(n) < e(G)$ (`F_lt_of_non_triangleGood`). Any embedding $G \hookrightarrow \overline{H_N}$ induces a balanced $5$-coloring $f : V(G) \to \mathbb{Z}/5\mathbb{Z}$ with fiber sizes at most $\lfloor (2n+3)/5 \rfloor \le \frac{103}{256}(2r)$ (for $n \in \{2r, 2r+1\}$ and $r \ge 256$) that maps every edge of $G$ into the looped $5$-cycle $C_5^+$ (`C5Loop`).

2. **Certified dual-LP / branch-and-bound entropy bound ([`Erdos1182/LogBounds.lean`](Erdos1182/LogBounds.lean), [`Erdos1182/DualCertData.lean`](Erdos1182/DualCertData.lean), [`Erdos1182/DualCert.lean`](Erdos1182/DualCert.lean)):**
   For a $d$-regular configuration model with $d = 11$ on $2r$ vertices and a vertex color profile $\alpha \in \Delta_4$ ($\alpha_i = a_i / (2r) \le 103/256$), the first-moment generating-function bound for the probability that a uniform pairing maps all edges into $C_5^+$ is controlled by the variational functional
   $$\Phi_{11}(\alpha, u) = \sum_{i=0}^4 (-\alpha_i \ln \alpha_i) - 11 \sum_{i=0}^4 \alpha_i \ln u_i + \frac{11}{2} \ln Z(u, \alpha),$$
   where $Z(u, \alpha) = \sum_{i,j : C_5^+(i,j)} u_i u_j \alpha_i \alpha_j$. Using $D_5$-symmetry reduction, certified pure-integer $\ln$ bounds (`LogBounds.lean`), and a binary space-partition certificate tree (`certTree`, `cert_tree_ok` proved by `decide`), `dual_bound_on_polytope` establishes
   $$\forall \alpha \in \Delta_4 \text{ with } \alpha_i \le \frac{103}{256}, \quad \exists u > 0 \text{ s.t. } \Phi_{11}(\alpha, u) \le -\frac{1}{250}.$$
   *(Why $d = 11$ rather than $d = 10$:* on the polytope corner $\alpha = (\frac{103}{256}, \frac{103}{256}, \frac{50}{256}, 0, 0)$ supported on three consecutive vertices of $C_5^+$, $\inf_{u>0} \Phi_{10}(\alpha, u) > 0$, whereas $d = 11$ gives a uniform negative margin $-\frac{1}{250}$.)*

3. **Configuration model & switching lower bound ([`Erdos1182/ConfigModel.lean`](Erdos1182/ConfigModel.lean)):**
   Using double-counting and switching arguments (`card_loopHE_le20_ge`, `card_excess_le72900_ge`, `card_simple_ge`, `card_simple_connected_ge`), at least $\frac{1}{8 e^{127}}$ of all $11$-regular pairings on $2r$ vertices yield simple, connected $11$-regular graphs for $r \ge 10^9$. Combined with the multinomial first-moment bound (`exists_simple_connected_no_c5Loop`), for all sufficiently large $r$ there exists a simple, connected $11$-regular graph $G_{2r}$ on $2r$ vertices ($11r$ edges) admitting no balanced homomorphism into $C_5^+$.

4. **Even and odd $n$ ([`Erdos1182/Main.lean`](Erdos1182/Main.lean)):**
   - For $n = 2r$: $F(2r) < 11r = \frac{11}{2} n$.
   - For $n = 2r + 1$: `attachPendant` appends one degree-$1$ vertex to $G_{2r}$, preserving connectedness and the non-embedding property while using $11r + 1$ edges, so $2 \cdot F(2r+1) \le 2(11r) < 11(2r + 1)$.

---

## Repository Structure

| File | Description |
| --- | --- |
| [`Erdos1182/Defs.lean`](Erdos1182/Defs.lean) | `graphRamsey`, `IsTriangleGood`, `F`, `c5Blowup`, `C5Loop`, and `attachPendant` lemmas |
| [`Erdos1182/LogBounds.lean`](Erdos1182/LogBounds.lean) | Kernel-reducible `ℕ`/`ℤ` lower and upper bounds for `Real.log` (`logLoPair`, `logHiPair`) |
| [`Erdos1182/DualCertData.lean`](Erdos1182/DualCertData.lean) | Binary space-partition certificate tree (`certTree`) over the $5$-simplex |
| [`Erdos1182/DualCert.lean`](Erdos1182/DualCert.lean) | Soundness of `checkTreeInt`, `cert_tree_ok` (`by decide`), and `dual_bound_on_polytope` |
| [`Erdos1182/ConfigModel.lean`](Erdos1182/ConfigModel.lean) | Switching lower bound on simple connected $11$-regular graphs and multinomial first-moment argument |
| [`Erdos1182/Main.lean`](Erdos1182/Main.lean) | Top-level theorems `erdos_1182_upper_eleven_halves` and `erdos_1182_upper_six` |
| [`Erdos1182/CheckAxioms.lean`](Erdos1182/CheckAxioms.lean) | `#print axioms` verification script |
| [`paper/erdos1182_upper_bound.tex`](paper/erdos1182_upper_bound.tex) | Self-contained LaTeX write-up of the mathematical proof and Lean 4 formalization |

---

## Building and Verifying Locally

Requires Lean `v4.33.1` (`lean-toolchain`) and Mathlib `v4.33.1` (`lakefile.toml`).

```bash
lake build
lean Erdos1182/CheckAxioms.lean
```

Or compile the modules directly with `lean.exe` against a built Mathlib `v4.33.1` `LEAN_PATH` in topological order: `Defs` $\to$ `LogBounds`, `DualCertData` $\to$ `DualCert` $\to$ `ConfigModel` $\to$ `Main` $\to$ `CheckAxioms`.
