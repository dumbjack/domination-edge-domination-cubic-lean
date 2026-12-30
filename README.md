# Domination vs. Edge Domination in Regular Graphs: 50-Vertex Cubic Counterexample (Lean 4 Formalization)

## 1. Overview & Motivation

Baste, Fürst, Henning, Mohr, and Rautenbach (`arXiv:1906.10420`, *Discrete Applied Mathematics* 2020, Conjecture 1) conjectured that every $d$-regular finite graph $G$ ($d \ge 1$) satisfies
$$\gamma(G) \le \gamma_e(G),$$
where $\gamma(G)$ is the domination number (`SimpleGraph.dominationNumber`) and $\gamma_e(G)$ is the edge domination number, equivalently the minimum cardinality of a maximal matching (`SimpleGraph.saturationNumber`).

In September 2026, Koyar Afrasyab (`arXiv:2609.10783`, Theorem 1) disproved this conjecture already at degree $d = 3$ by proving that a 50-vertex connected 3-regular formula-incidence graph $G_{50}$ satisfies $\gamma(G_{50}) = 16 > 15 = \gamma_e(G_{50})$. Combined with Gupta (`arXiv:2608.22498`), who proved the inequality for all $d \ge 7$ and all cubic graphs on at most 48 vertices, $G_{50}$ is order-minimal among cubic counterexamples.

This repository provides a self-contained, zero-`sorry`, zero-`native_decide` Lean 4 formalization of both `Arxiv1906_10420.cubic_counterexample` and `Arxiv1906_10420.conjecture_one` (adapted from `Arxiv.«1906.10420».*` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/19dd774b02652d577ab04cda37736f19dd5acadc/FormalConjectures/Arxiv/1906.10420/Domination.lean) with canonical Lean identifier namespace for Palomar `leanexport` compatibility).

## 2. Main Results & Theorem Inventory

| Lean Declaration | Mathematical Statement | Upstream Alignment | Status |
|---|---|---|---|
| `Arxiv1906_10420.cubic_counterexample` | `∃ G : SimpleGraph (Fin 50), G.Connected ∧ G.IsRegularOfDegree 3 ∧ G.dominationNumber = 16 ∧ G.saturationNumber = 15` | **EXACT** (`FormalConjectures/Arxiv/1906.10420/Domination.lean` @ `19dd774b02652d577ab04cda37736f19dd5acadc`; canonical namespace) | Proved (0 `sorry`, standard axioms only) |
| `Arxiv1906_10420.conjecture_one` | `¬ (∀ d : ℕ, 1 ≤ d → DominationBound d)` | **EXACT** (`FormalConjectures/Arxiv/1906.10420/Domination.lean` @ `19dd774b02652d577ab04cda37736f19dd5acadc`; canonical namespace) | Proved (0 `sorry`, standard axioms only) |

Key supporting definitions and lemmas in `Solution.lean` (under `private` namespace `CubicCounterexample`):
- `G50`, `G50_connected`, `G50_regular`: concrete 50-vertex cubic formula-incidence graph (30 literal vertices `0..29` in 15 variable pairs plus 20 clause vertices `30..49`), BFS parent-tree connectivity proof, and 3-regularity proof.
- `M15`, `M15_card`, `M15_isMaximal`, `G50_edge_card`, `touch_card_le_five`, `maximal_matching_card_ge_15`, `G50_saturationNumber`: proves $\gamma_e(G_{50}) = 15$ via the 15-edge pair matching (upper bound) and a general cubic double-counting bound $5|M| \ge |E| = 75$ (lower bound).
- `D16`, `D16_card`, `D16_isDominating`: explicit 16-vertex dominating set proving $\gamma(G_{50}) \le 16$.
- `DomCert`, `checkCert`, `dual_double_count`, `checkCert_sound`, `subCert_0..subCert_15`, `no_dom15`, `G50_dominationNumber`: proves $\gamma(G_{50}) \ge 16$ via a 523-node binary branch-and-bound proof tree with exact integer dual packing certificates at the leaves, verified purely in the Lean 4 kernel (`by rfl`, zero `native_decide`).

## 3. Repository Structure

```text
.
├── Challenge.lean                      # Verbatim upstream problem statements & definitions (retains sorry)
├── Solution.lean                       # Complete self-contained Lean 4 proof (0 sorry, 0 custom axioms)
├── comparator.json                     # Palomar comparator configuration (6-key whitelist)
├── formalization.yaml                  # Machine-readable metadata (v0.4)
├── lakefile.toml                       # Lake project configuration
├── lean-toolchain                      # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── lake-manifest.json                  # Pinned Mathlib revision (fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
├── LICENSE                             # Apache-2.0 license
├── README.md                           # Project documentation (this file)
└── .github/workflows/palomar-preflight.yml  # Official Palomar Preflight verification workflow
```

## 4. Upstream Statement Alignment

- **Upstream repository**: `google-deepmind/formal-conjectures`
- **Upstream file**: [`FormalConjectures/Arxiv/1906.10420/Domination.lean`](https://github.com/google-deepmind/formal-conjectures/blob/19dd774b02652d577ab04cda37736f19dd5acadc/FormalConjectures/Arxiv/1906.10420/Domination.lean)
- **Pinned upstream commit**: `19dd774b02652d577ab04cda37736f19dd5acadc`
- **Alignment status**: **EXACT** — `Challenge.lean` reproduces `SimpleGraph.IsDominating`, `SimpleGraph.IsNDominatingSet`, `SimpleGraph.dominationNumber`, `SimpleGraph.IsEdgeMatching`, `SimpleGraph.IsMaximalEdgeMatching`, `SimpleGraph.saturationNumber`, `DominationBound`, `cubic_counterexample`, and `conjecture_one` verbatim from upstream, renaming only the guillemet-escaped namespace `Arxiv.«1906.10420»` to the canonical Lean identifier `Arxiv1906_10420` so `leanexport` / Palomar Comparator can decode the declaration names. `Solution.lean` does not import `Challenge` and proves the exact same declaration types in namespace `Arxiv1906_10420`.

## 5. Mathematical Proof Architecture

1. **Graph construction (`G50`)**: Vertices `0..29` represent the 30 signed literals of 15 Boolean variables paired by edges $\{2j, 2j+1\}$ ($0 \le j < 15$), and vertices `30..49` represent 20 3-clauses in which each signed literal appears exactly twice. Every vertex has degree 3 (75 edges total).
2. **Connectivity (`G50_connected`)**: A BFS spanning tree rooted at vertex `0` stores parent pointers and strictly decreasing distances (`bfsParent`, `bfsDist`), proving every vertex reaches `0` by well-founded induction on distance.
3. **Edge domination / saturation number (`G50_saturationNumber`)**:
   - *Upper bound* ($\gamma_e(G_{50}) \le 15$): The 15 variable-pair edges $M_{15} = \{\{2j, 2j+1\} : 0 \le j < 15\}$ form a matching whose 20 unsaturated vertices are the clause vertices `30..49`, which induce an independent set (`adj_has_lit`). Hence $M_{15}$ is maximal.
   - *Lower bound* ($\gamma_e(G_{50}) \ge 15$): By the handshaking lemma, $|E(G_{50})| = 75$. Each edge $e' = \{a,b\}$ touches at most $\deg(a) + \deg(b) - 1 = 5$ edges of $G_{50}$ (including itself). Since every edge of $G_{50}$ must touch at least one edge of any maximal matching $M$, $75 \le 5|M|$, so $|M| \ge 15$.
4. **Domination number (`G50_dominationNumber`)**:
   - *Upper bound* ($\gamma(G_{50}) \le 16$): The explicit 16-vertex set $D_{16} = \{0, 2, 5, 7, 8, 13, 15, 30, 31, 32, 33, 35, 37, 42, 46, 48\}$ dominates all 50 vertices.
   - *Lower bound* ($\gamma(G_{50}) \ge 16$): Rather than brute-forcing 700,000+ nodes, we certify the absence of any dominating set of size $\le 15$ via a **523-node binary branch-and-bound proof tree** (`DomCert`) with four rules:
     - `dead w`: an undominated vertex $w$ has all 4 closed neighbors forbidden;
     - `unit w v sub`: an undominated vertex $w$ has a unique non-forbidden closed neighbor $v$, forcing $v \in D$;
     - `branch v inc exc`: binary case split on $v \in D$ vs. $v \notin D$;
     - `dual D_div y`: an exact integer packing certificate $(D_{\mathrm{div}}, y)$ assigning nonnegative integer weights $y_u$ to undominated vertices such that $\sum_{u \in N[v]} y_u \le D_{\mathrm{div}}$ for every non-forbidden vertex $v$ while $\sum y_u > D_{\mathrm{div}} \cdot \mathrm{rem}$. Double counting (`dual_double_count`) yields $D_{\mathrm{div}} \cdot \mathrm{rem} < \sum y_u \le D_{\mathrm{div}} |D| \le D_{\mathrm{div}} \cdot \mathrm{rem}$, a contradiction.
   - The tree is split into 16 subtrees at depth $\le 4$, each checked purely by kernel reduction (`by rfl`), with zero `native_decide`.
5. **Disproof of Conjecture 1 (`conjecture_one`)**: Specializing `DominationBound 3` to $G_{50}$ gives $16 \le 15$, contradiction.

## 6. Build & Verification Instructions

### Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.36.0` (managed automatically by `elan`)
- Mathlib commit: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

### Build and Axiom Check

```bash
lake build Challenge Solution
lake env lean --stdin << 'EOF'
import Solution
#print axioms Arxiv1906_10420.cubic_counterexample
#print axioms Arxiv1906_10420.conjecture_one
EOF
```

Expected axiom output:
```text
'Arxiv1906_10420.cubic_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arxiv1906_10420.conjecture_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Verification Status & Axiom Audit

- **Sorry count (`Solution.lean`)**: `0` (`Challenge.lean` intentionally retains `sorry` for Palomar comparator verification)
- **Axioms used**: `[propext, Classical.choice, Quot.sound]` only (no `Lean.ofReduceBool`, no `native_decide`, no custom axioms)
- **Build check**: `lake build Challenge Solution` completes in ~32s with 0 errors and 0 warnings
- **Automated Preflight**: Verified via Official Palomar Preflight (`.github/workflows/palomar-preflight.yml`, `PalomarRegistry/PalomarSubmission@e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`)

## 8. Prior Art & Scope Distinction

- The statement file `FormalConjectures/Arxiv/1906.10420/Domination.lean` was added to `google-deepmind/formal-conjectures` in PR #8544 with `sorry` on `cubic_counterexample` (and `conjecture_one` depending on it). No prior Lean 4 formalization of `Arxiv.«1906.10420».cubic_counterexample` or `Arxiv.«1906.10420».conjecture_one` existed at upstream commit `19dd774b02652d577ab04cda37736f19dd5acadc`.
- The remaining open theorem `conjecture_one.variants.degrees_four_to_six` (for $d \in \{4, 5, 6\}$) is out of scope and remains open in the literature.

## 9. References

1. Koyar Afrasyab, *A 50-Vertex Cubic Counterexample to the Domination-versus-Edge-Domination Conjecture*, `arXiv:2609.10783` (2026), Theorem 1. https://arxiv.org/abs/2609.10783
2. Julien Baste, Maximilian Fürst, Michael A. Henning, Elena Mohr, and Dieter Rautenbach, *Domination versus edge domination*, Discrete Applied Mathematics **285** (2020), 343–349; `arXiv:1906.10420`. https://arxiv.org/abs/1906.10420
3. Chakshu Gupta, *Domination versus edge domination in regular graphs of degree at least seven*, `arXiv:2608.22498` (2026). https://arxiv.org/abs/2608.22498
4. Google DeepMind, *Formal Conjectures* (`FormalConjectures/Arxiv/1906.10420/Domination.lean`, commit `19dd774b02652d577ab04cda37736f19dd5acadc`), https://github.com/google-deepmind/formal-conjectures/blob/19dd774b02652d577ab04cda37736f19dd5acadc/FormalConjectures/Arxiv/1906.10420/Domination.lean.

## 10. Attribution & AI Disclosure

- **Author & Maintainer**: 洪浩淼 (Hong Haomiao) / [`dumbjack`](https://github.com/dumbjack)
- **AI Assistance Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License

This project is licensed under the **Apache License 2.0** — see the [LICENSE](LICENSE) file for details.
