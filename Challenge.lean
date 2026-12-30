/-
Copyright 2025-2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

/-- A finite set of edges `M` is a *matching* of `G` if every element of `M` is
an edge of `G` and any two edges of `M` are equal or share no vertex (no vertex
is covered twice). -/
def IsEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : α, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- A matching `M` of `G` is *maximal* if no further edge of `G` can be added to
`M` while keeping the matching property. -/
def IsMaximalEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  G.IsEdgeMatching M ∧
    ∀ e ∈ G.edgeSet, e ∉ M → ¬ G.IsEdgeMatching (insert e M)

/-- The *saturation number* `μ*(G)` (also called the lower matching number): the
minimum number of edges in a maximal matching of `G`. -/
noncomputable def saturationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), G.IsMaximalEdgeMatching M ∧ M.card = n}

end SimpleGraph

open SimpleGraph

namespace Arxiv.«1906.10420»

/-- Every finite $d$-regular graph has a dominating set of size at most its minimum
maximal matching size. -/
def DominationBound (d : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
    G.dominationNumber ≤ G.saturationNumber

open scoped Classical in
/-- Afrasyab's Theorem 1 gives a 50-vertex connected cubic graph with domination number 16
and edge domination number 15. -/
theorem cubic_counterexample : ∃ G : SimpleGraph (Fin 50), G.Connected ∧ G.IsRegularOfDegree 3 ∧
    G.dominationNumber = 16 ∧ G.saturationNumber = 15 := by
  sorry

/-- The universal inequality in Conjecture 1 of Baste et al. fails already at degree three. -/
theorem conjecture_one : ¬ (∀ d : ℕ, 1 ≤ d → DominationBound d) := by
  sorry

end Arxiv.«1906.10420»
