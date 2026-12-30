/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 洪浩淼 (Hong Haomiao).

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

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
@[expose]
public def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
public structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
@[expose]
public noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

/-- A finite set of edges `M` is a *matching* of `G` if every element of `M` is
an edge of `G` and any two edges of `M` are equal or share no vertex (no vertex
is covered twice). -/
@[expose]
public def IsEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : α, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- A matching `M` of `G` is *maximal* if no further edge of `G` can be added to
`M` while keeping the matching property. -/
@[expose]
public def IsMaximalEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  G.IsEdgeMatching M ∧
    ∀ e ∈ G.edgeSet, e ∉ M → ¬ G.IsEdgeMatching (insert e M)

/-- The *saturation number* `μ*(G)` (also called the lower matching number): the
minimum number of edges in a maximal matching of `G`. -/
@[expose]
public noncomputable def saturationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), G.IsMaximalEdgeMatching M ∧ M.card = n}

end SimpleGraph

open SimpleGraph

namespace Arxiv.«1906.10420»

/-- Every finite $d$-regular graph has a dominating set of size at most its minimum
maximal matching size. -/
@[expose]
public def DominationBound (d : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
    G.dominationNumber ≤ G.saturationNumber

namespace CubicCounterexample

/-! ### 1. The 50-Vertex Formula-Incidence Cubic Graph (Afrasyab 2026) -/

private def adjNat : Nat → List Nat
  | 0 => [1, 38, 49]
  | 1 => [0, 30, 32]
  | 2 => [3, 40, 45]
  | 3 => [2, 33, 35]
  | 4 => [5, 35, 46]
  | 5 => [4, 36, 41]
  | 6 => [7, 31, 42]
  | 7 => [6, 39, 44]
  | 8 => [9, 34, 49]
  | 9 => [8, 36, 38]
  | 10 => [11, 34, 37]
  | 11 => [10, 33, 49]
  | 12 => [13, 39, 45]
  | 13 => [12, 43, 44]
  | 14 => [15, 42, 43]
  | 15 => [14, 40, 47]
  | 16 => [17, 32, 36]
  | 17 => [16, 30, 41]
  | 18 => [19, 31, 48]
  | 19 => [18, 42, 47]
  | 20 => [21, 30, 38]
  | 21 => [20, 41, 46]
  | 22 => [23, 37, 40]
  | 23 => [22, 47, 48]
  | 24 => [25, 31, 44]
  | 25 => [24, 43, 48]
  | 26 => [27, 32, 46]
  | 27 => [26, 33, 45]
  | 28 => [29, 37, 39]
  | 29 => [28, 34, 35]
  | 30 => [1, 17, 20]
  | 31 => [6, 18, 24]
  | 32 => [1, 16, 26]
  | 33 => [3, 11, 27]
  | 34 => [8, 10, 29]
  | 35 => [3, 4, 29]
  | 36 => [5, 9, 16]
  | 37 => [10, 22, 28]
  | 38 => [0, 9, 20]
  | 39 => [7, 12, 28]
  | 40 => [2, 15, 22]
  | 41 => [5, 17, 21]
  | 42 => [6, 14, 19]
  | 43 => [13, 14, 25]
  | 44 => [7, 13, 24]
  | 45 => [2, 12, 27]
  | 46 => [4, 21, 26]
  | 47 => [15, 19, 23]
  | 48 => [18, 23, 25]
  | 49 => [0, 8, 11]
  | _ => []

private def closedNbrNat : Nat → List Nat
  | 0 => [0, 1, 38, 49]
  | 1 => [0, 1, 30, 32]
  | 2 => [2, 3, 40, 45]
  | 3 => [2, 3, 33, 35]
  | 4 => [4, 5, 35, 46]
  | 5 => [4, 5, 36, 41]
  | 6 => [6, 7, 31, 42]
  | 7 => [6, 7, 39, 44]
  | 8 => [8, 9, 34, 49]
  | 9 => [8, 9, 36, 38]
  | 10 => [10, 11, 34, 37]
  | 11 => [10, 11, 33, 49]
  | 12 => [12, 13, 39, 45]
  | 13 => [12, 13, 43, 44]
  | 14 => [14, 15, 42, 43]
  | 15 => [14, 15, 40, 47]
  | 16 => [16, 17, 32, 36]
  | 17 => [16, 17, 30, 41]
  | 18 => [18, 19, 31, 48]
  | 19 => [18, 19, 42, 47]
  | 20 => [20, 21, 30, 38]
  | 21 => [20, 21, 41, 46]
  | 22 => [22, 23, 37, 40]
  | 23 => [22, 23, 47, 48]
  | 24 => [24, 25, 31, 44]
  | 25 => [24, 25, 43, 48]
  | 26 => [26, 27, 32, 46]
  | 27 => [26, 27, 33, 45]
  | 28 => [28, 29, 37, 39]
  | 29 => [28, 29, 34, 35]
  | 30 => [1, 17, 20, 30]
  | 31 => [6, 18, 24, 31]
  | 32 => [1, 16, 26, 32]
  | 33 => [3, 11, 27, 33]
  | 34 => [8, 10, 29, 34]
  | 35 => [3, 4, 29, 35]
  | 36 => [5, 9, 16, 36]
  | 37 => [10, 22, 28, 37]
  | 38 => [0, 9, 20, 38]
  | 39 => [7, 12, 28, 39]
  | 40 => [2, 15, 22, 40]
  | 41 => [5, 17, 21, 41]
  | 42 => [6, 14, 19, 42]
  | 43 => [13, 14, 25, 43]
  | 44 => [7, 13, 24, 44]
  | 45 => [2, 12, 27, 45]
  | 46 => [4, 21, 26, 46]
  | 47 => [15, 19, 23, 47]
  | 48 => [18, 23, 25, 48]
  | 49 => [0, 8, 11, 49]
  | _ => []

private def covMask : Nat → Nat
  | 0 => 563224831328259
  | 1 => 5368709123
  | 2 => 36283883716620
  | 3 => 42949672972
  | 4 => 70403103916080
  | 5 => 2267742732336
  | 6 => 4400193994944
  | 7 => 18141941858496
  | 8 => 562967133291264
  | 9 => 343597384448
  | 10 => 154618825728
  | 11 => 562958543358976
  | 12 => 35734127915008
  | 13 => 26388279078912
  | 14 => 13194139582464
  | 15 => 141837000032256
  | 16 => 73014640640
  | 17 => 2200097193984
  | 18 => 281477124980736
  | 19 => 145135535652864
  | 20 => 275954794496
  | 21 => 72567770578944
  | 22 => 1236963164160
  | 23 => 422212477648896
  | 24 => 17594383859712
  | 25 => 290271120064512
  | 26 => 70373240471552
  | 27 => 35193163350016
  | 28 => 688000073728
  | 29 => 52344913920
  | 30 => 1074921474
  | 31 => 2164523072
  | 32 => 4362141698
  | 33 => 8724154376
  | 34 => 17716741376
  | 35 => 34896609304
  | 36 => 68719542816
  | 37 => 137711584256
  | 38 => 274878956033
  | 39 => 550024253568
  | 40 => 1099515854852
  | 41 => 2199025483808
  | 42 => 4398047051840
  | 43 => 8796126601216
  | 44 => 17592202829952
  | 45 => 35184506310660
  | 46 => 70368813383696
  | 47 => 140737497300992
  | 48 => 281475018915840
  | 49 => 562949953423617
  | _ => 0

private def adjBool (u v : Fin 50) : Bool :=
  (adjNat u.val).contains v.val

private def G50 : SimpleGraph (Fin 50) where
  Adj u v := adjBool u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 50, adjBool u v = true → adjBool v u = true := by decide
    exact fun u v huv => h u v huv⟩
  loopless := ⟨by
    have h : ∀ u : Fin 50, adjBool u u ≠ true := by decide
    exact fun u hu => h u hu⟩

private instance : DecidableRel G50.Adj := fun u v =>
  inferInstanceAs (Decidable (adjBool u v = true))

/-! ### 2. Connectedness and 3-Regularity -/

private def bfsParent : Nat → Fin 50
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨33, by decide⟩
  | 4 => ⟨46, by decide⟩
  | 5 => ⟨36, by decide⟩
  | 6 => ⟨7, by decide⟩
  | 7 => ⟨39, by decide⟩
  | 8 => ⟨49, by decide⟩
  | 9 => ⟨38, by decide⟩
  | 10 => ⟨11, by decide⟩
  | 11 => ⟨49, by decide⟩
  | 12 => ⟨45, by decide⟩
  | 13 => ⟨12, by decide⟩
  | 14 => ⟨15, by decide⟩
  | 15 => ⟨40, by decide⟩
  | 16 => ⟨32, by decide⟩
  | 17 => ⟨30, by decide⟩
  | 18 => ⟨48, by decide⟩
  | 19 => ⟨47, by decide⟩
  | 20 => ⟨38, by decide⟩
  | 21 => ⟨20, by decide⟩
  | 22 => ⟨37, by decide⟩
  | 23 => ⟨22, by decide⟩
  | 24 => ⟨44, by decide⟩
  | 25 => ⟨48, by decide⟩
  | 26 => ⟨32, by decide⟩
  | 27 => ⟨26, by decide⟩
  | 28 => ⟨29, by decide⟩
  | 29 => ⟨34, by decide⟩
  | 30 => ⟨1, by decide⟩
  | 31 => ⟨6, by decide⟩
  | 32 => ⟨1, by decide⟩
  | 33 => ⟨11, by decide⟩
  | 34 => ⟨8, by decide⟩
  | 35 => ⟨29, by decide⟩
  | 36 => ⟨9, by decide⟩
  | 37 => ⟨10, by decide⟩
  | 38 => ⟨0, by decide⟩
  | 39 => ⟨28, by decide⟩
  | 40 => ⟨22, by decide⟩
  | 41 => ⟨17, by decide⟩
  | 42 => ⟨6, by decide⟩
  | 43 => ⟨13, by decide⟩
  | 44 => ⟨13, by decide⟩
  | 45 => ⟨27, by decide⟩
  | 46 => ⟨26, by decide⟩
  | 47 => ⟨23, by decide⟩
  | 48 => ⟨23, by decide⟩
  | 49 => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩

private def bfsDist : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 4
  | 4 => 5
  | 5 => 4
  | 6 => 8
  | 7 => 7
  | 8 => 2
  | 9 => 2
  | 10 => 3
  | 11 => 2
  | 12 => 6
  | 13 => 7
  | 14 => 8
  | 15 => 7
  | 16 => 3
  | 17 => 3
  | 18 => 8
  | 19 => 8
  | 20 => 2
  | 21 => 3
  | 22 => 5
  | 23 => 6
  | 24 => 9
  | 25 => 8
  | 26 => 3
  | 27 => 4
  | 28 => 5
  | 29 => 4
  | 30 => 2
  | 31 => 9
  | 32 => 2
  | 33 => 3
  | 34 => 3
  | 35 => 5
  | 36 => 3
  | 37 => 4
  | 38 => 1
  | 39 => 6
  | 40 => 6
  | 41 => 4
  | 42 => 9
  | 43 => 8
  | 44 => 8
  | 45 => 5
  | 46 => 4
  | 47 => 7
  | 48 => 7
  | 49 => 1
  | _ => 0

private lemma bfs_step (v : Fin 50) (hv : v.val ≠ 0) :
    G50.Adj v (bfsParent v.val) ∧ bfsDist (bfsParent v.val).val < bfsDist v.val := by
  revert v hv
  decide

private lemma reachable_zero_aux : ∀ d : Nat, ∀ v : Fin 50, bfsDist v.val = d →
    G50.Reachable v ⟨0, by decide⟩
  | 0, v, hv => by
    have h0 : v = ⟨0, by decide⟩ := by
      revert v hv; decide
    subst h0
    exact SimpleGraph.Reachable.refl _
  | d + 1, v, hv => by
    have hne : v.val ≠ 0 := by
      intro h0
      have : bfsDist 0 = 0 := rfl
      rw [h0, this] at hv
      exact Nat.noConfusion hv
    have ⟨hadj, hlt⟩ := bfs_step v hne
    have hrec := reachable_zero_aux (bfsDist (bfsParent v.val).val) (bfsParent v.val) rfl
    exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) hrec
termination_by d => d

private lemma G50_connected : G50.Connected := by
  refine ⟨fun u v => ?_⟩
  have hu := reachable_zero_aux (bfsDist u.val) u rfl
  have hv := reachable_zero_aux (bfsDist v.val) v rfl
  exact hu.trans hv.symm

private lemma G50_regular : G50.IsRegularOfDegree 3 := by
  intro v
  revert v
  decide

/-! ### 3. Edge Domination (Saturation) Number `γ_e(G50) = 15` -/

private def pairEdge (j : Fin 15) : Sym2 (Fin 50) :=
  s(⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩)

private def M15 : Finset (Sym2 (Fin 50)) :=
  Finset.univ.image pairEdge

private lemma M15_card : M15.card = 15 := by
  have hinj : Function.Injective pairEdge := by
    intro i j hij
    have hmem : (⟨2 * i.val, by omega⟩ : Fin 50) ∈ pairEdge j := by
      rw [← hij]; simp [pairEdge]
    simp only [pairEdge, Sym2.mem_iff, Fin.ext_iff] at hmem
    ext; omega
  rw [M15, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma M15_isEdgeMatching : G50.IsEdgeMatching M15 := by
  constructor
  · intro e he
    rw [M15, Finset.mem_image] at he
    obtain ⟨j, -, rfl⟩ := he
    have hall : ∀ k : Fin 15, adjBool ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ = true := by
      decide
    exact hall j
  · intro e₁ he₁ e₂ he₂
    rw [M15, Finset.mem_image] at he₁ he₂
    obtain ⟨i, -, rfl⟩ := he₁
    obtain ⟨j, -, rfl⟩ := he₂
    by_cases hij : i = j
    · exact Or.inl (by rw [hij])
    · right
      intro v ⟨hv1, hv2⟩
      simp only [pairEdge, Sym2.mem_iff, Fin.ext_iff] at hv1 hv2
      apply hij
      ext; omega

private lemma adj_has_lit (u v : Fin 50) (h : G50.Adj u v) : u.val < 30 ∨ v.val < 30 := by
  revert u v h
  decide

private lemma M15_isMaximal : G50.IsMaximalEdgeMatching M15 := by
  refine ⟨M15_isEdgeMatching, ?_⟩
  intro e he hnotM hmatch
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G50.Adj u v := he
    have hlit : u.val < 30 ∨ v.val < 30 := adj_has_lit u v huv
    have hex : ∃ w : Fin 50, w ∈ s(u, v) ∧ w.val < 30 := by
      rcases hlit with hu | hv
      · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
      · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
    obtain ⟨w, hw_e, hw30⟩ := hex
    let j : Fin 15 := ⟨w.val / 2, by omega⟩
    have hjM : pairEdge j ∈ M15 := Finset.mem_image_of_mem pairEdge (Finset.mem_univ j)
    have hw_j : w ∈ pairEdge j := by
      simp only [pairEdge, Sym2.mem_iff, Fin.ext_iff, j]
      omega
    have hdisj := hmatch.2 s(u, v) (Finset.mem_insert_self _ _) (pairEdge j)
      (Finset.mem_insert_of_mem hjM)
    rcases hdisj with heq | hno
    · exact hnotM (heq ▸ hjM)
    · exact hno w ⟨hw_e, hw_j⟩

private lemma G50_edge_card : G50.edgeFinset.card = 75 := by
  have hsum := G50.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 50, G50.degree v = 150 := by
    trans (∑ _v : Fin 50, 3)
    · exact Finset.sum_congr rfl fun v _ => G50_regular v
    · decide
  omega

private lemma touch_card_le_five (e' : Sym2 (Fin 50)) (he' : e' ∈ G50.edgeFinset) :
    (G50.edgeFinset.filter (fun e => ∃ v : Fin 50, v ∈ e ∧ v ∈ e')).card ≤ 5 := by
  induction e' using Sym2.ind with
  | _ a b =>
    have hab : G50.Adj a b := (SimpleGraph.mem_edgeFinset).mp he'
    have hsub : G50.edgeFinset.filter (fun e => ∃ v : Fin 50, v ∈ e ∧ v ∈ s(a, b)) ⊆
        G50.incidenceFinset a ∪ G50.incidenceFinset b := by
      intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heG, v, hve, hvab⟩ := he
      rw [Sym2.mem_iff] at hvab
      rw [Finset.mem_union]
      rcases hvab with rfl | rfl
      · exact Or.inl (SimpleGraph.mem_incidenceFinset.mpr ⟨(SimpleGraph.mem_edgeFinset).mp heG, hve⟩)
      · exact Or.inr (SimpleGraph.mem_incidenceFinset.mpr ⟨(SimpleGraph.mem_edgeFinset).mp heG, hve⟩)
    have hmem_inter : s(a, b) ∈ G50.incidenceFinset a ∩ G50.incidenceFinset b := by
      rw [Finset.mem_inter]
      exact ⟨SimpleGraph.mem_incidenceFinset.mpr ⟨hab, Sym2.mem_mk_left a b⟩,
             SimpleGraph.mem_incidenceFinset.mpr ⟨hab, Sym2.mem_mk_right a b⟩⟩
    have hinter_pos : 1 ≤ (G50.incidenceFinset a ∩ G50.incidenceFinset b).card :=
      Finset.card_pos.mpr ⟨s(a, b), hmem_inter⟩
    have hunion := Finset.card_union_add_card_inter (G50.incidenceFinset a) (G50.incidenceFinset b)
    have hda : (G50.incidenceFinset a).card = 3 := by
      rw [SimpleGraph.card_incidenceFinset_eq_degree]; exact G50_regular a
    have hdb : (G50.incidenceFinset b).card = 3 := by
      rw [SimpleGraph.card_incidenceFinset_eq_degree]; exact G50_regular b
    have hle := Finset.card_le_card hsub
    omega

private lemma maximal_matching_card_ge_15 (M : Finset (Sym2 (Fin 50)))
    (hM : G50.IsMaximalEdgeMatching M) : 15 ≤ M.card := by
  let touch : Sym2 (Fin 50) → Finset (Sym2 (Fin 50)) :=
    fun e' => G50.edgeFinset.filter (fun e => ∃ v : Fin 50, v ∈ e ∧ v ∈ e')
  have hcover : G50.edgeFinset ⊆ M.biUnion touch := by
    intro e he
    rw [Finset.mem_biUnion]
    by_cases heM : e ∈ M
    · refine ⟨e, heM, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
      induction e using Sym2.ind with
      | _ u v => exact ⟨u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u v⟩
    · have hnot := hM.2 e ((SimpleGraph.mem_edgeFinset).mp he) heM
      by_contra hno
      push Not at hno
      apply hnot
      refine ⟨?_, ?_⟩
      · intro e1 he1
        rcases Finset.mem_insert.mp he1 with rfl | he1M
        · exact (SimpleGraph.mem_edgeFinset).mp he
        · exact hM.1.1 e1 he1M
      · intro e1 he1 e2 he2
        rcases Finset.mem_insert.mp he1 with rfl | he1M <;>
        rcases Finset.mem_insert.mp he2 with rfl | he2M
        · exact Or.inl rfl
        · right
          intro v ⟨hv1, hv2⟩
          exact hno e2 he2M (Finset.mem_filter.mpr ⟨he, v, hv1, hv2⟩)
        · right
          intro v ⟨hv1, hv2⟩
          exact hno e1 he1M (Finset.mem_filter.mpr ⟨he, v, hv2, hv1⟩)
        · exact hM.1.2 e1 he1M e2 he2M
  have h75 : 75 ≤ 5 * M.card := by
    calc 75 = G50.edgeFinset.card := G50_edge_card.symm
      _ ≤ (M.biUnion touch).card := Finset.card_le_card hcover
      _ ≤ ∑ e' ∈ M, (touch e').card := Finset.card_biUnion_le
      _ ≤ ∑ _e' ∈ M, 5 := Finset.sum_le_sum fun e' he' =>
            touch_card_le_five e' ((SimpleGraph.mem_edgeFinset).mpr (hM.1.1 e' he'))
      _ = 5 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma G50_saturationNumber : G50.saturationNumber = 15 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨M15, M15_isMaximal, M15_card⟩
  · have hne : {n | ∃ M : Finset (Sym2 (Fin 50)), G50.IsMaximalEdgeMatching M ∧ M.card = n}.Nonempty :=
      ⟨15, M15, M15_isMaximal, M15_card⟩
    apply le_csInf hne
    rintro n ⟨M, hM, rfl⟩
    exact maximal_matching_card_ge_15 M hM

/-! ### 4. Domination Number Upper Bound `γ(G50) ≤ 16` -/

private def D16 : Finset (Fin 50) :=
  {0, 2, 5, 7, 8, 13, 15, 30, 31, 32, 33, 35, 37, 42, 46, 48}

private lemma D16_card : D16.card = 16 := by decide

private lemma D16_isDominating : G50.IsDominating (D16 : Set (Fin 50)) := by
  intro v
  have h : ∀ u : Fin 50, u ∈ D16 ∨ ∃ w ∈ D16, adjBool u w = true := by decide
  rcases h v with hv | ⟨w, hw, hadj⟩
  · exact Or.inl (Finset.mem_coe.mpr hv)
  · exact Or.inr ⟨w, Finset.mem_coe.mpr hw, hadj⟩

/-! ### 5. Certified Branch-and-Bound + Integer Dual Packing Lower Bound `γ(G50) ≥ 16` -/

private def closedNbrBool (u v : Nat) : Bool :=
  (closedNbrNat u).contains v

private lemma closedNbr_iff (u v : Fin 50) :
    closedNbrBool u.val v.val = true ↔ (u = v ∨ G50.Adj u v) := by
  revert u v
  decide

private lemma closedNbr_symm (u v : Fin 50) :
    closedNbrBool u.val v.val = closedNbrBool v.val u.val := by
  revert u v
  decide

private lemma covMask_testBit (v u : Fin 50) :
    (covMask v.val).testBit u.val = closedNbrBool u.val v.val := by
  revert v u
  decide

private def ValidState (D : Finset (Fin 50)) (dom forb rem : Nat) : Prop :=
  (∀ u : Fin 50, dom.testBit u.val = false → ∃ v ∈ D, closedNbrBool u.val v.val = true) ∧
  (∀ v ∈ D, forb.testBit v.val = false) ∧
  D.card ≤ rem

private inductive DomCert
  | dead (w : Nat)
  | dual (D_div : Nat) (y : List (Nat × Nat))
  | unit (w v : Nat) (sub : DomCert)
  | branch (v : Nat) (inc exc : DomCert)

private def sumWeights : List (Nat × Nat) → Nat
  | [] => 0
  | (_, wt) :: rest => wt + sumWeights rest

private def sumOnNbrs (nbrs : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (u, wt) :: rest => (if nbrs.contains u then wt else 0) + sumOnNbrs nbrs rest

private def checkAllCaps (forb D_div : Nat) (y : List (Nat × Nat)) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (forb.testBit k || decide (sumOnNbrs (closedNbrNat k) y ≤ D_div)) &&
      checkAllCaps forb D_div y k

private def checkUnitCond (w v forb : Nat) : Bool :=
  decide (w < 50) && decide (v < 50) &&
    !(forb.testBit v) &&
    (closedNbrNat w).all (fun u => decide (u == v) || forb.testBit u)

private def checkCert : DomCert → Nat → Nat → Nat → Bool
  | .dead w, dom, forb, _ =>
    decide (w < 50) && !(dom.testBit w) &&
      (closedNbrNat w).all (fun v => forb.testBit v)
  | .dual D_div y, dom, forb, rem =>
    decide (0 < D_div) &&
      y.all (fun p => decide (p.1 < 50) && !(dom.testBit p.1)) &&
      decide (D_div * rem < sumWeights y) &&
      checkAllCaps forb D_div y 50
  | .unit w v sub, dom, forb, rem =>
    decide (w < 50) && decide (v < 50) && decide (0 < rem) &&
      !(dom.testBit w) &&
      (closedNbrNat w).all (fun u => decide (u = v) || forb.testBit u) &&
      checkCert sub (dom ||| covMask v) (forb ||| (1 <<< v)) (rem - 1)
  | .branch v inc exc, dom, forb, rem =>
    decide (v < 50) && decide (0 < rem) &&
      checkCert inc (dom ||| covMask v) (forb ||| (1 <<< v)) (rem - 1) &&
      checkCert exc dom (forb ||| (1 <<< v)) rem

private lemma checkAllCaps_spec (forb D_div : Nat) (y : List (Nat × Nat)) :
    ∀ n : Nat, checkAllCaps forb D_div y n = true →
      ∀ v : Nat, v < n → forb.testBit v = false → sumOnNbrs (closedNbrNat v) y ≤ D_div
  | 0, _, _, hv, _ => absurd hv (Nat.not_lt_zero _)
  | k + 1, h, v, hv, hf => by
    simp only [checkAllCaps, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · exact checkAllCaps_spec forb D_div y k h.2 v hlt hf
    · rcases h.1 with htb | hle
      · rw [hf] at htb; exact Bool.noConfusion htb
      · exact hle

private lemma testBit_one_shiftLeft_eq_false {a b : Nat} (h : a ≠ b) :
    (1 <<< a).testBit b = false := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : a ≤ b
  · simp only [ge_iff_le, hle, decide_true, Bool.true_and]
    have hpos : b - a ≠ 0 := by omega
    rcases Nat.exists_eq_succ_of_ne_zero hpos with ⟨k, hk⟩
    rw [hk, Nat.testBit_succ]; simp
  · simp [hle]

private lemma dual_double_count (D : Finset (Fin 50)) (D_div : Nat) (y : List (Nat × Nat))
    (hy_lt : ∀ p ∈ y, p.1 < 50)
    (hy_cov : ∀ p ∈ y, ∃ v ∈ D, closedNbrBool v.val p.1 = true)
    (hcap : ∀ v ∈ D, sumOnNbrs (closedNbrNat v.val) y ≤ D_div) :
    sumWeights y ≤ D_div * D.card := by
  have h1 : sumWeights y ≤ ∑ v ∈ D, sumOnNbrs (closedNbrNat v.val) y := by
    clear hcap
    induction y with
    | nil => simp [sumWeights, sumOnNbrs]
    | cons p rest ih =>
      obtain ⟨v0, hv0D, hv0cov⟩ := hy_cov p (List.mem_cons_self ..)
      have hrest := ih (fun q hq => hy_lt q (List.mem_cons_of_mem p hq))
        (fun q hq => hy_cov q (List.mem_cons_of_mem p hq))
      have hstep : ∑ v ∈ D, sumOnNbrs (closedNbrNat v.val) (p :: rest) =
          (∑ v ∈ D, if (closedNbrNat v.val).contains p.1 then p.2 else 0) +
          ∑ v ∈ D, sumOnNbrs (closedNbrNat v.val) rest := by
        simp only [sumOnNbrs, Finset.sum_add_distrib]
      rw [sumWeights, hstep]
      have hp_le : p.2 ≤ ∑ v ∈ D, if (closedNbrNat v.val).contains p.1 then p.2 else 0 := by
        have h1 : (if (closedNbrNat v0.val).contains p.1 then p.2 else 0) ≤
            ∑ v ∈ D, if (closedNbrNat v.val).contains p.1 then p.2 else 0 :=
          Finset.single_le_sum
            (f := fun v : Fin 50 => if (closedNbrNat v.val).contains p.1 then p.2 else 0)
            (fun _ _ => Nat.zero_le _) hv0D
        simp only [closedNbrBool] at hv0cov
        rw [hv0cov] at h1
        simpa using h1
      exact Nat.add_le_add hp_le hrest
  have h2 : ∑ v ∈ D, sumOnNbrs (closedNbrNat v.val) y ≤ D_div * D.card := by
    calc ∑ v ∈ D, sumOnNbrs (closedNbrNat v.val) y
        ≤ ∑ _v ∈ D, D_div := Finset.sum_le_sum hcap
      _ = D_div * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact le_trans h1 h2

private lemma validState_include (v : Fin 50) (dom forb rem : Nat) (hrem : 0 < rem)
    (D : Finset (Fin 50)) (hvD : v ∈ D) (hvalid : ValidState D dom forb rem) :
    ValidState (D.erase v) (dom ||| covMask v.val) (forb ||| (1 <<< v.val)) (rem - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at hu
    obtain ⟨w, hwD, hwu⟩ := hvalid.1 u hu.1
    by_cases hwv : w = v
    · subst hwv
      rw [covMask_testBit] at hu
      rw [hu.2] at hwu
      exact Bool.noConfusion hwu
    · exact ⟨w, Finset.mem_erase.mpr ⟨hwv, hwD⟩, hwu⟩
  · intro w hw
    rw [Finset.mem_erase] at hw
    rw [Nat.testBit_or, Bool.or_eq_false_iff]
    refine ⟨hvalid.2.1 w hw.2, ?_⟩
    exact testBit_one_shiftLeft_eq_false (fun heq => hw.1 (Fin.ext heq.symm))
  · have hcard := Finset.card_erase_of_mem hvD
    have hle := hvalid.2.2
    omega

private lemma validState_exclude (v : Fin 50) (dom forb rem : Nat)
    (D : Finset (Fin 50)) (hvD : v ∉ D) (hvalid : ValidState D dom forb rem) :
    ValidState D dom (forb ||| (1 <<< v.val)) rem := by
  refine ⟨hvalid.1, ?_, hvalid.2.2⟩
  intro w hw
  rw [Nat.testBit_or, Bool.or_eq_false_iff]
  refine ⟨hvalid.2.1 w hw, ?_⟩
  exact testBit_one_shiftLeft_eq_false (fun heq => hvD (by rwa [Fin.ext heq.symm] at hw))

private lemma validState_branch (v : Nat) (dom forb rem : Nat) (hv : v < 50) (hrem : 0 < rem)
    (D : Finset (Fin 50)) (hvalid : ValidState D dom forb rem) :
    (∃ D1 : Finset (Fin 50), ValidState D1 (dom ||| covMask v) (forb ||| (1 <<< v)) (rem - 1)) ∨
    ValidState D dom (forb ||| (1 <<< v)) rem := by
  let vf : Fin 50 := ⟨v, hv⟩
  by_cases hmem : vf ∈ D
  · exact Or.inl ⟨D.erase vf, validState_include vf dom forb rem hrem D hmem hvalid⟩
  · exact Or.inr (validState_exclude vf dom forb rem D hmem hvalid)

private lemma validState_unit (w v : Nat) (dom forb rem : Nat)
    (hcond : (decide (w < 50) && decide (v < 50) && decide (0 < rem) &&
      !(dom.testBit w) &&
      (closedNbrNat w).all (fun u => decide (u = v) || forb.testBit u)) = true)
    (D : Finset (Fin 50)) (hvalid : ValidState D dom forb rem) :
    ∃ D' : Finset (Fin 50), ValidState D' (dom ||| covMask v) (forb ||| (1 <<< v)) (rem - 1) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at hcond
  obtain ⟨⟨⟨⟨hw, hv⟩, hrem⟩, hdomw⟩, hall⟩ := hcond
  obtain ⟨u, huD, hwu⟩ := hvalid.1 ⟨w, hw⟩ hdomw
  have hu_mem : u.val ∈ closedNbrNat w := by
    simpa only [closedNbrBool, List.contains_iff_mem] using hwu
  have huv : u = ⟨v, hv⟩ := by
    rcases hall u.val hu_mem with heq | hforb
    · exact Fin.ext heq
    · have hf := hvalid.2.1 u huD
      rw [hf] at hforb; exact Bool.noConfusion hforb
  subst huv
  exact ⟨D.erase ⟨v, hv⟩, validState_include ⟨v, hv⟩ dom forb rem hrem D huD hvalid⟩

private theorem checkCert_sound :
    ∀ (c : DomCert) (dom forb rem : Nat),
      checkCert c dom forb rem = true →
      ∀ D : Finset (Fin 50), ¬ ValidState D dom forb rem
  | .dead w, dom, forb, rem, hchk, D, hvalid => by
    simp only [checkCert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      List.all_eq_true] at hchk
    obtain ⟨⟨hw, hdomw⟩, hall⟩ := hchk
    obtain ⟨v, hvD, hvw⟩ := hvalid.1 ⟨w, hw⟩ hdomw
    have hv_mem : v.val ∈ closedNbrNat w := by
      simpa only [closedNbrBool, List.contains_iff_mem] using hvw
    have hf1 := hall v.val hv_mem
    have hf0 := hvalid.2.1 v hvD
    rw [hf0] at hf1
    exact Bool.noConfusion hf1
  | .dual D_div y, dom, forb, rem, hchk, D, hvalid => by
    simp only [checkCert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      List.all_eq_true] at hchk
    obtain ⟨⟨⟨hDpos, hy_all⟩, hsum_gt⟩, hcaps⟩ := hchk
    have hcap_all := checkAllCaps_spec forb D_div y 50 hcaps
    have hy_lt : ∀ p ∈ y, p.1 < 50 := fun p hp => (hy_all p hp).1
    have hy_cov : ∀ p ∈ y, ∃ v ∈ D, closedNbrBool v.val p.1 = true := by
      intro p hp
      have ⟨hp50, hdomp⟩ := hy_all p hp
      obtain ⟨v, hvD, hvp⟩ := hvalid.1 ⟨p.1, hp50⟩ hdomp
      refine ⟨v, hvD, ?_⟩
      rw [closedNbr_symm v ⟨p.1, hp50⟩]
      exact hvp
    have hle := dual_double_count D D_div y hy_lt hy_cov
      (fun v hvD => hcap_all v.val v.isLt (hvalid.2.1 v hvD))
    have hrem := hvalid.2.2
    have hmul : D_div * D.card ≤ D_div * rem := Nat.mul_le_mul_left D_div hrem
    omega
  | .unit w v sub, dom, forb, rem, hchk, D, hvalid => by
    simp only [checkCert, Bool.and_eq_true] at hchk
    obtain ⟨hcond, hsub⟩ := hchk
    have hcond' : (decide (w < 50) && decide (v < 50) && decide (0 < rem) &&
      !(dom.testBit w) &&
      (closedNbrNat w).all (fun u => decide (u = v) || forb.testBit u)) = true := by
      simpa only [Bool.and_eq_true] using hcond
    obtain ⟨D', hD'⟩ := validState_unit w v dom forb rem hcond' D hvalid
    exact checkCert_sound sub _ _ _ hsub D' hD'
  | .branch v inc exc, dom, forb, rem, hchk, D, hvalid => by
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hv, hrem⟩, hinc⟩, hexc⟩ := hchk
    rcases validState_branch v dom forb rem hv hrem D hvalid with ⟨D1, hD1⟩ | hD0
    · exact checkCert_sound inc _ _ _ hinc D1 hD1
    · exact checkCert_sound exc _ _ _ hexc D hD0

/-! ### 6. Kernel-Verified Subtree Certificates (523 Nodes Total) -/

private def subCert_0 : DomCert := (.branch 37 (.branch 48 (.branch 6 (.dual 2 [(2, 1), (4, 1), (9, 1), (16, 1), (19, 2), (21, 1), (24, 1), (27, 1), (29, 1), (32, 1), (33, 1), (34, 1), (38, 1), (41, 1), (43, 1), (44, 1)]) (.dual 4 [(2, 2), (4, 2), (6, 1), (7, 2), (9, 2), (16, 2), (19, 2), (21, 2), (24, 1), (27, 2), (29, 2), (31, 2), (32, 2), (33, 2), (34, 2), (38, 2), (41, 2), (42, 1), (43, 3), (44, 1)])) (.dual 6 [(2, 3), (4, 3), (7, 4), (9, 3), (16, 3), (18, 5), (21, 3), (23, 6), (25, 2), (27, 3), (29, 3), (31, 1), (32, 3), (33, 3), (34, 3), (38, 3), (41, 3), (42, 1), (43, 4), (44, 2)])) (.branch 36 (.dual 1000 [(2, 222), (3, 630), (4, 296), (6, 407), (7, 148), (10, 852), (18, 407), (19, 333), (22, 778), (23, 148), (25, 370), (28, 852), (29, 74), (31, 185), (32, 1000), (33, 148), (34, 74), (37, 74), (38, 1000), (41, 704), (42, 259), (43, 556), (44, 444), (48, 74)]) (.dual 24 [(2, 11), (3, 9), (4, 10), (5, 7), (6, 8), (7, 5), (9, 24), (10, 22), (16, 17), (18, 8), (19, 9), (21, 10), (22, 13), (23, 8), (24, 4), (25, 5), (27, 13), (28, 19), (29, 2), (31, 4), (32, 7), (33, 2), (35, 2), (37, 2), (41, 7), (42, 7), (43, 13), (44, 11), (46, 4), (48, 2)])))
private theorem check_subCert_0 : checkCert subCert_0 740522156292355 562951027200000 11 = true := by rfl
private def subCert_1 : DomCert := (.branch 3 (.branch 5 (.dual 120 [(6, 16), (7, 11), (9, 38), (10, 33), (13, 49), (16, 82), (18, 16), (19, 55), (21, 38), (22, 49), (23, 65), (24, 44), (25, 16), (28, 33), (29, 5), (31, 44), (32, 38), (34, 82), (37, 5), (38, 82), (39, 76), (42, 49), (43, 55), (44, 16), (45, 120), (46, 82), (48, 5)]) (.dual 1001 [(4, 955), (5, 23), (6, 136), (7, 91), (10, 273), (13, 409), (16, 23), (18, 136), (19, 455), (22, 409), (23, 545), (24, 364), (25, 136), (28, 273), (29, 45), (31, 364), (32, 977), (34, 682), (37, 45), (38, 1000), (39, 636), (41, 977), (42, 409), (43, 455), (44, 136), (45, 1000), (46, 23), (48, 45)])) (.branch 43 (.branch 10 (.dual 5 [(2, 4), (4, 2), (5, 1), (6, 1), (7, 1), (9, 2), (12, 1), (16, 2), (18, 1), (19, 2), (21, 2), (22, 1), (23, 3), (24, 2), (28, 2), (29, 2), (31, 1), (32, 3), (33, 5), (35, 1), (38, 3), (39, 1), (41, 2), (42, 2), (44, 2), (46, 1), (48, 1)]) (.dual 1001 [(2, 291), (3, 354), (4, 354), (5, 177), (6, 139), (7, 89), (9, 354), (10, 354), (12, 354), (16, 177), (18, 139), (19, 253), (21, 354), (22, 139), (23, 418), (24, 557), (28, 63), (31, 165), (32, 823), (33, 646), (34, 646), (35, 291), (37, 443), (38, 646), (39, 494), (41, 468), (42, 608), (44, 278), (45, 354), (46, 177), (48, 443)])) (.branch 2 (.dual 16 [(4, 8), (6, 2), (9, 8), (10, 8), (12, 1), (13, 10), (16, 8), (18, 2), (19, 7), (21, 8), (22, 6), (23, 9), (24, 6), (25, 4), (27, 8), (28, 1), (31, 6), (32, 8), (33, 8), (34, 7), (35, 8), (37, 1), (38, 8), (39, 14), (41, 8), (42, 7), (43, 5), (48, 1)]) (.branch 35 (.dual 6 [(2, 4), (5, 3), (6, 1), (10, 2), (13, 4), (16, 3), (18, 1), (19, 2), (22, 2), (23, 4), (24, 2), (25, 1), (28, 1), (31, 2), (32, 3), (33, 4), (34, 4), (38, 6), (39, 5), (41, 3), (42, 3), (43, 2), (45, 2), (46, 3)]) (.unit 3 33 (.dual 24 [(4, 12), (6, 3), (9, 12), (10, 13), (13, 15), (18, 3), (19, 10), (21, 12), (22, 9), (23, 14), (24, 8), (25, 6), (28, 1), (29, 1), (31, 10), (32, 24), (34, 10), (35, 12), (37, 1), (38, 12), (39, 21), (41, 12), (42, 11), (43, 9), (45, 24), (48, 1)]))))))
private theorem check_subCert_1 : checkCert subCert_1 704788028377347 562951027200000 12 = true := by rfl
private def subCert_2 : DomCert := (.branch 47 (.branch 7 (.dual 60 [(1, 44), (2, 20), (3, 13), (4, 17), (5, 16), (9, 19), (12, 20), (13, 40), (16, 3), (17, 35), (18, 20), (20, 25), (21, 3), (24, 20), (25, 20), (26, 13), (27, 20), (29, 19), (30, 16), (31, 20), (33, 27), (34, 41), (36, 22), (38, 16), (41, 5), (42, 40), (46, 27), (48, 20)]) (.branch 25 (.dual 20 [(1, 16), (2, 8), (3, 8), (4, 8), (5, 4), (6, 10), (9, 4), (17, 14), (18, 10), (20, 11), (26, 4), (27, 8), (29, 4), (30, 4), (33, 4), (34, 16), (36, 6), (38, 4), (39, 16), (41, 1), (42, 10), (44, 20), (45, 4), (46, 7)]) (.dual 20 [(1, 16), (2, 8), (3, 8), (4, 8), (5, 4), (6, 10), (9, 4), (17, 14), (20, 11), (24, 10), (26, 4), (27, 8), (29, 4), (30, 4), (33, 4), (34, 16), (36, 6), (38, 4), (39, 16), (41, 1), (42, 10), (43, 10), (44, 10), (45, 4), (46, 7), (48, 20)]))) (.branch 45 (.dual 30 [(1, 21), (3, 9), (4, 6), (5, 9), (7, 4), (9, 9), (13, 9), (17, 18), (19, 17), (20, 12), (23, 30), (24, 13), (26, 9), (29, 9), (30, 9), (31, 13), (33, 21), (34, 21), (36, 12), (38, 9), (39, 21), (41, 3), (42, 13), (43, 17), (44, 4), (46, 15)]) (.branch 41 (.dual 12 [(1, 8), (2, 10), (4, 8), (7, 3), (9, 4), (12, 2), (13, 1), (16, 4), (19, 8), (20, 4), (23, 12), (24, 5), (27, 8), (29, 4), (30, 4), (31, 4), (33, 2), (34, 8), (36, 4), (38, 4), (39, 7), (42, 4), (43, 7), (44, 2), (45, 2), (46, 4)]) (.dual 8 [(1, 8), (2, 8), (4, 4), (5, 4), (7, 2), (9, 4), (12, 2), (13, 2), (17, 8), (19, 5), (20, 4), (21, 4), (23, 8), (24, 4), (27, 8), (29, 4), (31, 3), (34, 4), (39, 4), (42, 3), (43, 4)]))))
private theorem check_subCert_2 : checkCert subCert_2 704924665040129 563088466149376 12 = true := by rfl
private def subCert_3 : DomCert := (.branch 31 (.branch 24 (.dual 30 [(1, 22), (2, 12), (3, 11), (4, 9), (5, 7), (7, 20), (9, 11), (10, 20), (13, 10), (16, 1), (17, 18), (19, 20), (20, 11), (21, 2), (22, 10), (23, 10), (26, 5), (27, 11), (29, 10), (30, 8), (33, 7), (36, 11), (37, 10), (38, 8), (39, 10), (41, 3), (42, 10), (43, 20), (45, 7), (46, 14), (48, 10)]) (.branch 38 (.dual 120 [(1, 76), (2, 15), (3, 61), (4, 4), (5, 28), (7, 15), (10, 105), (12, 15), (13, 15), (16, 26), (17, 28), (19, 105), (21, 41), (22, 105), (25, 105), (26, 17), (27, 46), (28, 74), (29, 15), (30, 44), (33, 13), (35, 31), (36, 65), (37, 15), (39, 15), (41, 22), (42, 15), (44, 89), (45, 44), (46, 57), (48, 15)]) (.dual 120 [(1, 92), (3, 64), (4, 56), (5, 21), (9, 92), (10, 120), (16, 7), (17, 99), (20, 78), (22, 120), (25, 120), (26, 7), (27, 56), (28, 120), (30, 14), (32, 14), (38, 28), (42, 120), (44, 120), (45, 56), (46, 42)]))) (.branch 25 (.branch 16 (.dual 16 [(1, 8), (2, 6), (3, 8), (4, 4), (5, 4), (6, 10), (9, 12), (10, 16), (13, 12), (18, 10), (19, 3), (21, 4), (22, 10), (23, 6), (26, 4), (27, 8), (28, 14), (30, 8), (31, 3), (35, 2), (38, 4), (39, 2), (41, 8), (42, 3), (44, 4), (45, 2), (46, 4)]) (.branch 21 (.dual 16 [(1, 8), (2, 7), (3, 7), (4, 9), (5, 7), (6, 9), (9, 8), (10, 14), (13, 11), (16, 1), (17, 9), (18, 9), (19, 3), (22, 9), (23, 7), (26, 5), (27, 7), (28, 14), (30, 6), (31, 3), (32, 2), (33, 2), (34, 2), (38, 8), (39, 2), (42, 3), (44, 5), (45, 2)]) (.dual 120 [(1, 110), (2, 45), (3, 60), (4, 40), (6, 75), (9, 30), (10, 120), (13, 90), (16, 10), (17, 100), (18, 75), (19, 22), (20, 90), (21, 20), (22, 75), (23, 45), (27, 60), (28, 105), (30, 10), (31, 22), (35, 15), (36, 80), (39, 15), (42, 22), (44, 30), (45, 15), (46, 60)]))) (.branch 16 (.dual 8 [(1, 6), (2, 2), (3, 4), (4, 2), (5, 2), (6, 6), (9, 6), (10, 8), (13, 1), (18, 6), (19, 1), (21, 2), (22, 6), (23, 2), (24, 7), (26, 2), (27, 4), (28, 6), (30, 2), (31, 1), (35, 2), (38, 2), (39, 2), (41, 4), (42, 1), (43, 7), (45, 2), (46, 2)]) (.branch 41 (.dual 4 [(1, 3), (3, 2), (4, 2), (6, 4), (9, 1), (10, 4), (16, 1), (18, 4), (20, 2), (22, 4), (24, 4), (27, 2), (28, 4), (30, 1), (36, 2), (38, 1), (43, 4), (45, 2), (46, 2)]) (.unit 17 17 (.dual 8 [(1, 6), (3, 4), (4, 3), (5, 2), (6, 8), (9, 3), (10, 8), (18, 8), (20, 3), (21, 3), (22, 8), (24, 8), (27, 4), (28, 7), (32, 2), (35, 1), (36, 3), (38, 2), (43, 8), (45, 4), (46, 2)]))))))
private theorem check_subCert_3 : checkCert subCert_3 704786953455873 563088466149376 13 = true := by rfl
private def subCert_4 : DomCert := (.branch 7 (.branch 25 (.dual 241 [(1, 93), (3, 80), (4, 80), (5, 55), (9, 109), (10, 80), (12, 160), (15, 160), (16, 55), (17, 72), (20, 21), (21, 55), (23, 80), (28, 80), (29, 80), (30, 55), (31, 240), (32, 93), (33, 160), (34, 80), (36, 21), (37, 80), (38, 109), (40, 80), (41, 59), (45, 80), (46, 105)]) (.branch 4 (.dual 5 [(1, 1), (3, 3), (9, 4), (10, 2), (12, 4), (15, 5), (17, 1), (20, 1), (21, 2), (24, 5), (26, 2), (28, 1), (29, 2), (30, 2), (32, 2), (33, 2), (34, 1), (36, 1), (37, 2), (41, 2), (45, 1), (48, 5)]) (.branch 30 (.dual 3 [(3, 1), (4, 1), (5, 1), (10, 1), (12, 2), (15, 2), (16, 2), (23, 1), (24, 3), (28, 1), (29, 1), (32, 1), (33, 2), (34, 1), (37, 1), (38, 3), (40, 1), (41, 1), (45, 1), (46, 2), (48, 2)]) (.branch 46 (.dual 24 [(1, 21), (3, 8), (5, 7), (9, 3), (10, 8), (12, 16), (15, 24), (16, 3), (17, 10), (20, 17), (24, 24), (28, 8), (29, 8), (30, 3), (33, 16), (34, 8), (36, 10), (37, 8), (38, 3), (41, 7), (45, 8), (48, 24)]) (.dual 12 [(1, 6), (3, 2), (4, 5), (5, 5), (9, 4), (10, 2), (12, 10), (15, 12), (16, 1), (17, 7), (20, 2), (24, 12), (28, 2), (29, 5), (30, 4), (32, 2), (33, 10), (34, 5), (36, 2), (37, 5), (38, 6), (45, 2), (46, 10), (48, 12)]))))) (.branch 21 (.dual 12 [(1, 3), (3, 7), (4, 3), (5, 7), (6, 12), (9, 3), (10, 7), (15, 12), (16, 2), (17, 5), (26, 2), (27, 5), (28, 5), (30, 3), (32, 5), (34, 5), (35, 2), (38, 9), (39, 7), (44, 12), (45, 5), (48, 12)]) (.branch 30 (.dual 10 [(3, 5), (4, 3), (5, 2), (6, 10), (9, 3), (10, 5), (15, 10), (16, 5), (21, 3), (27, 1), (28, 4), (32, 5), (33, 4), (34, 4), (35, 1), (38, 7), (39, 5), (41, 5), (44, 10), (45, 5), (46, 4), (48, 10)]) (.dual 12 [(1, 11), (3, 6), (6, 12), (9, 4), (10, 7), (15, 12), (16, 1), (17, 4), (20, 8), (21, 3), (27, 3), (28, 4), (29, 1), (30, 1), (33, 3), (34, 4), (35, 3), (36, 7), (37, 1), (39, 6), (41, 5), (44, 12), (45, 6), (46, 9), (48, 12)]))))
private theorem check_subCert_4 : checkCert subCert_4 716881615677697 571746047000576 12 = true := by rfl
private def subCert_5 : DomCert := (.branch 41 (.branch 2 (.branch 13 (.dual 6 [(1, 2), (4, 4), (7, 2), (9, 2), (10, 1), (15, 2), (16, 2), (18, 2), (19, 2), (20, 2), (22, 4), (24, 4), (27, 3), (29, 1), (30, 2), (32, 2), (33, 3), (34, 4), (35, 1), (36, 2), (37, 1), (38, 2), (39, 4), (42, 4), (46, 1), (47, 1), (48, 1)]) (.dual 12 [(1, 4), (4, 6), (6, 1), (9, 4), (12, 12), (15, 4), (16, 4), (18, 10), (19, 2), (20, 4), (22, 6), (24, 1), (29, 6), (30, 4), (32, 4), (33, 12), (34, 6), (36, 4), (37, 6), (38, 4), (42, 8), (44, 11), (46, 6), (47, 6)])) (.dual 30 [(1, 10), (3, 20), (4, 10), (7, 2), (9, 10), (10, 15), (12, 6), (16, 10), (18, 26), (19, 2), (20, 10), (24, 4), (28, 15), (30, 10), (32, 10), (33, 10), (34, 15), (36, 10), (38, 10), (39, 4), (40, 30), (42, 28), (44, 24), (45, 20), (46, 20), (47, 28), (48, 2)])) (.branch 2 (.branch 47 (.dual 6 [(1, 3), (4, 2), (5, 2), (9, 4), (10, 2), (12, 3), (17, 3), (18, 3), (21, 4), (22, 3), (24, 3), (27, 2), (29, 2), (32, 3), (33, 4), (34, 2), (35, 2), (37, 1), (38, 2), (39, 3), (41, 2), (42, 6), (44, 3), (48, 3)]) (.unit 47 23 (.dual 240 [(1, 111), (4, 69), (5, 72), (6, 48), (9, 156), (10, 99), (12, 144), (15, 240), (16, 12), (17, 114), (18, 48), (19, 192), (21, 141), (24, 144), (26, 3), (27, 96), (29, 72), (30, 15), (32, 114), (33, 141), (34, 69), (35, 99), (37, 72), (38, 84), (39, 96), (41, 99), (44, 96)]))) (.branch 37 (.dual 24 [(1, 8), (3, 16), (5, 16), (7, 3), (9, 8), (12, 10), (17, 16), (18, 18), (19, 3), (21, 8), (24, 6), (26, 8), (29, 8), (32, 8), (33, 8), (34, 16), (38, 16), (39, 6), (40, 24), (41, 8), (42, 21), (44, 14), (45, 8), (46, 8), (47, 21), (48, 3)]) (.dual 8 [(1, 3), (3, 8), (5, 5), (9, 3), (10, 8), (17, 4), (18, 8), (21, 2), (28, 8), (30, 1), (32, 4), (38, 5), (40, 8), (41, 3), (42, 8), (44, 8), (45, 8), (46, 3), (47, 8)]))))
private theorem check_subCert_5 : checkCert subCert_5 571746080024833 571746047000576 13 = true := by rfl
private def subCert_6 : DomCert := (.branch 19 (.branch 40 (.branch 21 (.dual 12 [(1, 3), (3, 5), (4, 5), (5, 7), (6, 5), (7, 5), (9, 3), (10, 5), (13, 7), (14, 7), (16, 2), (17, 5), (23, 10), (26, 2), (27, 5), (28, 5), (29, 2), (30, 3), (32, 5), (33, 2), (34, 5), (37, 2), (38, 9), (39, 2), (43, 5), (45, 3), (48, 2)]) (.branch 32 (.dual 12 [(3, 5), (6, 5), (7, 7), (9, 6), (10, 5), (12, 2), (13, 5), (14, 7), (17, 3), (20, 6), (21, 3), (23, 5), (27, 2), (28, 2), (29, 5), (30, 3), (33, 5), (34, 2), (35, 2), (36, 6), (37, 5), (41, 6), (43, 5), (45, 5), (46, 9), (48, 7)]) (.dual 1001 [(1, 667), (3, 419), (4, 93), (6, 419), (7, 581), (9, 357), (10, 372), (12, 163), (13, 419), (14, 581), (16, 357), (17, 23), (20, 310), (21, 357), (23, 419), (27, 116), (28, 256), (29, 372), (32, 333), (33, 465), (34, 256), (35, 116), (36, 287), (37, 372), (38, 333), (41, 620), (43, 419), (45, 419), (46, 550), (48, 581)]))) (.branch 30 (.dual 8 [(2, 3), (4, 4), (6, 8), (9, 4), (10, 3), (13, 8), (15, 8), (16, 4), (21, 4), (27, 4), (28, 2), (29, 3), (32, 4), (33, 4), (34, 2), (35, 1), (37, 3), (38, 4), (40, 5), (41, 4), (48, 8)]) (.branch 16 (.dual 5 [(1, 3), (2, 2), (4, 2), (5, 1), (6, 5), (9, 4), (10, 2), (13, 5), (15, 5), (21, 2), (27, 3), (28, 1), (29, 2), (30, 2), (33, 2), (34, 1), (35, 1), (37, 2), (38, 1), (40, 3), (41, 2), (46, 1), (48, 5)]) (.dual 5 [(1, 5), (2, 2), (4, 2), (6, 5), (9, 2), (10, 2), (13, 5), (15, 5), (17, 5), (20, 3), (27, 3), (28, 1), (29, 2), (33, 2), (34, 1), (35, 1), (36, 3), (37, 2), (40, 3), (46, 2), (48, 5)])))) (.branch 44 (.branch 30 (.dual 6 [(2, 1), (4, 3), (6, 3), (9, 3), (10, 3), (12, 2), (16, 3), (18, 3), (19, 1), (21, 3), (27, 3), (28, 1), (29, 1), (32, 3), (33, 3), (34, 2), (35, 2), (37, 1), (38, 3), (39, 3), (40, 5), (41, 3), (42, 2), (43, 4), (47, 5), (48, 1)]) (.branch 41 (.dual 8 [(1, 7), (2, 1), (4, 2), (6, 4), (9, 1), (10, 5), (12, 2), (16, 1), (18, 4), (19, 2), (20, 6), (27, 5), (28, 1), (29, 1), (30, 1), (33, 3), (34, 2), (35, 4), (36, 6), (37, 1), (38, 1), (39, 4), (40, 7), (42, 2), (43, 6), (46, 2), (47, 6), (48, 2)]) (.dual 241 [(1, 229), (2, 26), (3, 11), (4, 79), (5, 47), (6, 111), (9, 161), (10, 150), (12, 74), (17, 208), (18, 129), (19, 55), (20, 69), (21, 150), (26, 11), (27, 140), (28, 37), (29, 37), (30, 11), (33, 90), (34, 53), (35, 113), (36, 32), (37, 37), (38, 11), (39, 129), (40, 203), (41, 21), (42, 74), (43, 166), (47, 185), (48, 55)]))) (.branch 30 (.branch 42 (.dual 16 [(2, 5), (4, 6), (5, 4), (7, 16), (9, 6), (10, 2), (13, 3), (15, 3), (16, 6), (18, 16), (21, 6), (22, 3), (27, 2), (29, 8), (32, 10), (33, 9), (34, 6), (35, 2), (37, 8), (38, 10), (40, 5), (41, 6), (43, 13), (45, 5), (46, 4), (47, 13)]) (.unit 14 14 (.dual 8 [(2, 2), (4, 4), (6, 2), (7, 6), (9, 4), (10, 4), (13, 8), (16, 4), (18, 6), (19, 1), (21, 4), (27, 4), (28, 2), (29, 2), (32, 4), (33, 4), (34, 2), (35, 2), (37, 2), (38, 4), (40, 6), (41, 4), (47, 7), (48, 1)]))) (.branch 38 (.dual 241 [(1, 150), (2, 52), (3, 8), (4, 38), (5, 22), (7, 240), (10, 180), (13, 240), (14, 240), (16, 82), (17, 22), (18, 240), (21, 150), (26, 8), (27, 188), (29, 60), (30, 90), (33, 45), (35, 135), (36, 135), (37, 60), (40, 180), (41, 45), (46, 45), (47, 240)]) (.dual 20 [(1, 16), (2, 10), (4, 10), (5, 3), (7, 20), (9, 16), (10, 10), (13, 20), (14, 20), (16, 1), (17, 17), (18, 20), (20, 13), (27, 10), (29, 10), (30, 2), (32, 2), (33, 10), (37, 10), (38, 4), (40, 10), (46, 7), (47, 20)])))))
private theorem check_subCert_6 : checkCert subCert_6 580544337283329 571746063253504 13 = true := by rfl
private def subCert_7 : DomCert := (.branch 30 (.branch 2 (.branch 13 (.dual 20 [(4, 9), (5, 2), (7, 9), (9, 9), (10, 7), (14, 16), (15, 4), (16, 9), (18, 4), (19, 4), (21, 9), (22, 9), (24, 4), (25, 16), (27, 7), (29, 4), (31, 11), (32, 11), (33, 13), (34, 9), (35, 7), (37, 4), (38, 11), (39, 11), (41, 9), (46, 2), (47, 11)]) (.dual 8 [(4, 3), (5, 2), (6, 1), (9, 3), (10, 1), (12, 7), (13, 1), (14, 6), (15, 2), (16, 3), (19, 1), (21, 3), (22, 3), (25, 8), (27, 1), (29, 4), (31, 7), (32, 5), (33, 7), (34, 3), (35, 1), (37, 4), (38, 5), (41, 3), (44, 7), (46, 2), (47, 5)])) (.branch 37 (.dual 2 [(3, 2), (5, 1), (14, 2), (16, 1), (25, 2), (31, 2), (32, 1), (34, 2), (38, 2), (40, 2), (41, 1), (44, 2), (45, 2), (46, 1), (47, 2)]) (.dual 2 [(3, 2), (5, 1), (10, 2), (14, 2), (16, 1), (25, 2), (28, 2), (31, 2), (32, 1), (38, 2), (40, 2), (41, 1), (44, 2), (45, 2), (46, 1), (47, 2)]))) (.branch 16 (.branch 37 (.dual 16 [(1, 11), (2, 1), (4, 5), (5, 5), (7, 4), (9, 11), (12, 6), (13, 4), (14, 16), (18, 1), (21, 5), (23, 1), (24, 2), (25, 14), (27, 9), (29, 10), (30, 5), (31, 12), (33, 7), (34, 5), (35, 1), (38, 5), (39, 6), (40, 15), (41, 6), (44, 6), (46, 5), (47, 15)]) (.branch 28 (.dual 121 [(1, 76), (2, 1), (3, 26), (4, 31), (5, 13), (7, 46), (9, 76), (10, 76), (12, 74), (13, 46), (14, 111), (15, 9), (18, 18), (19, 9), (21, 31), (22, 17), (23, 10), (24, 28), (25, 92), (26, 44), (27, 45), (30, 44), (31, 74), (33, 30), (34, 44), (35, 63), (38, 44), (40, 93), (41, 76), (46, 13), (47, 93)]) (.dual 6 [(1, 4), (2, 3), (4, 2), (5, 2), (9, 4), (10, 3), (13, 3), (14, 6), (21, 2), (25, 6), (27, 3), (28, 3), (29, 3), (30, 2), (31, 6), (33, 3), (37, 3), (38, 2), (39, 3), (40, 3), (41, 2), (44, 3), (46, 2), (47, 6)]))) (.branch 5 (.branch 29 (.dual 4 [(1, 3), (2, 2), (9, 3), (10, 2), (13, 2), (14, 4), (16, 1), (17, 2), (21, 2), (25, 4), (27, 2), (30, 1), (31, 4), (33, 2), (37, 2), (38, 1), (39, 2), (40, 2), (44, 2), (46, 2), (47, 4)]) (.dual 6 [(1, 5), (9, 3), (10, 3), (13, 3), (14, 6), (16, 1), (17, 4), (20, 2), (21, 2), (25, 6), (27, 6), (28, 3), (30, 1), (31, 6), (34, 3), (35, 6), (38, 1), (39, 3), (40, 6), (44, 3), (47, 6)])) (.branch 28 (.dual 8 [(1, 2), (2, 1), (4, 7), (7, 3), (10, 2), (12, 5), (14, 8), (17, 8), (18, 1), (20, 8), (23, 1), (24, 2), (25, 6), (27, 2), (31, 5), (32, 6), (33, 6), (34, 6), (35, 1), (36, 8), (40, 7), (44, 3), (47, 7)]) (.branch 35 (.dual 8 [(1, 5), (2, 2), (5, 2), (10, 2), (13, 4), (14, 8), (16, 1), (17, 6), (20, 4), (25, 8), (27, 2), (28, 4), (30, 1), (31, 8), (32, 2), (33, 6), (34, 4), (36, 5), (37, 2), (38, 3), (39, 4), (40, 6), (44, 4), (46, 4), (47, 8)]) (.dual 4 [(1, 4), (2, 2), (4, 4), (10, 1), (13, 2), (14, 4), (17, 4), (20, 4), (25, 4), (27, 2), (28, 1), (29, 2), (31, 4), (33, 2), (34, 1), (36, 4), (37, 2), (39, 2), (40, 2), (44, 2), (47, 4)]))))))
private theorem check_subCert_7 : checkCert subCert_7 562949953423617 571746063253504 14 = true := by rfl
private def subCert_8 : DomCert := (.branch 8 (.branch 4 (.branch 40 (.dual 6 [(3, 6), (7, 4), (10, 6), (12, 2), (13, 1), (17, 3), (18, 2), (20, 3), (23, 2), (24, 1), (25, 2), (26, 6), (31, 2), (36, 3), (38, 3), (41, 3), (43, 3), (47, 4)]) (.dual 12 [(2, 8), (3, 4), (7, 8), (10, 4), (11, 8), (12, 4), (13, 2), (15, 8), (17, 6), (18, 7), (20, 6), (22, 8), (24, 1), (25, 5), (26, 12), (31, 4), (36, 6), (38, 6), (41, 6), (43, 4), (44, 1), (47, 4)])) (.branch 41 (.dual 10 [(7, 7), (10, 6), (11, 4), (12, 2), (15, 4), (16, 10), (18, 6), (22, 4), (23, 1), (24, 1), (25, 3), (31, 3), (35, 10), (38, 10), (40, 2), (43, 6), (44, 2), (45, 8), (46, 10), (47, 4)]) (.dual 10 [(5, 10), (7, 7), (10, 6), (11, 4), (12, 2), (15, 4), (17, 10), (18, 6), (22, 4), (23, 1), (24, 1), (25, 3), (31, 3), (35, 10), (38, 10), (40, 2), (43, 6), (44, 2), (45, 8), (46, 10), (47, 4)]))) (.branch 40 (.branch 48 (.dual 4 [(3, 3), (5, 1), (7, 2), (8, 1), (9, 1), (11, 1), (12, 2), (16, 1), (17, 2), (20, 2), (24, 2), (26, 3), (31, 2), (34, 3), (35, 1), (36, 1), (38, 1), (41, 1), (43, 2), (45, 1), (46, 1), (47, 4), (49, 3)]) (.dual 6 [(3, 4), (5, 2), (7, 4), (8, 2), (9, 1), (11, 2), (12, 2), (16, 2), (17, 3), (18, 6), (20, 3), (23, 6), (25, 4), (26, 4), (34, 4), (35, 2), (36, 1), (38, 2), (41, 1), (43, 2), (44, 2), (45, 2), (46, 2), (49, 4)])) (.branch 14 (.dual 10 [(2, 2), (3, 3), (4, 2), (5, 3), (7, 5), (8, 4), (9, 1), (11, 3), (12, 5), (13, 5), (16, 4), (17, 4), (18, 5), (20, 6), (21, 1), (22, 5), (25, 5), (26, 6), (27, 3), (31, 5), (34, 6), (35, 4), (36, 2), (38, 3), (40, 5), (41, 2), (47, 5), (49, 7)]) (.dual 241 [(2, 56), (3, 116), (4, 56), (5, 81), (7, 160), (8, 87), (9, 13), (11, 87), (12, 80), (13, 27), (15, 240), (16, 94), (17, 94), (18, 133), (20, 139), (21, 13), (22, 240), (24, 27), (25, 107), (26, 136), (27, 36), (31, 80), (34, 153), (35, 68), (36, 52), (38, 87), (41, 52), (43, 107), (44, 27), (45, 68), (46, 36), (49, 153)]))))
private theorem check_subCert_8 : checkCert subCert_8 5091415834691 567348268367874 12 = true := by rfl
private def subCert_9 : DomCert := (.branch 8 (.branch 16 (.branch 15 (.dual 120 [(2, 27), (3, 27), (5, 27), (6, 60), (7, 49), (10, 27), (11, 93), (12, 65), (13, 27), (18, 22), (19, 93), (22, 93), (23, 27), (24, 33), (25, 71), (26, 93), (31, 5), (35, 65), (38, 120), (41, 93), (42, 5), (43, 16), (44, 11), (45, 27), (46, 27)]) (.branch 43 (.dual 60 [(3, 21), (5, 10), (6, 17), (7, 14), (10, 49), (11, 11), (12, 46), (15, 20), (18, 11), (19, 20), (22, 11), (23, 20), (24, 31), (26, 50), (35, 39), (38, 60), (40, 29), (41, 50), (42, 29), (44, 14), (45, 10), (46, 10), (48, 29)]) (.unit 14 14 (.dual 8 [(3, 2), (5, 1), (6, 7), (10, 5), (11, 3), (12, 7), (19, 5), (22, 3), (25, 6), (26, 7), (31, 1), (35, 6), (38, 8), (40, 5), (41, 7), (44, 1), (45, 1), (46, 1), (47, 3), (48, 2)])))) (.branch 15 (.branch 4 (.dual 120 [(2, 50), (3, 46), (6, 85), (7, 12), (10, 50), (11, 70), (12, 43), (13, 54), (16, 27), (17, 60), (18, 4), (19, 93), (20, 60), (21, 27), (22, 70), (23, 27), (24, 31), (25, 66), (26, 93), (27, 4), (36, 87), (38, 33), (41, 33), (42, 23), (44, 23), (45, 23), (48, 23)]) (.branch 25 (.dual 8 [(2, 2), (4, 2), (5, 2), (6, 4), (10, 2), (11, 6), (13, 4), (16, 2), (17, 5), (18, 2), (19, 4), (20, 3), (22, 6), (23, 2), (26, 2), (27, 2), (31, 2), (35, 6), (36, 3), (38, 5), (41, 1), (42, 2), (44, 4), (45, 4), (46, 4)]) (.dual 8 [(5, 2), (6, 4), (7, 4), (11, 8), (12, 4), (16, 2), (17, 5), (19, 8), (20, 3), (22, 8), (24, 4), (25, 4), (26, 4), (35, 8), (36, 3), (38, 5), (41, 1), (43, 4), (45, 4), (46, 4)]))) (.branch 31 (.branch 40 (.dual 10 [(3, 6), (5, 2), (7, 5), (10, 10), (12, 5), (14, 8), (16, 3), (17, 6), (19, 5), (20, 4), (21, 1), (23, 2), (25, 2), (26, 5), (27, 1), (35, 4), (36, 5), (38, 5), (41, 1), (42, 2), (44, 5), (45, 4), (46, 4), (47, 2), (48, 5)]) (.dual 12 [(2, 1), (3, 3), (4, 1), (5, 1), (7, 6), (10, 6), (11, 6), (12, 6), (13, 1), (14, 4), (15, 4), (16, 3), (17, 6), (19, 7), (20, 6), (21, 2), (22, 6), (25, 7), (26, 7), (27, 3), (35, 8), (36, 8), (38, 4), (40, 6), (41, 2), (42, 4), (44, 5), (45, 2), (46, 2), (47, 1), (48, 5)])) (.branch 17 (.dual 8 [(3, 2), (5, 1), (6, 7), (10, 3), (11, 5), (12, 6), (13, 1), (14, 7), (15, 1), (18, 2), (19, 3), (20, 7), (22, 2), (23, 1), (24, 6), (26, 6), (27, 1), (31, 1), (35, 6), (36, 7), (38, 1), (40, 5), (44, 1), (45, 1), (46, 1), (47, 3), (48, 2)]) (.dual 1000 [(3, 486), (4, 257), (6, 900), (10, 743), (11, 257), (12, 729), (13, 171), (14, 757), (15, 243), (16, 743), (17, 743), (18, 486), (19, 214), (20, 257), (22, 257), (23, 243), (24, 729), (25, 71), (26, 257), (27, 257), (31, 100), (35, 257), (36, 257), (38, 743), (40, 500), (41, 257), (44, 100), (45, 14), (46, 486), (47, 300), (48, 200)]))))) (.branch 43 (.branch 47 (.dual 60 [(3, 21), (4, 15), (5, 18), (6, 12), (7, 12), (8, 24), (9, 5), (11, 17), (12, 37), (16, 23), (17, 23), (18, 24), (20, 37), (21, 5), (22, 24), (24, 24), (26, 37), (27, 20), (34, 36), (35, 24), (36, 13), (38, 17), (40, 36), (41, 14), (42, 36), (44, 23), (45, 3), (46, 3), (48, 36), (49, 43)]) (.branch 41 (.dual 8 [(3, 6), (4, 1), (6, 4), (7, 2), (8, 1), (11, 1), (12, 6), (15, 7), (16, 2), (19, 7), (20, 7), (23, 7), (24, 4), (26, 6), (27, 1), (34, 7), (35, 1), (36, 6), (38, 1), (40, 1), (42, 1), (44, 2), (45, 1), (46, 1), (48, 1), (49, 7)]) (.dual 12 [(3, 8), (5, 8), (6, 6), (7, 3), (8, 4), (9, 3), (11, 4), (12, 9), (15, 11), (16, 1), (17, 7), (19, 11), (20, 5), (21, 3), (23, 11), (24, 6), (26, 9), (34, 8), (35, 4), (38, 4), (40, 1), (41, 4), (42, 1), (44, 3), (45, 3), (48, 1), (49, 8)]))) (.branch 36 (.dual 8 [(2, 1), (3, 3), (4, 1), (6, 5), (7, 3), (8, 4), (11, 4), (12, 5), (13, 3), (14, 8), (17, 4), (18, 1), (19, 7), (20, 4), (22, 7), (23, 1), (24, 2), (25, 6), (26, 7), (27, 1), (34, 4), (35, 4), (38, 4), (41, 4), (49, 4)]) (.branch 41 (.dual 8 [(2, 1), (3, 6), (4, 1), (6, 5), (7, 3), (8, 1), (9, 6), (12, 5), (13, 2), (14, 8), (16, 7), (18, 1), (19, 7), (20, 2), (22, 7), (23, 1), (24, 2), (25, 6), (26, 1), (27, 1), (34, 7), (35, 1), (36, 1), (45, 1), (46, 6), (49, 8)]) (.dual 20 [(2, 2), (3, 12), (5, 14), (6, 14), (7, 6), (8, 6), (9, 11), (12, 10), (13, 10), (14, 20), (16, 8), (17, 9), (18, 2), (19, 18), (20, 9), (21, 8), (22, 18), (23, 2), (24, 4), (25, 16), (26, 12), (27, 8), (34, 14), (35, 6), (36, 3), (41, 3), (49, 20)])))))
private theorem check_subCert_9 : checkCert subCert_9 693368782851 567348268367874 13 = true := by rfl
private def subCert_10 : DomCert := (.branch 18 (.branch 19 (.branch 43 (.dual 8 [(2, 1), (3, 4), (5, 4), (8, 3), (11, 2), (12, 5), (15, 6), (16, 4), (17, 4), (20, 4), (23, 2), (24, 8), (26, 4), (28, 3), (29, 4), (33, 2), (34, 1), (37, 5), (38, 4), (40, 1), (45, 2), (46, 4), (49, 4)]) (.dual 1001 [(2, 609), (3, 297), (4, 156), (5, 422), (8, 422), (11, 547), (12, 188), (13, 766), (14, 953), (16, 422), (17, 422), (20, 578), (22, 344), (23, 281), (24, 234), (25, 719), (26, 578), (27, 156), (28, 328), (29, 453), (34, 125), (35, 94), (36, 156), (37, 328), (38, 422), (40, 47), (41, 156), (43, 47), (45, 47), (46, 266), (49, 453)])) (.branch 22 (.dual 20 [(2, 6), (3, 11), (4, 4), (5, 8), (8, 9), (10, 7), (11, 5), (12, 7), (13, 10), (16, 8), (17, 8), (20, 12), (24, 10), (25, 10), (26, 12), (27, 4), (28, 13), (29, 2), (34, 2), (35, 3), (36, 3), (38, 8), (41, 4), (42, 20), (45, 3), (46, 4), (47, 20), (49, 8)]) (.branch 45 (.dual 20 [(3, 9), (5, 9), (8, 7), (11, 2), (13, 10), (16, 9), (17, 9), (20, 9), (22, 1), (23, 10), (24, 10), (25, 10), (26, 11), (28, 5), (29, 9), (33, 9), (34, 4), (35, 2), (36, 2), (37, 14), (38, 11), (40, 11), (41, 2), (42, 20), (46, 9), (47, 9), (49, 9)]) (.dual 120 [(2, 44), (4, 44), (5, 42), (8, 57), (9, 8), (11, 44), (12, 76), (13, 44), (16, 53), (17, 50), (20, 70), (21, 11), (23, 76), (24, 76), (25, 44), (26, 44), (27, 55), (28, 44), (29, 63), (33, 21), (35, 13), (36, 17), (37, 76), (38, 38), (40, 76), (41, 17), (42, 120), (46, 21), (47, 44), (49, 55)])))) (.branch 40 (.branch 41 (.branch 43 (.dual 3 [(3, 1), (4, 1), (8, 1), (12, 2), (16, 3), (19, 2), (20, 1), (23, 1), (24, 1), (28, 1), (29, 1), (31, 2), (33, 2), (34, 1), (37, 2), (38, 2), (42, 1), (45, 1), (46, 2), (48, 2), (49, 1)]) (.dual 10 [(4, 5), (8, 5), (11, 4), (12, 1), (13, 5), (14, 6), (16, 10), (18, 2), (19, 4), (20, 5), (23, 2), (25, 2), (27, 5), (28, 5), (29, 5), (31, 8), (33, 1), (37, 5), (38, 5), (43, 4), (45, 4), (46, 5), (47, 4), (48, 4), (49, 5)])) (.branch 8 (.branch 17 (.dual 20 [(3, 9), (5, 10), (10, 9), (11, 9), (12, 11), (13, 1), (14, 8), (18, 3), (19, 8), (20, 10), (23, 6), (24, 1), (25, 3), (26, 10), (28, 9), (29, 11), (31, 16), (33, 2), (36, 10), (37, 2), (38, 10), (42, 4), (43, 8), (45, 8), (46, 10), (47, 5), (48, 8)]) (.dual 20 [(3, 9), (5, 10), (11, 9), (12, 11), (13, 1), (14, 8), (16, 10), (17, 10), (18, 3), (19, 9), (23, 5), (25, 3), (26, 10), (28, 9), (29, 11), (31, 17), (33, 2), (37, 11), (38, 20), (41, 10), (42, 3), (43, 8), (45, 8), (46, 10), (47, 5), (48, 9)])) (.branch 31 (.dual 20 [(3, 15), (5, 15), (8, 14), (9, 4), (11, 2), (12, 12), (13, 3), (14, 6), (16, 1), (17, 14), (19, 5), (20, 6), (21, 8), (23, 5), (25, 6), (26, 12), (27, 3), (28, 8), (34, 6), (35, 5), (37, 12), (38, 2), (41, 5), (42, 9), (43, 5), (45, 5), (47, 6), (48, 9), (49, 18)]) (.dual 60 [(3, 44), (5, 44), (8, 41), (9, 13), (11, 6), (12, 35), (13, 9), (14, 35), (16, 3), (17, 41), (18, 17), (19, 17), (20, 19), (21, 25), (23, 25), (24, 27), (26, 35), (27, 9), (28, 25), (31, 33), (34, 19), (35, 16), (37, 35), (38, 6), (41, 16), (42, 8), (43, 16), (45, 16), (47, 17), (48, 17), (49, 54)])))) (.branch 6 (.branch 25 (.branch 3 (.dual 4 [(4, 2), (5, 2), (8, 2), (11, 2), (12, 2), (13, 2), (14, 2), (15, 1), (16, 2), (17, 2), (18, 3), (19, 1), (20, 2), (22, 2), (23, 1), (26, 2), (27, 2), (28, 2), (29, 2), (38, 2), (40, 1), (49, 2)]) (.dual 12 [(2, 10), (3, 2), (4, 2), (5, 4), (8, 4), (11, 8), (13, 12), (15, 12), (16, 4), (17, 5), (18, 12), (20, 7), (22, 12), (26, 8), (27, 2), (29, 4), (34, 4), (35, 4), (36, 3), (38, 5), (41, 3), (46, 2), (49, 4)])) (.dual 60 [(2, 23), (3, 11), (4, 16), (5, 27), (8, 32), (11, 22), (12, 21), (13, 4), (14, 17), (15, 8), (16, 27), (17, 22), (18, 4), (19, 43), (20, 38), (24, 56), (25, 4), (26, 33), (27, 16), (28, 26), (29, 27), (33, 11), (34, 1), (35, 6), (36, 6), (37, 34), (38, 22), (40, 26), (41, 11), (43, 35), (46, 11), (47, 8), (48, 52), (49, 27)])) (.branch 14 (.dual 1001 [(2, 582), (3, 43), (4, 333), (5, 369), (8, 511), (9, 28), (11, 376), (13, 1000), (16, 454), (17, 397), (19, 1000), (20, 603), (21, 85), (26, 418), (27, 418), (28, 376), (29, 489), (31, 1000), (33, 163), (35, 135), (36, 149), (37, 624), (38, 312), (40, 376), (41, 149), (46, 163), (48, 1000), (49, 461)]) (.branch 36 (.dual 4 [(2, 3), (3, 1), (4, 1), (8, 2), (11, 2), (13, 4), (15, 4), (17, 2), (20, 2), (26, 3), (27, 1), (28, 2), (29, 2), (31, 4), (37, 2), (38, 2), (41, 2), (42, 4), (48, 4), (49, 2)]) (.branch 26 (.dual 4 [(2, 3), (4, 2), (5, 2), (8, 2), (9, 2), (11, 3), (13, 3), (15, 4), (16, 4), (20, 2), (21, 2), (22, 1), (28, 2), (29, 2), (31, 4), (33, 1), (37, 1), (42, 4), (43, 1), (45, 1), (48, 3)]) (.branch 41 (.dual 6 [(2, 3), (3, 1), (4, 2), (8, 2), (11, 1), (13, 5), (15, 5), (16, 5), (20, 3), (23, 1), (26, 1), (27, 2), (28, 2), (29, 3), (31, 6), (33, 2), (34, 1), (36, 1), (37, 4), (38, 3), (40, 1), (42, 6), (43, 1), (45, 1), (46, 3), (48, 5), (49, 3)]) (.dual 24 [(2, 16), (3, 8), (5, 17), (8, 8), (9, 2), (11, 8), (13, 24), (15, 24), (16, 9), (17, 12), (20, 12), (21, 2), (26, 15), (27, 8), (28, 8), (29, 16), (31, 24), (36, 3), (37, 16), (38, 10), (41, 3), (42, 24), (46, 7), (48, 24), (49, 14)]))))))))
private theorem check_subCert_10 : checkCert subCert_10 18147310567619 562950221856898 13 = true := by rfl
private def subCert_11 : DomCert := (.branch 24 (.branch 31 (.branch 23 (.branch 36 (.dual 4 [(2, 2), (4, 1), (7, 2), (8, 2), (11, 1), (13, 2), (15, 1), (17, 3), (19, 3), (20, 1), (26, 1), (27, 1), (28, 1), (29, 2), (33, 1), (35, 1), (37, 3), (38, 2), (39, 1), (40, 1), (41, 1), (42, 1), (43, 2), (45, 1), (46, 2), (49, 2)]) (.dual 241 [(2, 126), (3, 50), (5, 158), (7, 105), (8, 67), (9, 26), (11, 47), (13, 135), (15, 67), (16, 161), (17, 26), (19, 173), (20, 120), (21, 26), (26, 79), (27, 97), (28, 47), (29, 173), (33, 47), (35, 18), (36, 53), (37, 193), (38, 94), (39, 88), (40, 47), (41, 29), (42, 67), (43, 105), (45, 18), (46, 64), (49, 146)])) (.branch 41 (.dual 60 [(2, 28), (3, 14), (4, 14), (7, 33), (8, 14), (11, 17), (13, 27), (14, 22), (15, 8), (16, 46), (19, 11), (20, 28), (22, 24), (23, 11), (26, 14), (27, 14), (28, 11), (29, 28), (33, 14), (34, 17), (35, 3), (36, 14), (37, 25), (38, 32), (39, 16), (42, 19), (43, 11), (45, 17), (46, 32), (47, 30), (48, 49), (49, 28)]) (.dual 10001 [(2, 6146), (3, 2552), (5, 7396), (7, 4844), (8, 2656), (9, 2240), (11, 3698), (13, 5156), (14, 3229), (15, 1771), (16, 156), (17, 7448), (19, 1615), (20, 2552), (21, 2552), (22, 2083), (23, 1615), (26, 4948), (27, 2552), (28, 1615), (29, 7344), (33, 1198), (35, 104), (36, 208), (37, 6302), (38, 4896), (39, 3542), (41, 2396), (42, 3385), (43, 1615), (45, 1302), (46, 2500), (47, 5000), (48, 8385), (49, 5104)]))) (.branch 19 (.branch 8 (.branch 29 (.dual 12 [(2, 3), (3, 5), (4, 3), (5, 5), (6, 9), (7, 3), (10, 8), (13, 5), (14, 3), (15, 5), (16, 5), (17, 5), (20, 2), (23, 4), (26, 5), (27, 3), (33, 4), (36, 2), (37, 4), (38, 10), (39, 7), (40, 4), (41, 2), (43, 4), (46, 4), (48, 8)]) (.dual 5 [(2, 3), (5, 2), (6, 5), (11, 3), (13, 2), (15, 2), (16, 2), (17, 2), (20, 1), (23, 3), (26, 2), (28, 3), (29, 5), (33, 2), (36, 1), (37, 2), (38, 4), (39, 2), (41, 1), (43, 3), (45, 1), (46, 3), (48, 2)])) (.branch 37 (.dual 5 [(2, 2), (3, 1), (4, 2), (5, 1), (6, 4), (7, 1), (8, 2), (9, 1), (11, 1), (13, 1), (14, 1), (15, 1), (16, 2), (17, 2), (20, 3), (21, 1), (23, 3), (26, 2), (27, 3), (34, 3), (35, 2), (36, 1), (38, 1), (39, 4), (40, 2), (41, 1), (43, 3), (48, 2), (49, 4)]) (.dual 16 [(2, 1), (3, 9), (4, 6), (5, 7), (6, 15), (7, 1), (8, 16), (13, 15), (14, 1), (15, 15), (16, 9), (17, 5), (20, 11), (21, 1), (26, 7), (27, 7), (28, 15), (35, 1), (37, 16), (41, 2), (45, 1), (46, 1), (48, 16), (49, 16)]))) (.branch 15 (.branch 41 (.dual 20 [(2, 9), (3, 1), (4, 6), (6, 18), (7, 2), (8, 6), (11, 7), (16, 16), (18, 18), (19, 2), (20, 11), (22, 11), (23, 2), (26, 4), (27, 6), (28, 2), (29, 8), (33, 5), (34, 6), (35, 4), (36, 4), (37, 7), (38, 9), (39, 16), (43, 20), (45, 4), (46, 9), (49, 8)]) (.branch 11 (.dual 12 [(2, 5), (3, 6), (4, 2), (5, 8), (6, 12), (8, 1), (9, 3), (17, 11), (18, 12), (20, 1), (21, 4), (22, 7), (26, 5), (27, 6), (29, 3), (34, 7), (35, 1), (36, 1), (37, 5), (38, 7), (39, 11), (41, 1), (43, 12), (45, 1), (46, 1)]) (.dual 120 [(2, 69), (3, 17), (5, 76), (6, 103), (7, 17), (8, 34), (9, 15), (11, 69), (16, 7), (17, 91), (18, 103), (19, 17), (20, 29), (21, 42), (22, 51), (23, 17), (26, 51), (27, 17), (28, 17), (29, 86), (33, 17), (35, 17), (36, 22), (37, 51), (38, 49), (39, 86), (41, 22), (43, 120), (45, 34), (46, 27), (49, 71)]))) (.branch 8 (.dual 20 [(2, 10), (4, 1), (5, 8), (6, 20), (10, 1), (11, 9), (16, 8), (17, 8), (18, 20), (20, 4), (26, 8), (27, 1), (28, 1), (29, 19), (33, 10), (36, 4), (37, 10), (38, 16), (39, 19), (40, 9), (41, 4), (43, 20), (45, 1), (46, 11), (47, 20)]) (.branch 21 (.dual 5 [(2, 3), (4, 2), (5, 1), (6, 5), (8, 2), (9, 3), (16, 1), (17, 4), (18, 5), (26, 3), (27, 2), (29, 1), (34, 2), (35, 2), (37, 3), (39, 5), (40, 2), (43, 5), (47, 5), (49, 5)]) (.dual 240 [(2, 78), (3, 74), (4, 78), (5, 46), (6, 240), (8, 148), (9, 56), (13, 32), (15, 32), (16, 102), (17, 56), (18, 240), (20, 184), (21, 56), (22, 32), (26, 78), (27, 134), (28, 60), (34, 92), (35, 88), (36, 35), (37, 148), (39, 180), (40, 60), (41, 81), (43, 208), (45, 28), (46, 28), (47, 208), (49, 240)])))))) (.branch 41 (.branch 8 (.branch 3 (.dual 4 [(4, 1), (6, 2), (10, 1), (11, 3), (16, 4), (19, 2), (20, 1), (22, 2), (25, 4), (27, 1), (28, 1), (29, 3), (31, 2), (38, 3), (39, 2), (40, 2), (44, 4), (45, 2), (46, 3), (47, 2)]) (.dual 4 [(2, 4), (6, 2), (14, 1), (16, 4), (19, 1), (25, 3), (29, 4), (31, 2), (33, 4), (37, 4), (38, 4), (39, 4), (44, 4), (46, 4), (47, 3), (48, 1)])) (.branch 45 (.branch 40 (.dual 4 [(6, 2), (14, 1), (16, 4), (19, 1), (25, 3), (29, 4), (31, 2), (33, 4), (37, 4), (38, 4), (39, 4), (44, 4), (46, 4), (47, 3), (48, 1)]) (.dual 6 [(3, 6), (6, 2), (14, 1), (15, 4), (18, 1), (19, 2), (20, 6), (22, 6), (25, 5), (26, 6), (31, 3), (34, 6), (36, 6), (39, 6), (42, 1), (44, 6), (49, 6)])) (.dual 4 [(2, 4), (4, 4), (6, 2), (8, 4), (14, 1), (16, 4), (19, 1), (20, 4), (25, 3), (27, 4), (31, 2), (37, 4), (39, 4), (44, 4), (47, 3), (48, 1), (49, 4)]))) (.branch 6 (.branch 15 (.branch 48 (.dual 4 [(2, 3), (3, 1), (5, 3), (8, 1), (9, 1), (11, 2), (17, 3), (19, 4), (20, 1), (21, 1), (22, 1), (24, 2), (26, 2), (27, 1), (29, 3), (37, 2), (38, 2), (39, 4), (41, 1), (43, 2), (44, 2), (46, 1), (49, 2)]) (.dual 121 [(2, 80), (3, 27), (5, 93), (8, 27), (9, 27), (11, 67), (17, 93), (18, 40), (19, 80), (20, 27), (21, 27), (22, 40), (23, 40), (25, 120), (26, 80), (27, 27), (28, 13), (29, 80), (34, 13), (35, 13), (37, 40), (38, 67), (39, 107), (41, 27), (44, 120), (45, 13), (46, 13), (49, 53)])) (.branch 17 (.branch 8 (.dual 24 [(2, 12), (3, 1), (5, 12), (10, 1), (11, 12), (12, 3), (14, 17), (15, 3), (18, 7), (19, 7), (20, 12), (23, 4), (24, 7), (25, 3), (26, 12), (28, 1), (29, 23), (33, 11), (36, 12), (37, 11), (38, 12), (39, 20), (40, 9), (43, 4), (44, 17), (45, 1), (46, 12), (47, 10), (48, 10)]) (.branch 48 (.dual 12 [(2, 5), (3, 5), (4, 3), (5, 5), (8, 4), (9, 3), (11, 1), (14, 6), (19, 6), (20, 8), (21, 3), (22, 6), (24, 6), (26, 5), (27, 6), (28, 1), (29, 2), (34, 6), (35, 2), (36, 4), (37, 5), (38, 1), (39, 11), (40, 1), (43, 6), (44, 6), (45, 1), (46, 1), (47, 6), (49, 11)]) (.dual 4 [(2, 2), (3, 2), (4, 1), (5, 3), (8, 3), (9, 1), (14, 2), (15, 2), (18, 2), (20, 3), (21, 1), (25, 2), (26, 2), (27, 2), (29, 1), (37, 4), (39, 4), (44, 4), (47, 2), (48, 2), (49, 4)]))) (.branch 19 (.dual 8 [(2, 5), (5, 5), (8, 2), (9, 2), (11, 3), (14, 8), (16, 1), (17, 7), (20, 1), (21, 3), (26, 4), (27, 3), (29, 6), (33, 1), (35, 2), (37, 5), (38, 4), (39, 8), (40, 3), (41, 3), (44, 8), (46, 1), (48, 8), (49, 4)]) (.dual 8 [(2, 5), (5, 5), (8, 2), (9, 2), (11, 3), (14, 8), (16, 1), (17, 7), (18, 8), (20, 1), (21, 3), (26, 4), (27, 3), (29, 6), (33, 1), (35, 2), (37, 5), (38, 4), (39, 8), (40, 3), (41, 3), (44, 8), (46, 1), (47, 8), (49, 4)])))) (.branch 40 (.branch 46 (.dual 12 [(5, 4), (6, 1), (8, 4), (10, 4), (14, 5), (16, 4), (17, 4), (20, 8), (23, 4), (25, 7), (27, 12), (29, 4), (31, 11), (35, 8), (36, 4), (37, 8), (38, 4), (39, 12), (41, 4), (42, 5), (44, 12), (47, 7), (48, 1), (49, 8)]) (.branch 19 (.branch 44 (.dual 8 [(3, 6), (5, 6), (6, 4), (8, 3), (9, 1), (10, 2), (11, 2), (12, 4), (14, 4), (17, 7), (21, 5), (23, 4), (26, 6), (28, 2), (29, 2), (31, 4), (36, 1), (37, 4), (38, 3), (39, 2), (41, 1), (43, 4), (45, 2), (46, 2), (48, 4), (49, 4)]) (.unit 7 39 (.unit 44 13 (.dual 8 [(3, 6), (5, 6), (8, 4), (10, 2), (11, 2), (14, 8), (16, 1), (17, 6), (20, 2), (21, 3), (23, 4), (24, 4), (26, 6), (29, 2), (31, 4), (36, 1), (37, 4), (38, 3), (41, 1), (45, 2), (46, 2), (48, 4), (49, 4)])))) (.dual 16 [(3, 5), (5, 11), (8, 5), (9, 2), (17, 14), (20, 2), (21, 7), (25, 16), (26, 9), (29, 11), (31, 16), (33, 7), (36, 2), (37, 16), (38, 7), (39, 16), (41, 2), (42, 16), (44, 16), (46, 5), (47, 16), (49, 9)]))) (.branch 14 (.dual 30 [(2, 21), (3, 4), (5, 23), (6, 15), (8, 7), (9, 7), (11, 16), (17, 23), (19, 15), (20, 7), (21, 7), (22, 15), (25, 30), (26, 21), (27, 7), (28, 2), (29, 21), (31, 15), (34, 2), (35, 5), (37, 12), (38, 16), (39, 28), (40, 3), (41, 7), (44, 30), (45, 2), (46, 2), (47, 15), (49, 14)]) (.dual 24 [(2, 17), (3, 3), (4, 1), (5, 18), (8, 4), (9, 6), (11, 14), (15, 24), (17, 20), (20, 4), (21, 6), (22, 24), (25, 24), (26, 17), (27, 7), (29, 16), (31, 24), (34, 4), (35, 4), (38, 14), (39, 24), (41, 4), (42, 24), (44, 24), (49, 10)]))))))
private theorem check_subCert_11 : checkCert subCert_11 5368709123 562950221856898 14 = true := by rfl
private def subCert_12 : DomCert := (.branch 40 (.branch 31 (.branch 10 (.dual 12 [(3, 6), (4, 3), (5, 9), (7, 3), (8, 9), (9, 3), (13, 1), (14, 4), (19, 3), (20, 9), (21, 3), (23, 3), (25, 4), (28, 8), (29, 3), (32, 12), (33, 6), (39, 1), (42, 5), (43, 3), (44, 8), (45, 6), (47, 4), (48, 5)]) (.dual 61 [(3, 9), (4, 17), (5, 17), (7, 34), (8, 17), (9, 17), (10, 9), (11, 51), (12, 26), (14, 26), (19, 9), (20, 43), (21, 17), (23, 9), (25, 26), (26, 26), (29, 9), (32, 34), (34, 26), (35, 26), (36, 26), (37, 51), (42, 26), (43, 9), (44, 26), (45, 34), (47, 26), (48, 26)])) (.branch 42 (.branch 25 (.dual 60 [(3, 21), (4, 9), (5, 34), (7, 26), (8, 34), (9, 26), (10, 13), (11, 17), (12, 17), (13, 4), (18, 30), (20, 34), (21, 26), (23, 30), (28, 17), (29, 13), (31, 30), (32, 60), (33, 21), (35, 17), (37, 30), (44, 30), (45, 39), (47, 30)]) (.branch 44 (.dual 4 [(3, 1), (4, 2), (5, 2), (8, 2), (9, 2), (10, 1), (11, 2), (12, 1), (18, 1), (20, 2), (21, 2), (23, 1), (25, 1), (28, 2), (29, 1), (31, 3), (32, 4), (33, 1), (37, 1), (43, 3), (45, 3), (47, 3)]) (.unit 24 24 (.dual 6 [(3, 2), (5, 4), (7, 6), (8, 4), (9, 2), (11, 2), (18, 3), (20, 4), (21, 2), (23, 2), (29, 2), (32, 6), (33, 2), (35, 2), (37, 4), (43, 6), (45, 4), (47, 3), (48, 1)])))) (.branch 48 (.dual 4 [(3, 2), (4, 1), (5, 2), (6, 4), (8, 2), (9, 1), (11, 1), (12, 2), (14, 4), (19, 4), (20, 3), (21, 1), (24, 4), (26, 1), (28, 2), (32, 3), (33, 1), (34, 1), (35, 1), (36, 1), (37, 2), (45, 2)]) (.dual 4 [(3, 1), (4, 2), (5, 2), (6, 4), (8, 2), (9, 2), (10, 1), (11, 2), (12, 1), (14, 4), (18, 4), (20, 2), (21, 2), (23, 4), (24, 4), (28, 3), (29, 1), (32, 4), (33, 1), (45, 3)])))) (.branch 31 (.branch 47 (.branch 8 (.dual 8 [(2, 2), (3, 1), (5, 5), (7, 3), (10, 1), (11, 5), (12, 3), (13, 1), (14, 3), (20, 5), (21, 3), (22, 4), (25, 4), (26, 3), (28, 1), (29, 4), (32, 5), (33, 2), (35, 3), (36, 3), (37, 2), (39, 1), (40, 2), (42, 5), (44, 4), (45, 3), (48, 4)]) (.dual 1001 [(2, 389), (4, 426), (5, 426), (7, 278), (8, 426), (9, 574), (11, 537), (12, 278), (13, 222), (14, 278), (20, 426), (21, 574), (22, 500), (25, 500), (28, 278), (29, 333), (32, 1000), (33, 463), (34, 241), (35, 148), (37, 222), (39, 167), (40, 278), (42, 722), (44, 500), (45, 333), (48, 500)])) (.branch 43 (.dual 20 [(2, 4), (3, 4), (4, 9), (5, 9), (7, 4), (8, 9), (9, 9), (10, 4), (11, 9), (12, 4), (15, 19), (19, 17), (20, 11), (21, 9), (23, 16), (26, 2), (28, 11), (29, 4), (32, 18), (33, 7), (34, 2), (35, 2), (36, 2), (37, 4), (42, 1), (44, 16), (45, 11), (47, 1), (48, 3)]) (.branch 37 (.dual 10 [(2, 8), (4, 5), (5, 4), (7, 4), (8, 5), (9, 4), (11, 9), (12, 2), (13, 4), (15, 8), (19, 10), (20, 6), (21, 4), (23, 2), (25, 8), (26, 1), (29, 4), (32, 9), (33, 1), (34, 1), (35, 1), (36, 1), (39, 4), (40, 2), (43, 2), (44, 2)]) (.dual 6 [(2, 5), (3, 1), (4, 3), (5, 3), (7, 1), (8, 3), (9, 3), (10, 1), (11, 5), (12, 1), (13, 5), (15, 6), (19, 6), (20, 3), (21, 3), (22, 6), (25, 6), (28, 4), (29, 2), (32, 6)])))) (.branch 44 (.branch 18 (.dual 60 [(2, 28), (3, 4), (4, 23), (5, 23), (6, 32), (8, 23), (9, 23), (10, 4), (11, 42), (12, 19), (15, 30), (20, 37), (21, 23), (22, 43), (23, 2), (25, 58), (26, 14), (28, 13), (29, 19), (32, 46), (33, 14), (34, 14), (35, 14), (36, 14), (39, 28), (40, 15), (42, 28), (43, 2), (45, 13), (47, 15)]) (.branch 48 (.dual 30 [(2, 14), (3, 2), (4, 11), (5, 11), (8, 11), (9, 11), (10, 2), (11, 21), (12, 10), (14, 9), (15, 1), (19, 21), (20, 19), (21, 11), (22, 22), (26, 7), (28, 6), (29, 10), (31, 30), (32, 23), (33, 7), (34, 7), (35, 7), (36, 7), (39, 14), (40, 8), (43, 20), (45, 6), (47, 8)]) (.unit 18 19 (.dual 20 [(2, 7), (3, 3), (4, 8), (5, 8), (6, 13), (8, 8), (9, 8), (10, 3), (11, 11), (12, 6), (14, 4), (15, 13), (20, 12), (21, 8), (22, 9), (23, 7), (25, 13), (26, 4), (28, 7), (29, 5), (31, 7), (32, 16), (33, 6), (34, 4), (35, 4), (36, 4), (37, 1), (39, 7), (40, 3), (43, 3), (45, 7), (48, 4)])))) (.branch 12 (.branch 48 (.dual 20 [(2, 14), (4, 9), (5, 9), (7, 14), (8, 9), (9, 9), (11, 17), (14, 7), (19, 13), (20, 11), (21, 9), (22, 13), (24, 7), (26, 2), (28, 6), (29, 9), (31, 6), (32, 18), (33, 3), (34, 2), (35, 2), (36, 2), (37, 1), (40, 6), (43, 13), (44, 6), (47, 7)]) (.branch 24 (.branch 4 (.branch 23 (.dual 3 [(2, 1), (6, 2), (7, 1), (8, 2), (11, 1), (14, 1), (18, 3), (20, 3), (26, 1), (28, 2), (32, 2), (33, 2), (34, 1), (36, 1), (37, 1), (40, 2), (43, 2)]) (.dual 2 [(2, 2), (7, 2), (9, 2), (11, 2), (14, 1), (18, 1), (21, 2), (22, 2), (29, 2), (32, 2), (43, 1), (47, 1), (48, 1)])) (.branch 23 (.dual 4 [(2, 1), (4, 2), (5, 2), (6, 4), (8, 2), (9, 2), (11, 3), (18, 4), (20, 2), (21, 2), (28, 2), (29, 1), (32, 4), (33, 1), (35, 1), (37, 1), (40, 3), (43, 4)]) (.dual 2 [(2, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (11, 2), (14, 1), (18, 1), (20, 1), (21, 1), (22, 1), (23, 1), (28, 1), (29, 1), (32, 2), (43, 1), (47, 1), (48, 1)]))) (.unit 24 25 (.dual 240 [(2, 203), (4, 120), (5, 111), (8, 111), (9, 120), (10, 9), (11, 203), (14, 46), (15, 102), (18, 92), (20, 120), (21, 120), (22, 102), (23, 83), (27, 9), (28, 111), (29, 111), (31, 148), (32, 231), (33, 28), (34, 9), (35, 9), (36, 9), (37, 18), (40, 37), (42, 92), (44, 240), (47, 55)])))) (.branch 4 (.branch 47 (.dual 10 [(2, 5), (3, 1), (6, 4), (7, 2), (9, 6), (10, 1), (11, 5), (12, 3), (13, 7), (14, 3), (18, 7), (20, 4), (21, 6), (22, 8), (24, 9), (26, 4), (28, 1), (29, 5), (31, 1), (32, 6), (33, 4), (34, 4), (36, 4), (39, 4), (40, 2), (42, 3), (45, 2), (48, 1)]) (.branch 25 (.dual 20 [(2, 13), (6, 16), (9, 14), (11, 13), (13, 20), (15, 19), (18, 17), (20, 6), (21, 14), (22, 19), (26, 6), (29, 14), (31, 3), (32, 14), (33, 7), (34, 6), (36, 6), (37, 1), (39, 4), (42, 1), (45, 7), (47, 1)]) (.unit 24 24 (.dual 20 [(2, 12), (6, 19), (9, 16), (11, 12), (13, 20), (15, 19), (18, 18), (20, 4), (21, 16), (22, 17), (26, 4), (29, 16), (32, 16), (33, 8), (34, 4), (36, 4), (37, 3), (39, 1), (42, 1), (45, 8), (47, 1), (48, 2)])))) (.branch 19 (.dual 5 [(2, 1), (4, 1), (5, 4), (6, 3), (8, 4), (9, 1), (11, 4), (13, 5), (15, 5), (20, 4), (21, 1), (22, 3), (24, 3), (28, 1), (29, 1), (31, 2), (32, 5), (33, 1), (35, 3), (37, 1), (39, 2), (45, 4), (48, 2)]) (.dual 10 [(2, 1), (4, 2), (5, 8), (6, 4), (7, 2), (8, 8), (9, 2), (11, 8), (12, 1), (13, 9), (14, 1), (15, 5), (18, 9), (19, 1), (20, 8), (21, 2), (22, 6), (23, 1), (24, 10), (28, 2), (29, 2), (32, 10), (33, 2), (35, 6), (37, 2), (39, 4), (40, 1), (42, 4), (45, 8), (47, 3)])))))))
private theorem check_subCert_12 : checkCert subCert_12 565424928522243 562949953552387 13 = true := by rfl
private def subCert_13 : DomCert := (.unit 0 38 (.branch 7 (.branch 22 (.branch 33 (.dual 20 [(1, 20), (2, 13), (5, 8), (8, 8), (10, 8), (13, 13), (14, 3), (15, 7), (21, 12), (24, 7), (25, 3), (28, 12), (29, 4), (31, 10), (35, 4), (36, 12), (42, 10), (45, 7), (46, 8), (47, 10), (48, 10), (49, 12)]) (.dual 12 [(1, 12), (2, 2), (3, 10), (4, 1), (5, 6), (8, 7), (11, 10), (12, 3), (13, 9), (15, 6), (21, 6), (24, 3), (25, 3), (27, 7), (28, 9), (29, 1), (31, 6), (34, 2), (36, 5), (42, 6), (46, 5), (47, 6), (48, 6), (49, 2)])) (.branch 6 (.dual 24 [(1, 17), (2, 1), (3, 5), (5, 7), (8, 7), (11, 4), (12, 11), (13, 8), (14, 11), (18, 8), (19, 12), (21, 17), (22, 9), (23, 12), (24, 16), (25, 1), (27, 7), (29, 9), (32, 7), (33, 8), (34, 5), (35, 10), (36, 17), (37, 15), (40, 13), (43, 4), (45, 4), (46, 7), (48, 3), (49, 12)]) (.branch 29 (.dual 121 [(1, 120), (2, 33), (3, 4), (5, 60), (8, 60), (12, 27), (13, 90), (14, 20), (15, 8), (18, 7), (19, 11), (21, 60), (23, 88), (24, 30), (25, 7), (27, 56), (31, 83), (33, 60), (36, 60), (37, 120), (40, 79), (42, 89), (43, 4), (45, 4), (46, 60), (47, 13), (48, 19), (49, 60)]) (.dual 30 [(1, 30), (5, 3), (8, 3), (10, 6), (11, 6), (12, 9), (13, 18), (15, 2), (19, 5), (21, 27), (23, 23), (24, 12), (27, 18), (28, 21), (29, 6), (31, 18), (33, 6), (34, 15), (35, 24), (36, 27), (37, 3), (40, 28), (42, 25), (43, 2), (45, 2), (46, 3), (48, 7), (49, 12)])))) (.branch 11 (.branch 4 (.dual 1000 [(1, 1000), (3, 417), (6, 487), (7, 426), (13, 9), (14, 200), (15, 357), (18, 409), (19, 313), (21, 1000), (22, 478), (23, 52), (24, 17), (25, 348), (27, 583), (29, 213), (31, 87), (34, 787), (36, 1000), (37, 213), (39, 574), (40, 165), (43, 443), (44, 548), (45, 417), (47, 278), (48, 191)]) (.branch 48 (.dual 24 [(1, 24), (2, 1), (3, 10), (4, 1), (5, 11), (6, 6), (7, 9), (8, 13), (14, 7), (19, 11), (21, 13), (22, 11), (24, 7), (27, 14), (31, 9), (34, 11), (35, 13), (36, 11), (37, 9), (39, 15), (40, 4), (43, 17), (44, 7), (45, 9), (46, 10), (47, 13)]) (.branch 31 (.dual 1000 [(1, 1000), (2, 37), (3, 444), (4, 37), (5, 481), (7, 519), (8, 519), (13, 111), (14, 259), (15, 370), (19, 370), (21, 519), (22, 370), (25, 630), (27, 556), (34, 481), (35, 519), (36, 481), (37, 519), (39, 481), (40, 111), (42, 370), (44, 370), (45, 407), (46, 444), (47, 259), (48, 370)]) (.branch 29 (.dual 61 [(1, 60), (2, 15), (3, 36), (4, 12), (5, 48), (6, 44), (7, 16), (8, 60), (12, 12), (13, 7), (14, 16), (15, 30), (18, 46), (21, 12), (22, 16), (23, 16), (24, 9), (25, 23), (27, 24), (37, 28), (39, 32), (43, 14), (44, 28), (45, 10), (46, 36), (47, 14), (48, 14)]) (.dual 5 [(1, 4), (5, 1), (6, 5), (8, 1), (13, 2), (15, 2), (18, 4), (21, 4), (22, 1), (23, 2), (24, 1), (25, 2), (27, 3), (28, 4), (32, 1), (34, 4), (35, 5), (36, 4), (39, 1), (40, 2), (43, 1), (44, 2), (45, 2), (46, 1), (47, 1), (48, 1)]))))) (.unit 49 8 (.branch 42 (.dual 1001 [(1, 1000), (2, 233), (7, 534), (10, 534), (11, 397), (13, 137), (15, 205), (18, 411), (21, 534), (22, 192), (23, 370), (24, 123), (25, 205), (27, 370), (29, 466), (31, 466), (33, 233), (35, 534), (36, 1000), (37, 68), (39, 466), (40, 370), (43, 658), (44, 205), (45, 397), (46, 466), (47, 425), (48, 14)]) (.branch 37 (.dual 30 [(1, 30), (2, 15), (6, 21), (7, 4), (11, 30), (12, 9), (14, 21), (19, 17), (21, 15), (23, 13), (24, 9), (25, 4), (29, 15), (35, 15), (36, 30), (39, 15), (40, 9), (42, 4), (43, 4), (44, 17), (45, 6), (46, 15), (48, 13)]) (.branch 33 (.dual 12 [(1, 12), (2, 5), (6, 10), (7, 1), (10, 12), (14, 10), (18, 2), (19, 8), (21, 12), (22, 5), (23, 4), (25, 1), (28, 4), (35, 7), (36, 12), (39, 7), (40, 2), (42, 1), (43, 1), (44, 11), (45, 5), (48, 2)]) (.unit 11 10 (.dual 1001 [(1, 898), (3, 388), (5, 102), (6, 755), (13, 184), (14, 388), (15, 122), (19, 673), (21, 898), (22, 469), (23, 122), (24, 245), (25, 184), (27, 796), (28, 388), (32, 102), (35, 612), (36, 898), (39, 612), (40, 408), (42, 245), (43, 245), (44, 571), (45, 204), (46, 102), (47, 82), (48, 327)])))))))))
private theorem check_subCert_13 : checkCert subCert_13 2200097193984 562949953552387 14 = true := by rfl
private def subCert_14 : DomCert := (.branch 34 (.branch 30 (.branch 7 (.branch 18 (.dual 16 [(0, 8), (2, 3), (3, 7), (9, 8), (11, 8), (12, 6), (13, 4), (14, 7), (16, 1), (21, 16), (23, 9), (24, 12), (25, 4), (27, 1), (28, 10), (32, 15), (35, 6), (37, 6), (40, 1), (42, 9), (45, 5), (47, 7), (49, 8)]) (.dual 10 [(0, 5), (2, 3), (3, 1), (9, 5), (11, 5), (12, 2), (13, 7), (14, 2), (15, 2), (16, 4), (18, 1), (19, 7), (21, 10), (27, 4), (28, 5), (31, 9), (32, 6), (35, 5), (37, 5), (40, 5), (42, 1), (43, 1), (45, 1), (47, 1), (48, 9), (49, 5)])) (.branch 19 (.dual 12 [(0, 6), (6, 11), (7, 1), (9, 6), (11, 6), (14, 1), (15, 9), (16, 6), (21, 12), (22, 1), (23, 3), (24, 1), (25, 1), (27, 6), (32, 6), (35, 12), (37, 6), (39, 6), (40, 2), (43, 2), (44, 10), (45, 6), (48, 8), (49, 6)]) (.branch 12 (.dual 120 [(0, 60), (2, 60), (6, 19), (7, 39), (9, 60), (11, 60), (16, 60), (18, 75), (19, 42), (21, 120), (22, 9), (23, 9), (24, 22), (25, 36), (27, 60), (28, 60), (31, 3), (32, 60), (35, 60), (37, 51), (40, 51), (42, 59), (43, 61), (44, 59), (47, 69), (49, 60)]) (.branch 42 (.dual 4 [(0, 1), (3, 1), (7, 2), (9, 2), (11, 2), (13, 1), (15, 2), (16, 2), (18, 3), (21, 3), (22, 2), (25, 1), (27, 1), (31, 1), (32, 2), (35, 3), (37, 2), (38, 1), (39, 2), (43, 2), (44, 1), (45, 3), (46, 1), (47, 2), (49, 2)]) (.dual 8 [(0, 4), (6, 2), (9, 4), (11, 4), (13, 3), (16, 4), (18, 4), (19, 4), (21, 8), (22, 4), (24, 2), (25, 3), (27, 4), (32, 4), (35, 8), (39, 8), (40, 4), (42, 6), (43, 2), (44, 3), (45, 4), (47, 4), (49, 4)]))))) (.unit 30 20 (.branch 0 (.branch 23 (.dual 20 [(3, 7), (6, 9), (7, 5), (9, 20), (11, 10), (12, 5), (13, 8), (15, 14), (17, 20), (18, 9), (19, 6), (24, 1), (25, 11), (26, 10), (28, 10), (31, 1), (33, 3), (35, 10), (37, 10), (40, 6), (42, 5), (43, 1), (44, 6), (45, 7), (46, 10)]) (.branch 12 (.dual 12 [(2, 7), (6, 3), (7, 3), (9, 12), (11, 10), (14, 4), (17, 12), (18, 3), (19, 2), (22, 1), (23, 5), (24, 3), (26, 3), (28, 9), (31, 3), (33, 2), (35, 3), (37, 2), (40, 3), (42, 3), (43, 5), (44, 6), (46, 9), (47, 4), (48, 4)]) (.dual 10 [(2, 4), (3, 1), (6, 2), (9, 10), (11, 9), (12, 1), (13, 4), (14, 4), (17, 10), (18, 1), (22, 5), (23, 4), (24, 3), (26, 5), (28, 4), (31, 4), (35, 5), (37, 1), (39, 5), (42, 4), (43, 2), (44, 3), (45, 5), (46, 5), (47, 5), (48, 5)]))) (.unit 0 38 (.unit 1 32 (.branch 12 (.dual 4 [(2, 3), (6, 1), (7, 1), (14, 1), (17, 4), (18, 1), (19, 1), (23, 2), (24, 1), (27, 1), (28, 3), (31, 1), (35, 1), (37, 1), (40, 1), (42, 1), (43, 2), (44, 2), (46, 3), (47, 1), (48, 1), (49, 4)]) (.dual 60 [(3, 39), (6, 20), (7, 8), (12, 23), (13, 28), (14, 8), (15, 32), (17, 60), (18, 13), (19, 12), (22, 23), (23, 1), (24, 14), (25, 24), (27, 21), (28, 6), (31, 12), (35, 21), (37, 31), (39, 23), (40, 5), (42, 20), (44, 9), (45, 16), (46, 39), (47, 14), (48, 22), (49, 60)]))))))) (.branch 44 (.branch 28 (.branch 32 (.dual 1000 [(0, 1000), (3, 500), (6, 392), (8, 1000), (10, 554), (11, 446), (12, 676), (14, 135), (15, 324), (17, 500), (18, 216), (19, 257), (21, 500), (22, 446), (23, 108), (25, 541), (27, 54), (30, 500), (31, 392), (35, 500), (40, 230), (42, 216), (43, 324), (45, 270), (46, 500), (47, 311), (48, 135)]) (.dual 241 [(0, 240), (3, 76), (6, 99), (8, 240), (10, 137), (11, 103), (12, 164), (14, 23), (15, 50), (16, 240), (18, 42), (19, 76), (22, 103), (23, 34), (25, 141), (26, 164), (30, 240), (31, 99), (35, 164), (40, 88), (42, 42), (43, 76), (45, 76), (46, 76), (47, 80), (48, 23)])) (.branch 10 (.dual 20 [(0, 20), (3, 6), (6, 8), (8, 20), (12, 2), (14, 2), (15, 4), (16, 20), (18, 4), (19, 6), (22, 8), (23, 4), (25, 9), (28, 6), (29, 14), (30, 20), (31, 8), (33, 14), (39, 12), (40, 8), (42, 4), (43, 9), (45, 6), (46, 20), (47, 6), (48, 2)]) (.dual 10 [(0, 10), (2, 8), (3, 1), (6, 2), (8, 10), (10, 1), (11, 9), (12, 1), (14, 2), (15, 2), (16, 10), (18, 2), (23, 2), (25, 4), (28, 1), (29, 9), (30, 10), (31, 6), (37, 8), (39, 8), (42, 2), (43, 4), (45, 1), (46, 10), (47, 6), (48, 2)]))) (.branch 28 (.branch 31 (.dual 6 [(0, 6), (3, 2), (7, 4), (8, 6), (10, 4), (11, 2), (12, 2), (13, 2), (14, 1), (15, 2), (16, 4), (17, 2), (19, 3), (21, 2), (22, 2), (25, 3), (26, 2), (27, 2), (30, 4), (35, 4), (40, 2), (42, 2), (44, 2), (45, 2), (46, 2), (47, 1), (48, 3)]) (.branch 15 (.dual 20 [(0, 20), (2, 4), (3, 6), (6, 9), (7, 7), (8, 20), (10, 11), (11, 9), (12, 1), (13, 9), (16, 15), (17, 5), (18, 9), (19, 9), (21, 5), (22, 9), (23, 11), (24, 14), (26, 5), (27, 5), (30, 15), (31, 2), (35, 10), (42, 2), (43, 6), (44, 4), (45, 10), (46, 10)]) (.branch 6 (.dual 16 [(0, 16), (3, 6), (8, 16), (10, 11), (11, 5), (12, 8), (13, 4), (14, 12), (15, 4), (16, 11), (17, 5), (18, 8), (19, 4), (21, 5), (22, 5), (23, 4), (24, 13), (26, 5), (27, 5), (30, 11), (35, 10), (40, 7), (44, 3), (45, 3), (46, 6), (47, 3), (48, 3)]) (.dual 10 [(0, 10), (3, 2), (6, 4), (7, 6), (8, 10), (10, 9), (11, 1), (12, 4), (13, 4), (14, 5), (15, 3), (16, 6), (17, 4), (18, 5), (21, 4), (22, 1), (23, 3), (24, 7), (26, 4), (27, 4), (30, 6), (31, 3), (35, 8), (40, 6), (42, 1), (43, 1), (45, 2), (46, 2), (47, 4), (48, 2)])))) (.branch 3 (.branch 31 (.dual 5 [(0, 5), (7, 3), (8, 5), (10, 3), (11, 2), (12, 2), (14, 1), (15, 1), (16, 5), (19, 2), (22, 2), (23, 1), (25, 3), (29, 5), (30, 5), (40, 2), (42, 2), (43, 1), (44, 2), (45, 3), (46, 5), (47, 1), (48, 1)]) (.branch 25 (.dual 8 [(0, 8), (6, 3), (8, 8), (11, 8), (12, 3), (14, 3), (15, 3), (16, 8), (18, 5), (22, 4), (23, 3), (29, 8), (30, 8), (31, 3), (40, 1), (42, 2), (44, 5), (45, 5), (46, 8), (47, 1)]) (.unit 24 24 (.dual 5 [(0, 5), (6, 3), (7, 2), (8, 5), (11, 5), (12, 2), (14, 2), (16, 5), (18, 4), (22, 3), (29, 5), (30, 5), (40, 2), (43, 3), (45, 3), (46, 5), (47, 1), (48, 1)])))) (.branch 43 (.branch 19 (.dual 8 [(0, 8), (3, 2), (6, 3), (7, 2), (8, 8), (10, 2), (11, 2), (12, 4), (15, 6), (16, 8), (23, 2), (24, 2), (28, 2), (29, 6), (30, 8), (31, 2), (33, 4), (37, 4), (40, 2), (44, 3), (45, 4), (46, 8), (48, 6)]) (.dual 10 [(0, 10), (2, 6), (3, 1), (8, 10), (10, 1), (12, 3), (15, 2), (16, 10), (18, 4), (19, 2), (24, 6), (28, 1), (29, 9), (30, 10), (33, 9), (37, 8), (39, 6), (40, 2), (42, 8), (44, 4), (45, 1), (46, 10), (47, 6), (48, 4)])) (.branch 42 (.dual 120 [(0, 120), (2, 93), (3, 9), (7, 72), (8, 120), (10, 9), (11, 9), (13, 69), (15, 27), (16, 120), (18, 45), (23, 18), (24, 27), (25, 30), (28, 9), (29, 111), (30, 120), (31, 48), (33, 102), (37, 102), (39, 33), (43, 36), (44, 15), (45, 18), (46, 120), (47, 75), (48, 27)]) (.branch 19 (.dual 5 [(0, 5), (2, 5), (6, 3), (8, 5), (13, 4), (14, 5), (16, 5), (25, 2), (29, 5), (30, 5), (31, 2), (33, 5), (37, 5), (39, 1), (44, 1), (46, 5), (48, 3)]) (.dual 16 [(0, 16), (2, 16), (7, 9), (8, 16), (13, 11), (14, 7), (16, 16), (18, 9), (19, 7), (24, 7), (25, 7), (29, 16), (30, 16), (33, 16), (37, 16), (39, 5), (42, 7), (43, 2), (44, 2), (46, 16), (47, 9)]))))))))
private theorem check_subCert_14 : checkCert subCert_14 2267742732336 562949953552418 14 = true := by rfl
private def subCert_15 : DomCert := (.branch 40 (.branch 24 (.branch 35 (.branch 41 (.dual 6 [(0, 6), (6, 4), (7, 1), (8, 6), (11, 5), (13, 1), (16, 6), (18, 2), (19, 1), (23, 3), (28, 5), (30, 6), (33, 1), (37, 1), (42, 1), (43, 5), (45, 5), (46, 6), (47, 2), (48, 1)]) (.unit 41 21 (.dual 6 [(0, 6), (5, 6), (6, 4), (7, 1), (8, 6), (11, 5), (13, 1), (18, 2), (19, 1), (23, 3), (28, 5), (30, 6), (32, 6), (33, 1), (37, 1), (42, 1), (43, 5), (45, 5), (47, 2), (48, 1)]))) (.branch 19 (.dual 5 [(0, 3), (3, 3), (4, 3), (6, 3), (7, 2), (8, 1), (9, 2), (10, 2), (11, 1), (12, 2), (13, 1), (14, 2), (16, 1), (23, 2), (26, 2), (27, 1), (28, 1), (29, 2), (30, 5), (32, 2), (35, 2), (36, 2), (37, 2), (41, 5), (43, 2), (45, 2), (48, 3), (49, 2)]) (.branch 33 (.dual 16 [(0, 8), (4, 8), (6, 6), (7, 9), (9, 8), (10, 8), (12, 6), (13, 1), (14, 6), (18, 10), (19, 3), (23, 3), (26, 8), (29, 7), (30, 16), (32, 8), (35, 8), (36, 8), (37, 8), (39, 1), (41, 16), (42, 1), (43, 9), (45, 8), (47, 10), (48, 3), (49, 8)]) (.dual 1 [(0, 1), (3, 1), (4, 1), (8, 1), (11, 1), (13, 1), (16, 1), (18, 1), (27, 1), (28, 1), (30, 1), (41, 1), (42, 1), (47, 1)])))) (.branch 6 (.branch 48 (.branch 41 (.dual 120 [(0, 99), (3, 49), (4, 35), (8, 64), (9, 21), (10, 42), (11, 56), (12, 7), (14, 60), (16, 64), (19, 60), (24, 64), (26, 35), (27, 14), (28, 71), (30, 120), (32, 21), (34, 14), (35, 35), (36, 35), (37, 7), (39, 42), (43, 56), (44, 56), (45, 71), (46, 49), (47, 60), (49, 21)]) (.unit 41 21 (.dual 60 [(0, 49), (3, 20), (4, 24), (5, 29), (8, 33), (9, 11), (10, 13), (11, 36), (12, 16), (14, 30), (16, 4), (19, 30), (24, 38), (26, 16), (27, 4), (28, 40), (29, 9), (30, 60), (32, 40), (34, 4), (35, 7), (36, 16), (37, 7), (39, 4), (43, 22), (44, 22), (45, 40), (47, 30), (49, 11)]))) (.branch 31 (.dual 2 [(0, 2), (4, 2), (8, 2), (11, 2), (14, 1), (19, 1), (23, 1), (25, 1), (28, 2), (30, 2), (32, 2), (41, 2), (44, 2), (45, 2), (48, 1)]) (.branch 41 (.dual 24 [(0, 19), (3, 8), (4, 8), (8, 14), (9, 5), (10, 6), (11, 13), (12, 5), (14, 23), (16, 14), (18, 22), (19, 1), (23, 22), (24, 5), (25, 1), (26, 5), (27, 3), (28, 16), (29, 3), (30, 24), (32, 5), (35, 5), (36, 5), (37, 2), (39, 3), (44, 19), (45, 16), (46, 11), (47, 1), (48, 1), (49, 5)]) (.unit 41 21 (.dual 24 [(0, 20), (3, 8), (4, 11), (5, 13), (8, 13), (9, 4), (10, 3), (11, 15), (12, 8), (14, 23), (18, 23), (23, 21), (24, 21), (25, 1), (26, 7), (28, 16), (29, 5), (30, 24), (32, 17), (33, 1), (34, 3), (36, 7), (37, 3), (44, 3), (45, 16), (47, 1), (48, 1), (49, 4)]))))) (.branch 19 (.branch 46 (.dual 12 [(0, 11), (3, 3), (6, 2), (7, 3), (8, 10), (9, 1), (10, 2), (11, 6), (12, 3), (14, 10), (16, 10), (23, 8), (24, 2), (28, 6), (30, 12), (31, 8), (32, 1), (33, 3), (35, 6), (36, 1), (37, 4), (41, 12), (43, 2), (44, 7), (45, 9), (48, 4), (49, 1)]) (.branch 41 (.dual 120 [(0, 99), (3, 35), (4, 56), (7, 14), (8, 64), (9, 21), (10, 14), (11, 85), (12, 21), (14, 120), (16, 64), (23, 113), (24, 7), (26, 35), (28, 78), (29, 28), (30, 120), (31, 113), (32, 21), (34, 14), (36, 35), (37, 7), (39, 7), (44, 99), (45, 85), (46, 64), (48, 7), (49, 21)]) (.unit 41 21 (.dual 120 [(0, 99), (3, 35), (4, 56), (5, 64), (7, 14), (8, 64), (9, 21), (10, 14), (11, 85), (12, 21), (14, 120), (23, 113), (24, 7), (26, 35), (28, 78), (29, 28), (30, 120), (31, 113), (32, 85), (34, 14), (36, 35), (37, 7), (39, 7), (44, 99), (45, 85), (48, 7), (49, 21)])))) (.branch 33 (.dual 3 [(0, 3), (4, 2), (7, 1), (8, 2), (12, 1), (25, 3), (26, 1), (28, 1), (30, 3), (31, 3), (32, 2), (34, 1), (35, 1), (36, 1), (37, 2), (41, 3), (42, 3), (44, 2), (45, 2), (47, 3)]) (.dual 4 [(0, 4), (3, 2), (4, 2), (5, 1), (8, 4), (11, 4), (16, 3), (25, 4), (27, 2), (28, 4), (30, 4), (31, 4), (32, 1), (41, 3), (42, 4), (44, 4), (45, 2), (46, 1), (47, 4)]))))) (.branch 18 (.branch 14 (.branch 31 (.dual 20 [(0, 17), (2, 10), (4, 13), (7, 2), (8, 10), (9, 3), (10, 6), (11, 8), (13, 9), (16, 10), (23, 9), (25, 11), (26, 7), (27, 9), (28, 9), (30, 20), (32, 3), (33, 3), (34, 4), (35, 7), (36, 7), (37, 2), (39, 9), (40, 9), (41, 20), (44, 9), (45, 1), (47, 11), (49, 3)]) (.branch 46 (.dual 12 [(0, 12), (2, 5), (6, 12), (8, 12), (11, 8), (12, 4), (13, 6), (16, 1), (23, 4), (24, 6), (25, 6), (27, 1), (28, 8), (30, 12), (32, 11), (33, 3), (35, 4), (37, 4), (40, 4), (41, 12), (45, 2), (47, 8)]) (.dual 24 [(0, 23), (2, 12), (4, 23), (6, 24), (8, 16), (9, 1), (10, 1), (11, 10), (12, 7), (13, 12), (16, 2), (23, 9), (24, 12), (25, 12), (26, 7), (27, 2), (28, 17), (29, 1), (30, 24), (32, 15), (33, 12), (34, 6), (36, 7), (37, 6), (40, 9), (41, 24), (45, 3), (47, 15), (49, 1)]))) (.branch 32 (.branch 37 (.dual 6 [(0, 6), (2, 3), (4, 6), (13, 2), (15, 3), (23, 3), (24, 2), (25, 2), (27, 3), (30, 6), (33, 3), (34, 6), (36, 6), (39, 4), (40, 3), (41, 6), (42, 6), (43, 2), (44, 2)]) (.dual 6 [(0, 6), (2, 3), (4, 6), (6, 1), (8, 1), (10, 2), (11, 1), (13, 2), (15, 6), (22, 6), (24, 2), (25, 2), (27, 2), (28, 3), (30, 6), (33, 3), (34, 3), (36, 5), (39, 3), (41, 6), (42, 5), (43, 2), (44, 2), (45, 1)])) (.branch 3 (.branch 37 (.dual 16 [(0, 13), (4, 10), (5, 3), (7, 4), (8, 6), (9, 3), (11, 13), (12, 2), (14, 4), (15, 1), (16, 10), (23, 10), (24, 4), (25, 4), (26, 3), (27, 3), (29, 6), (30, 16), (32, 6), (34, 3), (39, 4), (40, 6), (41, 13), (42, 12), (43, 7), (44, 7), (45, 10), (46, 3), (47, 4), (49, 3)]) (.dual 2 [(0, 2), (4, 2), (8, 2), (11, 2), (15, 2), (16, 2), (22, 2), (25, 1), (28, 2), (30, 2), (41, 2), (42, 2), (43, 1), (44, 1), (45, 2)])) (.dual 3 [(0, 3), (2, 3), (8, 3), (11, 3), (13, 1), (15, 3), (16, 3), (22, 3), (24, 1), (25, 1), (26, 3), (30, 3), (35, 3), (39, 2), (41, 3), (42, 3), (43, 1), (44, 1)])))) (.branch 10 (.branch 35 (.branch 41 (.dual 10 [(0, 10), (2, 2), (6, 2), (7, 2), (8, 10), (13, 4), (14, 1), (15, 4), (16, 10), (18, 3), (19, 6), (22, 5), (25, 2), (28, 5), (30, 10), (31, 5), (33, 8), (39, 3), (40, 5), (42, 1), (43, 3), (44, 3), (45, 2), (46, 10), (48, 5)]) (.unit 41 21 (.dual 10 [(0, 10), (2, 3), (5, 10), (6, 2), (7, 2), (8, 10), (13, 4), (14, 1), (15, 4), (18, 3), (19, 6), (22, 5), (25, 2), (28, 5), (30, 10), (31, 5), (32, 10), (33, 7), (39, 3), (40, 4), (42, 1), (43, 3), (44, 3), (45, 3), (48, 5)]))) (.branch 31 (.dual 240 [(0, 175), (2, 44), (3, 87), (4, 175), (7, 65), (8, 109), (9, 65), (12, 65), (13, 87), (15, 120), (16, 109), (19, 120), (22, 153), (25, 153), (26, 65), (27, 109), (28, 44), (29, 131), (30, 240), (32, 65), (33, 44), (35, 65), (36, 65), (39, 65), (40, 87), (41, 240), (42, 120), (44, 87), (45, 22), (48, 87), (49, 65)]) (.branch 22 (.dual 20 [(0, 19), (2, 5), (3, 8), (4, 19), (6, 10), (8, 18), (9, 1), (12, 2), (13, 10), (14, 5), (15, 10), (16, 18), (18, 10), (19, 5), (24, 6), (26, 1), (27, 6), (28, 17), (29, 2), (30, 20), (31, 10), (32, 1), (33, 6), (35, 1), (36, 1), (39, 1), (41, 20), (43, 4), (44, 3), (45, 7), (47, 4), (48, 10), (49, 1)]) (.branch 3 (.dual 2 [(0, 2), (4, 2), (6, 1), (8, 2), (13, 1), (16, 2), (18, 1), (19, 1), (22, 1), (23, 1), (24, 1), (27, 2), (28, 1), (30, 2), (31, 1), (39, 1), (40, 2), (41, 2), (43, 1)]) (.dual 8 [(0, 6), (2, 4), (3, 2), (4, 6), (6, 6), (8, 4), (9, 2), (12, 4), (13, 2), (14, 1), (15, 5), (16, 4), (18, 7), (19, 1), (22, 7), (23, 1), (24, 6), (26, 2), (28, 1), (29, 4), (30, 8), (31, 2), (32, 2), (33, 6), (35, 2), (36, 2), (39, 2), (40, 2), (41, 8), (43, 2), (49, 2)]))))) (.branch 34 (.branch 31 (.branch 3 (.dual 8 [(0, 4), (4, 8), (7, 1), (9, 4), (11, 4), (13, 2), (15, 4), (19, 4), (22, 3), (25, 3), (27, 4), (28, 5), (30, 8), (32, 4), (36, 4), (39, 2), (40, 4), (41, 8), (42, 4), (44, 5), (45, 4), (48, 5), (49, 4)]) (.dual 120 [(0, 111), (2, 92), (3, 9), (4, 9), (7, 28), (9, 9), (11, 102), (12, 28), (13, 46), (14, 14), (15, 53), (19, 53), (22, 46), (25, 60), (26, 111), (28, 18), (30, 120), (32, 9), (33, 9), (35, 102), (36, 111), (37, 55), (39, 46), (40, 18), (41, 120), (42, 53), (44, 46), (47, 14), (48, 60), (49, 9)])) (.branch 24 (.branch 2 (.dual 4 [(0, 4), (6, 2), (7, 2), (11, 4), (12, 2), (13, 2), (14, 1), (15, 2), (18, 2), (19, 1), (26, 4), (30, 4), (35, 4), (36, 4), (37, 4), (41, 4), (47, 1), (48, 2)]) (.dual 20 [(0, 14), (2, 9), (3, 4), (4, 9), (5, 2), (6, 10), (7, 10), (9, 6), (11, 14), (13, 10), (15, 10), (18, 10), (19, 10), (26, 9), (27, 1), (28, 10), (30, 20), (32, 8), (35, 7), (36, 12), (37, 10), (40, 10), (41, 18), (43, 10), (45, 10), (46, 2), (48, 10), (49, 6)])) (.unit 31 6 (.branch 37 (.dual 20 [(0, 16), (2, 9), (4, 9), (9, 4), (11, 16), (12, 6), (14, 10), (18, 10), (19, 10), (23, 10), (24, 13), (26, 11), (27, 4), (30, 20), (32, 4), (35, 11), (36, 16), (39, 13), (40, 10), (41, 20), (43, 7), (44, 7), (45, 1), (49, 4)]) (.dual 241 [(0, 177), (2, 114), (3, 25), (4, 114), (5, 13), (9, 63), (11, 177), (14, 114), (15, 114), (16, 51), (18, 114), (19, 126), (22, 227), (24, 101), (25, 114), (26, 114), (27, 38), (28, 139), (30, 240), (32, 76), (35, 101), (36, 114), (39, 101), (40, 13), (41, 227), (43, 13), (44, 139), (45, 88), (46, 13), (48, 13), (49, 63)]))))) (.branch 46 (.branch 25 (.branch 47 (.dual 2 [(0, 2), (2, 1), (8, 2), (10, 1), (11, 1), (13, 1), (14, 1), (16, 2), (18, 1), (22, 1), (27, 1), (29, 1), (30, 2), (31, 1), (35, 1), (39, 1), (40, 1), (41, 2), (42, 1), (44, 1)]) (.dual 8 [(0, 8), (2, 3), (3, 1), (5, 3), (6, 1), (7, 1), (8, 8), (10, 6), (11, 2), (13, 5), (15, 8), (16, 5), (18, 1), (19, 7), (22, 1), (23, 7), (27, 5), (28, 1), (29, 3), (30, 8), (31, 6), (32, 3), (35, 3), (39, 3), (41, 5), (44, 2)])) (.dual 8 [(0, 8), (2, 1), (7, 2), (8, 8), (10, 7), (11, 1), (13, 2), (15, 1), (16, 8), (19, 7), (24, 3), (27, 7), (29, 1), (30, 8), (31, 5), (35, 7), (37, 1), (39, 6), (40, 7), (41, 8), (42, 1), (43, 6), (48, 8)])) (.branch 48 (.dual 10 [(0, 10), (2, 10), (4, 10), (7, 3), (11, 10), (13, 3), (14, 3), (15, 1), (19, 6), (22, 7), (24, 4), (26, 10), (30, 10), (31, 6), (34, 10), (36, 10), (37, 3), (39, 7), (41, 10), (42, 1), (43, 4), (47, 3)]) (.branch 47 (.dual 3 [(0, 3), (2, 2), (4, 3), (7, 1), (11, 3), (12, 1), (13, 1), (14, 2), (18, 2), (26, 3), (30, 3), (31, 1), (34, 3), (36, 3), (37, 2), (39, 1), (40, 1), (41, 3), (42, 1), (44, 1), (48, 3)]) (.dual 8 [(0, 8), (2, 8), (4, 8), (6, 2), (7, 2), (11, 8), (13, 5), (15, 8), (18, 2), (19, 6), (23, 3), (25, 3), (26, 8), (30, 8), (31, 4), (34, 8), (36, 8), (37, 5), (39, 3), (41, 8), (44, 1), (48, 5)]))))))))
private theorem check_subCert_15 : checkCert subCert_15 0 562949953552418 15 = true := by rfl

private lemma no_dom15 (D : Finset (Fin 50)) (hD : G50.IsDominating (D : Set (Fin 50)))
    (hcard : D.card ≤ 15) : False := by
  have hinit : ValidState D 0 0 15 := by
    refine ⟨?_, ?_, hcard⟩
    · intro u _
      rcases hD u with hu | ⟨v, hv, huv⟩
      · exact ⟨u, Finset.mem_coe.mp hu, (closedNbr_iff u u).mpr (Or.inl rfl)⟩
      · exact ⟨v, Finset.mem_coe.mp hv, (closedNbr_iff u v).mpr (Or.inr huv)⟩
    · intro v _; simp
  rcases validState_branch 49 0 0 15 (by decide) (by decide) D hinit with ⟨D1, hD1⟩ | hD0
  ·
    rcases validState_branch 15 562949953423617 562949953421312 14 (by decide) (by decide) D1 hD1 with ⟨D1, hD1⟩ | hD0
    ·
      rcases validState_branch 30 704786953455873 562949953454080 13 (by decide) (by decide) D1 hD1 with ⟨D1, hD1⟩ | hD0
      ·
        rcases validState_branch 12 704788028377347 562951027195904 12 (by decide) (by decide) D1 hD1 with ⟨D1, hD1⟩ | hD0
        ·
          exact checkCert_sound subCert_0 740522156292355 562951027200000 11 check_subCert_0 D1 hD1
        ·
          exact checkCert_sound subCert_1 704788028377347 562951027200000 12 check_subCert_1 D1 hD0
      ·
        rcases validState_branch 37 704786953455873 562951027195904 13 (by decide) (by decide) D1 hD0 with ⟨D1, hD1⟩ | hD0
        ·
          exact checkCert_sound subCert_2 704924665040129 563088466149376 12 check_subCert_2 D1 hD1
        ·
          exact checkCert_sound subCert_3 704786953455873 563088466149376 13 check_subCert_3 D1 hD0
    ·
      rcases validState_branch 43 562949953423617 562949953454080 14 (by decide) (by decide) D1 hD0 with ⟨D1, hD1⟩ | hD0
      ·
        rcases validState_branch 19 571746080024833 571746046476288 13 (by decide) (by decide) D1 hD1 with ⟨D1, hD1⟩ | hD0
        ·
          exact checkCert_sound subCert_4 716881615677697 571746047000576 12 check_subCert_4 D1 hD1
        ·
          exact checkCert_sound subCert_5 571746080024833 571746047000576 13 check_subCert_5 D1 hD0
      ·
        rcases validState_branch 24 562949953423617 571746046476288 14 (by decide) (by decide) D1 hD0 with ⟨D1, hD1⟩ | hD0
        ·
          exact checkCert_sound subCert_6 580544337283329 571746063253504 13 check_subCert_6 D1 hD1
        ·
          exact checkCert_sound subCert_7 562949953423617 571746063253504 14 check_subCert_7 D1 hD0
  ·
    rcases validState_branch 1 0 562949953421312 15 (by decide) (by decide) D hD0 with ⟨D1, hD1⟩ | hD0
    ·
      rcases validState_branch 28 5368709123 562949953421314 14 (by decide) (by decide) D1 hD1 with ⟨D1, hD1⟩ | hD0
      ·
        rcases validState_branch 42 693368782851 562950221856770 13 (by decide) (by decide) D1 hD1 with ⟨D1, hD1⟩ | hD0
        ·
          exact checkCert_sound subCert_8 5091415834691 567348268367874 12 check_subCert_8 D1 hD1
        ·
          exact checkCert_sound subCert_9 693368782851 567348268367874 13 check_subCert_9 D1 hD0
      ·
        rcases validState_branch 7 5368709123 562950221856770 14 (by decide) (by decide) D1 hD0 with ⟨D1, hD1⟩ | hD0
        ·
          exact checkCert_sound subCert_10 18147310567619 562950221856898 13 check_subCert_10 D1 hD1
        ·
          exact checkCert_sound subCert_11 5368709123 562950221856898 14 check_subCert_11 D1 hD0
    ·
      rcases validState_branch 17 0 562949953421314 15 (by decide) (by decide) D hD0 with ⟨D1, hD1⟩ | hD0
      ·
        rcases validState_branch 0 2200097193984 562949953552386 14 (by decide) (by decide) D1 hD1 with ⟨D1, hD1⟩ | hD0
        ·
          exact checkCert_sound subCert_12 565424928522243 562949953552387 13 check_subCert_12 D1 hD1
        ·
          exact checkCert_sound subCert_13 2200097193984 562949953552387 14 check_subCert_13 D1 hD0
      ·
        rcases validState_branch 5 0 562949953552386 15 (by decide) (by decide) D hD0 with ⟨D1, hD1⟩ | hD0
        ·
          exact checkCert_sound subCert_14 2267742732336 562949953552418 14 check_subCert_14 D1 hD1
        ·
          exact checkCert_sound subCert_15 0 562949953552418 15 check_subCert_15 D hD0


private lemma G50_dominationNumber : G50.dominationNumber = 16 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨D16, D16_isDominating, D16_card⟩
  · have hne : {n | ∃ D : Finset (Fin 50), G50.IsNDominatingSet n D}.Nonempty :=
      ⟨16, D16, D16_isDominating, D16_card⟩
    apply le_csInf hne
    rintro n ⟨D, hD, rfl⟩
    by_contra hlt
    exact no_dom15 D hD (by omega)

end CubicCounterexample

open scoped Classical in
/-- Afrasyab's Theorem 1 gives a 50-vertex connected cubic graph with domination number 16
and edge domination number 15. -/
public theorem cubic_counterexample : ∃ G : SimpleGraph (Fin 50), G.Connected ∧ G.IsRegularOfDegree 3 ∧
    G.dominationNumber = 16 ∧ G.saturationNumber = 15 :=
  ⟨CubicCounterexample.G50,
   CubicCounterexample.G50_connected,
   (by convert CubicCounterexample.G50_regular),
   CubicCounterexample.G50_dominationNumber,
   CubicCounterexample.G50_saturationNumber⟩

/-- The universal inequality in Conjecture 1 of Baste et al. fails already at degree three. -/
public theorem conjecture_one : ¬ (∀ d : ℕ, 1 ≤ d → DominationBound d) := by
  classical
  intro h
  obtain ⟨G, _, hreg, hdom, hsat⟩ := cubic_counterexample
  have hle := h 3 (by decide) 50 G hreg
  omega

end Arxiv.«1906.10420»
