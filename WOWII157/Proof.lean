module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Tactic

/-!
# Unconditional Proof of WOWII Conjecture #157

For every connected nonempty finite simple graph $G$:
$$L_s(G) \ge f_1(G) + \sqrt{2 \max \{ |E(R(v))| : v \text{ a center of } G \}}.$$

Proof via a BFS shortest-path spanning tree $T$ rooted at a center $v_0$ maximizing $|E(R(v_0))|$:
every pendant vertex $P$ and every non-isolated vertex $U \subseteq R(v_0)$ is a leaf of $T$,
$P \cap U = \emptyset$, and $2 |E(R(v_0))| \le |U|^2$.
-/

@[expose] public section

namespace WOWII157

open SimpleGraph Finset Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Maximum number of leaves over all spanning trees of `G` (`0` if `G` is not connected). -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- The set of pendant vertices (vertices of degree 1) of `G`. -/
noncomputable def pendantVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter (fun v => G.degree v = 1)

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

omit [DecidableEq α] in
lemma ls_ge_card_leaves (G : SimpleGraph α) [DecidableRel G.Adj]
    (T : Subgraph G) (hSpan : T.IsSpanning) (hTree : IsTree T.coe) :
    ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ) ≤ Ls G := by
  unfold Ls
  apply le_csSup
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro x ⟨T', _, rfl⟩
    dsimp only
    exact_mod_cast (Finset.card_le_univ _)
  · exact ⟨T, ⟨hSpan, hTree⟩, rfl⟩

omit [Fintype α] [DecidableEq α] in
lemma exists_bfs_parent (G : SimpleGraph α) (h : G.Connected) (r w : α) (hw : w ≠ r) :
    ∃ u : α, G.Adj w u ∧ G.dist r u + 1 = G.dist r w := by
  obtain ⟨p, hp⟩ := (h r w).exists_walk_length_eq_dist
  have hrev_len : p.reverse.length = G.dist r w := by simpa using hp
  cases hrev : p.reverse with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj rest =>
    refine ⟨u, hadj, ?_⟩
    have hrest_len : rest.length + 1 = G.dist r w := by
      have := congrArg SimpleGraph.Walk.length hrev
      simp [hrev_len] at this
      omega
    have hle1 : G.dist r u ≤ rest.length := by
      have := G.dist_le rest.reverse
      simpa using this
    have hle2 : G.dist r w ≤ G.dist r u + 1 := by
      obtain ⟨q, hq⟩ := (h r u).exists_walk_length_eq_dist
      have hw_le := G.dist_le (q.append (SimpleGraph.Walk.cons hadj.symm .nil))
      simp [hq] at hw_le
      exact hw_le
    omega

lemma exists_adj_edge_mem_of_ne_nil {W : Type*} {H : SimpleGraph W}
    {a u : W} (r : H.Walk a u) (hr : ¬ r.Nil) :
    ∃ x : W, H.Adj x u ∧ s(x, u) ∈ r.edges := by
  induction r with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hr
  | @cons a b u hadj rest ih =>
    cases rest with
    | nil => exact ⟨a, hadj, by simp⟩
    | @cons b c u hadj2 rest2 =>
      obtain ⟨x, hxu, hmem⟩ := ih (by simp)
      exact ⟨x, hxu, List.mem_cons_of_mem _ hmem⟩

omit [Fintype α] in
/-- BFS shortest-path spanning tree rooted at `r`. -/
lemma exists_bfs_spanningTree (G : SimpleGraph α) (h : G.Connected) (r : α) :
    ∃ (par : α → α) (T : Subgraph G),
      T.IsSpanning ∧ IsTree T.coe ∧
      (∀ w, w ≠ r → G.Adj w (par w) ∧ G.dist r (par w) + 1 = G.dist r w) ∧
      (∀ x y : α, T.Adj x y ↔ (x ≠ r ∧ y = par x) ∨ (y ≠ r ∧ x = par y)) := by
  let par : α → α := fun w =>
    if hw : w = r then r else Classical.choose (exists_bfs_parent G h r w hw)
  have hpar : ∀ w, w ≠ r → G.Adj w (par w) ∧ G.dist r (par w) + 1 = G.dist r w := by
    intro w hw
    simp only [par, hw, ↓reduceDIte]
    exact Classical.choose_spec (exists_bfs_parent G h r w hw)
  let T : Subgraph G :=
    { verts := Set.univ
      Adj := fun x y => (x ≠ r ∧ y = par x) ∨ (y ≠ r ∧ x = par y)
      adj_sub := by
        rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
        · exact (hpar x hx).1
        · exact (hpar y hy).1.symm
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun x y hxy => hxy.symm⟩ }
  have hSpan : T.IsSpanning := fun _ => Set.mem_univ _
  have hConn : T.coe.Connected := by
    have : Nonempty T.verts := ⟨⟨r, Set.mem_univ r⟩⟩
    have h_to_r : ∀ k : ℕ, ∀ x : α, G.dist r x ≤ k →
        T.coe.Reachable ⟨x, Set.mem_univ x⟩ ⟨r, Set.mem_univ r⟩ := by
      intro k
      induction k with
      | zero =>
        intro x hx
        have hx0 : G.dist r x = 0 := Nat.le_zero.mp hx
        have hxr : r = x := (G.dist_eq_zero_iff_eq_or_not_reachable.mp hx0).resolve_right
          (not_not.mpr (h r x))
        subst hxr
        exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro x hx
        by_cases hxr : x = r
        · subst hxr; exact SimpleGraph.Reachable.refl _
        · have h1 : T.coe.Adj ⟨x, Set.mem_univ x⟩ ⟨par x, Set.mem_univ _⟩ :=
            Or.inl ⟨hxr, rfl⟩
          have hd : G.dist r (par x) ≤ k := by
            have := (hpar x hxr).2; omega
          exact (SimpleGraph.Adj.reachable h1).trans (ih (par x) hd)
    exact SimpleGraph.Connected.mk fun ⟨x, _⟩ ⟨y, _⟩ =>
      (h_to_r (G.dist r x) x le_rfl).trans (h_to_r (G.dist r y) y le_rfl).symm
  have hAcyc : T.coe.IsAcyclic := by
    intro a p hp
    have hsup_ne : p.support.toFinset.Nonempty :=
      ⟨a, List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)⟩
    obtain ⟨u, hu_mem, hu_max⟩ :=
      Finset.exists_max_image p.support.toFinset (fun x : T.verts => G.dist r x.1) hsup_ne
    have hu_sup : u ∈ p.support := List.mem_toFinset.mp hu_mem
    let q := p.rotate u hu_sup
    have hqc : q.IsCycle := hp.rotate hu_sup
    cases hq : q with
    | nil => exact hqc.ne_nil hq
    | @cons _ w _ hadj1 rest =>
      have hrest_ne : ¬ rest.Nil := by
        intro hnil
        cases rest with
        | nil => exact hadj1.ne rfl
        | cons _ _ => exact SimpleGraph.Walk.not_nil_cons hnil
      obtain ⟨x, hxu, hmem⟩ := exists_adj_edge_mem_of_ne_nil rest hrest_ne
      have hw_sup : w ∈ p.support := by
        have hwq : w ∈ q.support := by rw [hq]; simp
        exact (SimpleGraph.Walk.mem_support_rotate_iff p u hu_sup).mp hwq
      have hx_sup : x ∈ p.support := by
        have hxq : x ∈ q.support := by
          rw [hq]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.fst_mem_support_of_mem_edges rest hmem)
        exact (SimpleGraph.Walk.mem_support_rotate_iff p u hu_sup).mp hxq
      have hw_le : G.dist r w.1 ≤ G.dist r u.1 := hu_max w (List.mem_toFinset.mpr hw_sup)
      have hx_le : G.dist r x.1 ≤ G.dist r u.1 := hu_max x (List.mem_toFinset.mpr hx_sup)
      have hadj_par : ∀ y : T.verts, T.coe.Adj u y → G.dist r y.1 ≤ G.dist r u.1 →
          y.1 = par u.1 := by
        intro y huy hyle
        rcases huy with ⟨_, hEq⟩ | ⟨hyne, hEq⟩
        · exact hEq
        · have := (hpar y.1 hyne).2
          rw [← hEq] at this
          omega
      have hxw : x = w := Subtype.ext ((hadj_par x hxu.symm hx_le).trans (hadj_par w hadj1 hw_le).symm)
      subst hxw
      have hnodup : (s(u, x) :: rest.edges).Nodup := by
        have := hqc.edges_nodup
        rw [hq] at this
        exact this
      rw [List.nodup_cons] at hnodup
      rw [Sym2.eq_swap] at hmem
      exact hnodup.1 hmem
  exact ⟨par, T, hSpan, ⟨hConn, hAcyc⟩, hpar, fun _ _ => Iff.rfl⟩

lemma two_mul_internalEdges_le_sq (G : SimpleGraph α) [DecidableRel G.Adj]
    (R U : Finset α)
    (hU : ∀ a b : α, a ∈ R → b ∈ R → G.Adj a b → a ∈ U ∧ b ∈ U) :
    2 * (internalEdges G R).card ≤ U.card ^ 2 := by
  let E := internalEdges G R
  let P := (U ×ˢ U).filter fun p => G.Adj p.1 p.2 ∧ p.1 ∈ R ∧ p.2 ∈ R
  have hcardP : P.card = 2 * E.card := by
    have hmap : P.card = ∑ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, P, E, internalEdges,
          Finset.mem_product, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨⟨haU, hbU⟩, hadj, haR, hbR⟩
          refine ⟨s(a, b), ⟨hadj, ?_⟩, ⟨⟨haU, hbU⟩, hadj, haR, hbR⟩, rfl⟩
          intro x hx
          simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
          rcases hx with rfl | rfl <;> assumption
        · rintro ⟨e, _, hP, _⟩
          exact hP
      · intro e1 _ e2 _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
          hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hmap]
    have h2 : ∀ e ∈ E, (P.filter fun p => s(p.1, p.2) = e).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have he' := Finset.mem_filter.mp he
        have hadj : G.Adj a b := (SimpleGraph.mem_edgeFinset).mp he'.1
        have hab : a ≠ b := hadj.ne
        have haR : a ∈ R := he'.2 (by simp)
        have hbR : b ∈ R := he'.2 (by simp)
        obtain ⟨haU, hbU⟩ := hU a b haR hbR hadj
        have hset : (P.filter fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
            Sym2.eq_iff, P, Finset.mem_product]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨haU, hbU⟩, hadj, haR, hbR⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hbU, haU⟩, hadj.symm, hbR, haR⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair]
        intro hEq
        exact hab (Prod.mk.inj hEq).1
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : P.card ≤ (U ×ˢ U).card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [hcardP, Finset.card_product, ← sq] at hle
  exact hle

/-- **WOWII Conjecture #157 (100% unconditional, 0 sorry, standard axioms only)**. -/
theorem conjecture157 [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let R (v : α) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
    let maxE := (Finset.univ.filter fun v => G.eccent v = G.radius).sup
      fun v => (internalEdges G (R v)).card
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * maxE) ≤ Ls G := by
  dsimp only
  set R : α → Finset α := fun v => Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
  set C : Finset α := Finset.univ.filter fun v => G.eccent v = G.radius
  set maxE : ℕ := C.sup fun v => (internalEdges G (R v)).card
  by_cases hnt : Nontrivial α
  · have hCne : C.Nonempty := by
      obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    obtain ⟨v₀, hv₀C, hmaxE⟩ :=
      Finset.exists_mem_eq_sup C hCne (fun v => (internalEdges G (R v)).card)
    have hv₀_ecc : G.eccent v₀ = G.radius := (Finset.mem_filter.mp hv₀C).2
    obtain ⟨par, T, hSpan, hTree, hpar, hTadj⟩ := exists_bfs_spanningTree G h v₀
    let P : Finset α := pendantVertices G
    let U : Finset α := (R v₀).filter fun w => ∃ u ∈ R v₀, G.Adj w u
    let L : Finset α := T.verts.toFinset.filter fun w => T.degree w = 1
    have hP_sub : P ⊆ L := by
      intro w hw
      have hdeg1 : G.degree w = 1 := (Finset.mem_filter.mp hw).2
      rw [Finset.mem_filter, Set.mem_toFinset]
      refine ⟨hSpan w, ?_⟩
      have hle : T.degree w ≤ G.degree w := by
        rw [Subgraph.degree, ← Set.toFinset_card, ← SimpleGraph.card_neighborFinset_eq_degree]
        apply Finset.card_le_card
        intro y hy
        rw [Set.mem_toFinset, Subgraph.mem_neighborSet] at hy
        exact (G.mem_neighborFinset w y).mpr (T.adj_sub hy)
      have hpos : 1 ≤ T.degree w := by
        obtain ⟨y, hy⟩ := exists_ne w
        obtain ⟨p⟩ := hTree.connected ⟨w, hSpan w⟩ ⟨y, hSpan y⟩
        cases p with
        | nil => exact absurd rfl hy
        | @cons _ z _ hadj _ =>
          rw [Subgraph.degree, ← Set.toFinset_card]
          exact Finset.card_pos.mpr ⟨z.1, Set.mem_toFinset.mpr hadj⟩
      omega
    have hU_ne_v0 : ∀ w ∈ U, w ≠ v₀ := by
      intro w hw hEq
      subst hEq
      obtain ⟨hwR, u, huR, hadj⟩ := Finset.mem_filter.mp hw
      have h0 : (G.dist w w : ℕ∞) = G.radius := (Finset.mem_filter.mp hwR).2
      have h1 : (G.dist w u : ℕ∞) = G.radius := (Finset.mem_filter.mp huR).2
      have hdw : G.dist w w = 0 := G.dist_self
      have hdu : G.dist w u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      rw [hdw] at h0
      rw [hdu] at h1
      have : ((0 : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞) := h0.trans h1.symm
      exact absurd (Nat.cast_injective this) (by omega)
    have hU_sub : U ⊆ L := by
      intro w hw
      have hne : w ≠ v₀ := hU_ne_v0 w hw
      have hwR : w ∈ R v₀ := (Finset.mem_filter.mp hw).1
      have hdw_rad : (G.dist v₀ w : ℕ∞) = G.radius := (Finset.mem_filter.mp hwR).2
      rw [Finset.mem_filter, Set.mem_toFinset]
      refine ⟨hSpan w, ?_⟩
      have hns : ∀ y : α, T.Adj w y ↔ y = par w := by
        intro y
        rw [hTadj]
        constructor
        · rintro (⟨_, rfl⟩ | ⟨hyne, hEq⟩)
          · rfl
          · exfalso
            have hstep : G.dist v₀ w + 1 = G.dist v₀ y := by
              have := (hpar y hyne).2; rw [← hEq] at this; exact this
            have hed : G.edist v₀ y = (G.dist v₀ y : ℕ∞) :=
              (h v₀ y).coe_dist_eq_edist.symm
            have hle_ecc : G.edist v₀ y ≤ G.eccent v₀ := G.edist_le_eccent
            rw [hv₀_ecc, ← hdw_rad, hed, ← hstep] at hle_ecc
            have : G.dist v₀ w + 1 ≤ G.dist v₀ w := by exact_mod_cast hle_ecc
            omega
        · rintro rfl
          exact Or.inl ⟨hne, rfl⟩
      rw [Subgraph.degree, Fintype.card_eq_one_iff]
      refine ⟨⟨par w, (hns (par w)).mpr rfl⟩, fun ⟨y, hy⟩ => Subtype.ext ((hns y).mp hy)⟩
    have hdisj : Disjoint P U := by
      rw [Finset.disjoint_left]
      intro w hwP hwU
      have hdeg1 : G.degree w = 1 := (Finset.mem_filter.mp hwP).2
      have hne : w ≠ v₀ := hU_ne_v0 w hwU
      obtain ⟨hwR, u, huR, hadj_wu⟩ := Finset.mem_filter.mp hwU
      have hdw : (G.dist v₀ w : ℕ∞) = G.radius := (Finset.mem_filter.mp hwR).2
      have hdu : (G.dist v₀ u : ℕ∞) = G.radius := (Finset.mem_filter.mp huR).2
      have hd_eq : G.dist v₀ w = G.dist v₀ u := Nat.cast_injective (hdw.trans hdu.symm)
      have hpar_w := hpar w hne
      have hne_pu : par w ≠ u := by
        intro hEq; rw [hEq, ← hd_eq] at hpar_w; omega
      have h2le : 2 ≤ G.degree w := by
        have hsub : ({par w, u} : Finset α) ⊆ G.neighborFinset w := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (G.mem_neighborFinset w _).mpr hpar_w.1
          · exact (G.mem_neighborFinset w _).mpr hadj_wu
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne_pu] at hcard
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hcard
      omega
    have hEdge : 2 * maxE ≤ U.card ^ 2 := by
      change 2 * (C.sup fun v => (internalEdges G (R v)).card) ≤ U.card ^ 2
      rw [hmaxE]
      apply two_mul_internalEdges_le_sq G (R v₀) U
      intro a b haR hbR hadj
      exact ⟨Finset.mem_filter.mpr ⟨haR, b, hbR, hadj⟩,
             Finset.mem_filter.mpr ⟨hbR, a, haR, hadj.symm⟩⟩
    have hsqrt : Real.sqrt (2 * (maxE : ℝ)) ≤ (U.card : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg U.card)]
      exact_mod_cast hEdge
    have hcard : P.card + U.card ≤ L.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hP_sub hU_sub)
    have hLs : (L.card : ℝ) ≤ Ls G := ls_ge_card_leaves G T hSpan hTree
    have hcardR : (P.card : ℝ) + (U.card : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hcard
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hP0 : (pendantVertices G).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hdeg1 : G.degree v = 1 := (Finset.mem_filter.mp hv).2
      have hne : (G.neighborFinset v).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw⟩ := hne
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      exact hadj.ne (Subsingleton.elim v w)
    have hmaxE0 : maxE = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro v _
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := (SimpleGraph.mem_edgeFinset).mp (Finset.mem_filter.mp he).1
        exact hadj.ne (Subsingleton.elim a b)
    have hLs0 : (0 : ℝ) ≤ Ls G := by
      let T : Subgraph G :=
        { verts := Set.univ
          Adj := fun _ _ => False
          adj_sub := fun h => False.elim h
          edge_vert := fun h => False.elim h
          symm := ⟨fun _ _ h => h⟩ }
      have hSpan : T.IsSpanning := fun _ => Set.mem_univ _
      have hConn : T.coe.Connected := SimpleGraph.Connected.mk fun x y => by
        have : x = y := Subtype.ext (Subsingleton.elim x.1 y.1)
        subst this; exact SimpleGraph.Reachable.refl _
      have hAcyc : T.coe.IsAcyclic := fun _ p hp => by
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons h _ => exact False.elim h
      have := ls_ge_card_leaves G T hSpan ⟨hConn, hAcyc⟩
      have h0 : (0 : ℝ) ≤ ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    simp [hP0, hmaxE0, hLs0]

end WOWII157
