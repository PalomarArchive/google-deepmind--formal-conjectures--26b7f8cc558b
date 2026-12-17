module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Tactic

/-!
# Unconditional Proof of WOWII Conjecture #169

For every connected nontrivial finite simple graph $G$:
$$L_s(G) \ge 1 + \max_v \operatorname{dist}_{\mathrm{even}}(v) - \min_v \operatorname{dist}_{\mathrm{even}}(v).$$

Proof via two BFS-layered connected dominating sets:
- For any $v$, an odd-layer CDS $D_1$ of size $\le 2|O_v| - 1$ gives $L_s(G) \ge 1 + 2|E_v| - n$.
- For any $u$, an even-layer CDS $D_2$ of size $\le 2|E_u| - 1$ gives $L_s(G) \ge 1 + n - 2|E_u|$.
Averaging at $v = \arg\max |E_v|$ and $u = \arg\min |E_u|$ yields $L_s(G) \ge 1 + |E_v| - |E_u|$.
-/

@[expose] public section

namespace WOWII169

open SimpleGraph Finset Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Maximum number of leaves over all spanning trees of `G` (`0` if `G` is not connected). -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- `distEven G v` counts the vertices at even distance from `v` in `G` (including `v`). -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter fun w => Even (G.dist v w)).card

/-! ## Connected Dominating Set Bridge -/

def closedN (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : Finset α :=
  insert v (G.neighborFinset v)

def IsDomSet (G : SimpleGraph α) [DecidableRel G.Adj] (D : Finset α) : Prop :=
  ∀ v : α, ∃ u ∈ D, u ∈ closedN G v

def ReachIn (G : SimpleGraph α) (C : Finset α) (u v : α) : Prop :=
  ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ C

def IsConnectedSet (G : SimpleGraph α) (C : Finset α) : Prop :=
  C.Nonempty ∧ ∀ u ∈ C, ∀ v ∈ C, ReachIn G C u v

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

lemma not_mem_support_of_isCycle_of_unique_adj {W : Type*} {H : SimpleGraph W}
    {v : W} (p : H.Walk v v) (hc : p.IsCycle) (u : W)
    (huniq : ∀ x y, H.Adj u x → H.Adj u y → x = y) :
    u ∉ p.support := by
  intro hu
  let q := p.rotate u hu
  have hqc : q.IsCycle := hc.rotate hu
  cases hq : q with
  | nil => exact hqc.ne_nil hq
  | @cons _ w _ hadj1 rest =>
    have hrest_ne : ¬ rest.Nil := by
      intro hnil
      cases rest with
      | nil => exact hadj1.ne rfl
      | cons _ _ => exact SimpleGraph.Walk.not_nil_cons hnil
    obtain ⟨x, hxu, hmem⟩ := exists_adj_edge_mem_of_ne_nil rest hrest_ne
    have hxw : x = w := huniq x w hxu.symm hadj1
    subst hxw
    have hnodup : (s(u, x) :: rest.edges).Nodup := by
      have := hqc.edges_nodup
      rw [hq] at this
      exact this
    rw [List.nodup_cons] at hnodup
    rw [Sym2.eq_swap] at hmem
    exact hnodup.1 hmem

def liftWalkToTD {G : SimpleGraph α} {D : Finset α} {T : Subgraph G}
    {TD : SimpleGraph (D : Set α)}
    (hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
      T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) :
    ∀ {x y : T.verts} (q : T.coe.Walk x y) (hq : ∀ w ∈ q.support, w.1 ∈ D),
      TD.Walk ⟨x.1, hq x (SimpleGraph.Walk.start_mem_support q)⟩
              ⟨y.1, hq y (SimpleGraph.Walk.end_mem_support q)⟩
  | _, _, .nil, _ => .nil
  | x, _, .cons h rest, hq =>
    have hx : x.1 ∈ D := hq x (by simp)
    have hrest : ∀ w ∈ rest.support, w.1 ∈ D := fun w hw => hq w (by simp [hw])
    .cons (hstep hx (hrest _ (SimpleGraph.Walk.start_mem_support rest)) h)
          (liftWalkToTD hstep rest hrest)

omit [Fintype α] [DecidableEq α] in
lemma support_liftWalkToTD {G : SimpleGraph α} {D : Finset α} {T : Subgraph G}
    {TD : SimpleGraph (D : Set α)}
    (hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
      T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    {x y : T.verts} (q : T.coe.Walk x y) (hq : ∀ w ∈ q.support, w.1 ∈ D) :
    (liftWalkToTD hstep q hq).support.map Subtype.val = q.support.map Subtype.val := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkToTD, ih]

omit [Fintype α] [DecidableEq α] in
lemma edges_liftWalkToTD {G : SimpleGraph α} {D : Finset α} {T : Subgraph G}
    {TD : SimpleGraph (D : Set α)}
    (hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
      T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    {x y : T.verts} (q : T.coe.Walk x y) (hq : ∀ w ∈ q.support, w.1 ∈ D) :
    (liftWalkToTD hstep q hq).edges.map (Sym2.map Subtype.val) =
      q.edges.map (Sym2.map Subtype.val) := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkToTD, ih]

omit [Fintype α] [DecidableEq α] in
lemma length_liftWalkToTD {G : SimpleGraph α} {D : Finset α} {T : Subgraph G}
    {TD : SimpleGraph (D : Set α)}
    (hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
      T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩)
    {x y : T.verts} (q : T.coe.Walk x y) (hq : ∀ w ∈ q.support, w.1 ∈ D) :
    (liftWalkToTD hstep q hq).length = q.length := by
  induction q with
  | nil => rfl
  | cons h rest ih => simp [liftWalkToTD, ih]

lemma exists_spanningTree_of_cds (G : SimpleGraph α) [DecidableRel G.Adj]
    (D : Finset α) (hConn : IsConnectedSet G D) (hDom : IsDomSet G D) :
    ∃ T : Subgraph G, T.IsSpanning ∧ IsTree T.coe ∧
      ∀ v : α, v ∉ D → ∀ [Fintype (T.neighborSet v)], T.degree v = 1 := by
  have : Nonempty (D : Set α) := let ⟨d, hd⟩ := hConn.1; ⟨⟨d, hd⟩⟩
  have hIndConn : (G.induce (D : Set α)).Connected :=
    SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => by
      obtain ⟨p, hp⟩ := hConn.2 x hx y hy
      exact ⟨p.induce (D : Set α) (fun w hw => hp w hw)⟩
  obtain ⟨TD, hTDle, hTDtree⟩ := hIndConn.exists_isTree_le
  have hpar_ex : ∀ v : α, v ∉ D → ∃ u ∈ D, G.Adj v u := by
    intro v hv
    obtain ⟨u, huD, huN⟩ := hDom v
    rw [closedN, Finset.mem_insert] at huN
    rcases huN with rfl | huAdj
    · exact absurd huD hv
    · exact ⟨u, huD, (G.mem_neighborFinset v u).mp huAdj⟩
  let parent (v : α) (hv : v ∉ D) : α := Classical.choose (hpar_ex v hv)
  have hparent_mem : ∀ v (hv : v ∉ D), parent v hv ∈ D :=
    fun v hv => (Classical.choose_spec (hpar_ex v hv)).1
  have hparent_adj : ∀ v (hv : v ∉ D), G.Adj v (parent v hv) :=
    fun v hv => (Classical.choose_spec (hpar_ex v hv)).2
  let T : Subgraph G :=
    { verts := Set.univ
      Adj := fun x y =>
        (∃ (hx : x ∈ D) (hy : y ∈ D), TD.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (∃ (hx : x ∉ D), y = parent x hx) ∨
        (∃ (hy : y ∉ D), x = parent y hy)
      adj_sub := by
        intro x y h
        rcases h with ⟨hx, hy, hTD⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact hTDle hTD
        · exact hparent_adj x hx
        · exact (hparent_adj y hy).symm
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun x y h => by
        rcases h with ⟨hx, hy, hTD⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact Or.inl ⟨hy, hx, hTD.symm⟩
        · exact Or.inr (Or.inr ⟨hx, rfl⟩)
        · exact Or.inr (Or.inl ⟨hy, rfl⟩)⟩ }
  have hSpan : T.IsSpanning := fun v => Set.mem_univ v
  have h_out_adj : ∀ v (hv : v ∉ D) (y : α), T.Adj v y ↔ y = parent v hv := by
    intro v hv y
    constructor
    · intro h
      rcases h with ⟨hvD, _, _⟩ | ⟨_, rfl⟩ | ⟨hy, rfl⟩
      · exact absurd hvD hv
      · rfl
      · exact absurd (hparent_mem y hy) hv
    · rintro rfl
      exact Or.inr (Or.inl ⟨hv, rfl⟩)
  have hTConn : T.coe.Connected := by
    obtain ⟨d0, hd0⟩ := hConn.1
    have : Nonempty T.verts := ⟨⟨d0, Set.mem_univ d0⟩⟩
    have hD_reach : ∀ (x : α) (hx : x ∈ D) (y : α) (hy : y ∈ D),
        T.coe.Reachable ⟨x, Set.mem_univ x⟩ ⟨y, Set.mem_univ y⟩ := by
      intro x hx y hy
      obtain ⟨p⟩ := hTDtree.connected ⟨x, hx⟩ ⟨y, hy⟩
      let f : TD →g T.coe :=
        ⟨fun a => ⟨a.1, Set.mem_univ a.1⟩, fun {a b} h => Or.inl ⟨a.2, b.2, h⟩⟩
      exact ⟨p.map f⟩
    have h_to_d0 : ∀ x : T.verts, T.coe.Reachable x ⟨d0, Set.mem_univ d0⟩ := by
      rintro ⟨x, _⟩
      by_cases hx : x ∈ D
      · exact hD_reach x hx d0 hd0
      · have h1 : T.coe.Adj ⟨x, Set.mem_univ x⟩ ⟨parent x hx, Set.mem_univ _⟩ :=
          Or.inr (Or.inl ⟨hx, rfl⟩)
        exact (SimpleGraph.Adj.reachable h1).trans
          (hD_reach (parent x hx) (hparent_mem x hx) d0 hd0)
    exact SimpleGraph.Connected.mk fun x y => (h_to_d0 x).trans (h_to_d0 y).symm
  have hTAcyc : T.coe.IsAcyclic := by
    intro ⟨v, _⟩ p hp
    have hallD : ∀ w ∈ p.support, w.1 ∈ D := by
      intro ⟨w, _⟩ hw
      by_contra hwD
      have huniq : ∀ x y : T.verts, T.coe.Adj ⟨w, Set.mem_univ w⟩ x →
          T.coe.Adj ⟨w, Set.mem_univ w⟩ y → x = y := by
        intro ⟨x, _⟩ ⟨y, _⟩ hx hy
        have hx' : x = parent w hwD := (h_out_adj w hwD x).mp hx
        have hy' : y = parent w hwD := (h_out_adj w hwD y).mp hy
        exact Subtype.ext (hx'.trans hy'.symm)
      exact not_mem_support_of_isCycle_of_unique_adj p hp ⟨w, Set.mem_univ w⟩ huniq hw
    have hstep : ∀ {x y : T.verts}, (hx : x.1 ∈ D) → (hy : y.1 ∈ D) →
        T.coe.Adj x y → TD.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
      intro x y hx hy h
      rcases h with ⟨_, _, hTD⟩ | ⟨hnx, _⟩ | ⟨hny, _⟩
      · exact hTD
      · exact absurd hx hnx
      · exact absurd hy hny
    let pTD := liftWalkToTD hstep p hallD
    have hpTD_cyc : pTD.IsCycle := by
      have hlen : 3 ≤ pTD.length := by
        rw [length_liftWalkToTD]; exact hp.three_le_length
      have hne_nil : pTD ≠ .nil := by
        intro hnil; rw [hnil] at hlen; simp at hlen
      have hedges : pTD.edges.Nodup := by
        have h1 : pTD.edges.map (Sym2.map Subtype.val) = p.edges.map (Sym2.map Subtype.val) :=
          edges_liftWalkToTD hstep p hallD
        have hnodup_p : (p.edges.map (Sym2.map Subtype.val)).Nodup :=
          hp.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        rw [← h1] at hnodup_p
        exact List.Nodup.of_map (Sym2.map Subtype.val) hnodup_p
      have htail : pTD.support.tail.Nodup := by
        have h1 : pTD.support.tail.map Subtype.val = p.support.tail.map Subtype.val := by
          rw [List.map_tail, List.map_tail, support_liftWalkToTD]
        have hnodup_p : (p.support.tail.map Subtype.val).Nodup :=
          hp.support_nodup.map Subtype.val_injective
        rw [← h1] at hnodup_p
        exact List.Nodup.of_map Subtype.val hnodup_p
      exact ⟨⟨⟨hedges⟩, hne_nil⟩, htail⟩
    exact hTDtree.isAcyclic pTD hpTD_cyc
  have hdeg1 : ∀ v : α, v ∉ D → ∀ [Fintype (T.neighborSet v)], T.degree v = 1 := by
    intro v hv _
    rw [Subgraph.degree, Fintype.card_eq_one_iff]
    refine ⟨⟨parent v hv, (h_out_adj v hv (parent v hv)).mpr rfl⟩,
      fun ⟨y, hy⟩ => Subtype.ext ((h_out_adj v hv y).mp hy)⟩
  exact ⟨T, hSpan, ⟨hTConn, hTAcyc⟩, hdeg1⟩

theorem ls_ge_of_cds (G : SimpleGraph α) [DecidableRel G.Adj]
    (D : Finset α) (hConn : IsConnectedSet G D) (hDom : IsDomSet G D) :
    (Fintype.card α : ℝ) - (D.card : ℝ) ≤ Ls G := by
  obtain ⟨T, hSpan, hTree, hdeg1⟩ := exists_spanningTree_of_cds G D hConn hDom
  have hsub : (Finset.univ \ D) ⊆ T.verts.toFinset.filter (fun v => T.degree v = 1) := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    rw [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨hSpan v, hdeg1 v hv.2⟩
  have hcard : Fintype.card α - D.card ≤
      (T.verts.toFinset.filter (fun v => T.degree v = 1)).card := by
    calc Fintype.card α - D.card = (Finset.univ \ D).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
      _ ≤ (T.verts.toFinset.filter (fun v => T.degree v = 1)).card := Finset.card_le_card hsub
  have hDle : D.card ≤ Fintype.card α := Finset.card_le_univ D
  have hcast : (Fintype.card α : ℝ) - (D.card : ℝ) = ((Fintype.card α - D.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub hDle]
  rw [hcast]
  exact (Nat.cast_le.mpr hcard).trans (ls_ge_card_leaves G T hSpan hTree)

/-! ## BFS Parent Map & Two-Layer CDS Bounds -/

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

omit [Fintype α] [DecidableEq α] in
lemma reachIn_symm {G : SimpleGraph α} {C : Finset α} {u v : α} (h : ReachIn G C u v) :
    ReachIn G C v u := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, fun w hw => hp w ?_⟩
  simpa using hw

omit [Fintype α] [DecidableEq α] in
lemma reachIn_trans {G : SimpleGraph α} {C : Finset α} {u v w : α}
    (h1 : ReachIn G C u v) (h2 : ReachIn G C v w) : ReachIn G C u w := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  refine ⟨p.append q, fun x hx => ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with hxp | hxq
  · exact hp x hxp
  · exact hq x (List.mem_of_mem_tail hxq)

omit [Fintype α] [DecidableEq α] in
lemma reachIn_step {G : SimpleGraph α} {C : Finset α} {u v w : α}
    (hu : u ∈ C) (hadj : G.Adj u v) (hvw : ReachIn G C v w) : ReachIn G C u w := by
  obtain ⟨q, hq⟩ := hvw
  refine ⟨SimpleGraph.Walk.cons hadj q, fun x hx => ?_⟩
  simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
  rcases hx with rfl | hxq
  · exact hu
  · exact hq x hxq

/-- Lemma A (Odd-layer CDS): for any vertex `v`, `1 + 2 * distEven G v - n ≤ Ls G`. -/
lemma odd_layer_cds_bound [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (v : α) :
    1 + 2 * (distEven G v : ℝ) - (Fintype.card α : ℝ) ≤ Ls G := by
  let par : α → α := fun w =>
    if hw : w = v then v else Classical.choose (exists_bfs_parent G h v w hw)
  have hpar : ∀ w, w ≠ v → G.Adj w (par w) ∧ G.dist v (par w) + 1 = G.dist v w := by
    intro w hw
    simp only [par, hw, ↓reduceDIte]
    exact Classical.choose_spec (exists_bfs_parent G h v w hw)
  let Ev : Finset α := Finset.univ.filter fun w => Even (G.dist v w)
  let Ov : Finset α := Finset.univ.filter fun w => ¬ Even (G.dist v w)
  let L1 : Finset α := Finset.univ.filter fun w => G.dist v w = 1
  have hEv_card : Ev.card = distEven G v := rfl
  have hEO_sum : Ev.card + Ov.card = Fintype.card α := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun w => Even (G.dist v w))
    simpa [Ev, Ov] using this
  have hL1_sub : L1 ⊆ Ov := by
    intro w hw
    have h1 : G.dist v w = 1 := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, by rw [h1]; decide⟩
  have hL1_ne : L1.Nonempty := by
    obtain ⟨y, hy⟩ := exists_ne v
    obtain ⟨p⟩ := h v y
    cases p with
    | nil => exact absurd rfl hy
    | @cons _ z _ hadj _ =>
      exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, SimpleGraph.dist_eq_one_iff_adj.mpr hadj⟩⟩
  let Pset : Finset α := (Ov \ L1).image par
  let D1 : Finset α := if L1.card = 1 then Ov ∪ Pset else insert v (Ov ∪ Pset)
  have hOv_sub : Ov ⊆ D1 := by
    intro x hx
    dsimp only [D1]
    split_ifs
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  have hPset_sub : Pset ⊆ D1 := by
    intro x hx
    dsimp only [D1]
    split_ifs
    · exact Finset.mem_union_right _ hx
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  have hDom : IsDomSet G D1 := by
    intro w
    by_cases hwO : w ∈ Ov
    · exact ⟨w, hOv_sub hwO, Finset.mem_insert_self w _⟩
    · by_cases hwv : w = v
      · subst hwv
        obtain ⟨y, hyL1⟩ := hL1_ne
        have hy1 : G.dist w y = 1 := (Finset.mem_filter.mp hyL1).2
        have hadj : G.Adj w y := SimpleGraph.dist_eq_one_iff_adj.mp hy1
        exact ⟨y, hOv_sub (hL1_sub hyL1),
          Finset.mem_insert_of_mem ((G.mem_neighborFinset w y).mpr hadj)⟩
      · have hwE : Even (G.dist v w) := by
          by_contra hno
          exact hwO (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hno⟩)
        have hpw := hpar w hwv
        have hpwO : par w ∈ Ov := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hwE with ⟨k, hk⟩
          intro ⟨m, hm⟩
          omega
        exact ⟨par w, hOv_sub hpwO,
          Finset.mem_insert_of_mem ((G.mem_neighborFinset w _).mpr hpw.1)⟩
  have hConn : IsConnectedSet G D1 := by
    by_cases h1 : L1.card = 1
    · obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp h1
      have hy0L1 : y0 ∈ L1 := by rw [hy0_eq]; simp
      have hy0D : y0 ∈ D1 := hOv_sub (hL1_sub hy0L1)
      have hD1_eq : D1 = Ov ∪ Pset := ite_eq_left_iff.mpr (fun h => absurd h1 h)
      have h_to_y0 : ∀ k : ℕ, ∀ x ∈ D1, G.dist v x ≤ k → ReachIn G D1 x y0 := by
        intro k
        induction k with
        | zero =>
          intro x hxD hx0
          have hd0 : G.dist v x = 0 := Nat.le_zero.mp hx0
          have hxv : x = v :=
            ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
              (not_not.mpr (h v x))).symm
          subst hxv
          exfalso
          rw [hD1_eq, Finset.mem_union] at hxD
          rcases hxD with hxO | hxP
          · exact (Finset.mem_filter.mp hxO).2 (by rw [G.dist_self]; exact ⟨0, rfl⟩)
          · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hxP
            obtain ⟨hwO, hwL1⟩ := Finset.mem_sdiff.mp hw
            have hwne : w ≠ x := by
              intro hEq; subst hEq
              exact (Finset.mem_filter.mp hwO).2 (by rw [G.dist_self]; exact ⟨0, rfl⟩)
            have hpw := (hpar w hwne).2
            rw [hw_eq, G.dist_self] at hpw
            exact hwL1 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
        | succ k ih =>
          intro x hxD hxk
          by_cases hxL1 : x ∈ L1
          · have hEq : x = y0 := by rw [hy0_eq, Finset.mem_singleton] at hxL1; exact hxL1
            subst hEq
            refine ⟨.nil, fun z hz => ?_⟩
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            subst hz; exact hy0D
          · rw [hD1_eq, Finset.mem_union] at hxD
            rcases hxD with hxO | hxP
            · have hxne : x ≠ v := by
                intro hEq; subst hEq
                exact (Finset.mem_filter.mp hxO).2 (by rw [G.dist_self]; exact ⟨0, rfl⟩)
              have hpx_mem : par x ∈ D1 :=
                hPset_sub (Finset.mem_image_of_mem par (Finset.mem_sdiff.mpr ⟨hxO, hxL1⟩))
              have hpx := hpar x hxne
              exact reachIn_step (hOv_sub hxO) hpx.1 (ih (par x) hpx_mem (by omega))
            · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hxP
              obtain ⟨hwO, hwL1⟩ := Finset.mem_sdiff.mp hw
              have hwne : w ≠ v := by
                intro hEq; subst hEq
                exact (Finset.mem_filter.mp hwO).2 (by rw [G.dist_self]; exact ⟨0, rfl⟩)
              have hpw := (hpar w hwne).2
              rw [hw_eq] at hpw
              have hxne : x ≠ v := by
                intro hEq; rw [hEq, G.dist_self] at hpw
                exact hwL1 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
              have hpx := hpar x hxne
              have hpxO : par x ∈ Ov := by
                apply Finset.mem_filter.mpr
                refine ⟨Finset.mem_univ _, ?_⟩
                have hw_odd : ¬ Even (G.dist v w) := (Finset.mem_filter.mp hwO).2
                intro ⟨m, hm⟩
                exact hw_odd ⟨m + 1, by omega⟩
              exact reachIn_step (hPset_sub hxP) hpx.1 (ih (par x) (hOv_sub hpxO) (by omega))
      exact ⟨⟨y0, hy0D⟩, fun a ha b hb =>
        reachIn_trans (h_to_y0 (G.dist v a) a ha le_rfl)
          (reachIn_symm (h_to_y0 (G.dist v b) b hb le_rfl))⟩
    · have hD1_eq : D1 = insert v (Ov ∪ Pset) := ite_eq_right_iff.mpr (fun h => absurd h h1)
      have hvD : v ∈ D1 := by rw [hD1_eq]; exact Finset.mem_insert_self v _
      have h_to_v : ∀ k : ℕ, ∀ x ∈ D1, G.dist v x ≤ k → ReachIn G D1 x v := by
        intro k
        induction k with
        | zero =>
          intro x _ hx0
          have hd0 : G.dist v x = 0 := Nat.le_zero.mp hx0
          have hxv : x = v :=
            ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
              (not_not.mpr (h v x))).symm
          subst hxv
          refine ⟨.nil, fun z hz => ?_⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz; exact hvD
        | succ k ih =>
          intro x hxD hxk
          by_cases hxv : x = v
          · subst hxv
            refine ⟨.nil, fun z hz => ?_⟩
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            subst hz; exact hvD
          · by_cases hxL1 : x ∈ L1
            · have hx1 : G.dist v x = 1 := (Finset.mem_filter.mp hxL1).2
              have hadj : G.Adj x v := (SimpleGraph.dist_eq_one_iff_adj.mp hx1).symm
              refine reachIn_step hxD hadj ⟨.nil, fun z hz => ?_⟩
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
              subst hz; exact hvD
            · have hxD' := hxD
              rw [hD1_eq, Finset.mem_insert, Finset.mem_union] at hxD'
              rcases hxD' with rfl | hxO | hxP
              · exact absurd rfl hxv
              · have hpx_mem : par x ∈ D1 :=
                  hPset_sub (Finset.mem_image_of_mem par (Finset.mem_sdiff.mpr ⟨hxO, hxL1⟩))
                have hpx := hpar x hxv
                exact reachIn_step hxD hpx.1 (ih (par x) hpx_mem (by omega))
              · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hxP
                obtain ⟨hwO, _⟩ := Finset.mem_sdiff.mp hw
                have hwne : w ≠ v := by
                  intro hEq; subst hEq
                  exact (Finset.mem_filter.mp hwO).2 (by rw [G.dist_self]; exact ⟨0, rfl⟩)
                have hpw := (hpar w hwne).2
                rw [hw_eq] at hpw
                have hpx := hpar x hxv
                have hpxO : par x ∈ Ov := by
                  apply Finset.mem_filter.mpr
                  refine ⟨Finset.mem_univ _, ?_⟩
                  have hw_odd : ¬ Even (G.dist v w) := (Finset.mem_filter.mp hwO).2
                  intro ⟨m, hm⟩
                  exact hw_odd ⟨m + 1, by omega⟩
                exact reachIn_step hxD hpx.1 (ih (par x) (hOv_sub hpxO) (by omega))
      exact ⟨⟨v, hvD⟩, fun a ha b hb =>
        reachIn_trans (h_to_v (G.dist v a) a ha le_rfl)
          (reachIn_symm (h_to_v (G.dist v b) b hb le_rfl))⟩
  have hL1_pos : 1 ≤ L1.card := Finset.card_pos.mpr hL1_ne
  have hL1_le_Ov : L1.card ≤ Ov.card := Finset.card_le_card hL1_sub
  have hPset_card : Pset.card ≤ Ov.card - L1.card := by
    calc Pset.card ≤ (Ov \ L1).card := Finset.card_image_le
      _ = Ov.card - L1.card := Finset.card_sdiff_of_subset hL1_sub
  have hD1_card : D1.card ≤ 2 * Ov.card - 1 := by
    dsimp only [D1]
    split_ifs with h1
    · have hu := Finset.card_union_le Ov Pset
      omega
    · have hi := Finset.card_insert_le v (Ov ∪ Pset)
      have hu := Finset.card_union_le Ov Pset
      omega
  have hLs := ls_ge_of_cds G D1 hConn hDom
  have hD1_real : (D1.card : ℝ) ≤ 2 * (Ov.card : ℝ) - 1 := by
    have hpos : 1 ≤ 2 * Ov.card := by omega
    have hle : (D1.card : ℝ) ≤ ((2 * Ov.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hD1_card
    rw [Nat.cast_sub hpos] at hle
    simpa using hle
  have hsumR : (Ev.card : ℝ) + (Ov.card : ℝ) = (Fintype.card α : ℝ) := by exact_mod_cast hEO_sum
  rw [← hEv_card]
  linarith

/-- Lemma B (Even-layer CDS): for any vertex `u`, `1 + n - 2 * distEven G u ≤ Ls G`. -/
lemma even_layer_cds_bound [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (u : α) :
    1 + (Fintype.card α : ℝ) - 2 * (distEven G u : ℝ) ≤ Ls G := by
  let par : α → α := fun w =>
    if hw : w = u then u else Classical.choose (exists_bfs_parent G h u w hw)
  have hpar : ∀ w, w ≠ u → G.Adj w (par w) ∧ G.dist u (par w) + 1 = G.dist u w := by
    intro w hw
    simp only [par, hw, ↓reduceDIte]
    exact Classical.choose_spec (exists_bfs_parent G h u w hw)
  let Eu : Finset α := Finset.univ.filter fun w => Even (G.dist u w)
  have hEu_card : Eu.card = distEven G u := rfl
  have huEu : u ∈ Eu :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, by rw [G.dist_self]; exact ⟨0, rfl⟩⟩
  let Qset : Finset α := (Eu.erase u).image par
  let D2 : Finset α := Eu ∪ Qset
  have hEu_sub : Eu ⊆ D2 := Finset.subset_union_left
  have hQset_sub : Qset ⊆ D2 := Finset.subset_union_right
  have hDom : IsDomSet G D2 := by
    intro w
    by_cases hwE : w ∈ Eu
    · exact ⟨w, hEu_sub hwE, Finset.mem_insert_self w _⟩
    · have hwu : w ≠ u := fun hEq => hwE (hEq ▸ huEu)
      have hpw := hpar w hwu
      have hpwE : par w ∈ Eu := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hnot : ¬ Even (G.dist u w) := fun he => hwE (Finset.mem_filter.mpr ⟨Finset.mem_univ w, he⟩)
        have hodd : G.dist u w % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (G.dist u w) with h0 | h1
          · exact absurd ⟨G.dist u w / 2, by omega⟩ hnot
          · exact h1
        exact ⟨G.dist u (par w) / 2, by omega⟩
      exact ⟨par w, hEu_sub hpwE,
        Finset.mem_insert_of_mem ((G.mem_neighborFinset w _).mpr hpw.1)⟩
  have hConn : IsConnectedSet G D2 := by
    have huD : u ∈ D2 := hEu_sub huEu
    have h_to_u : ∀ k : ℕ, ∀ x ∈ D2, G.dist u x ≤ k → ReachIn G D2 x u := by
      intro k
      induction k with
      | zero =>
        intro x _ hx0
        have hd0 : G.dist u x = 0 := Nat.le_zero.mp hx0
        have hxu : x = u :=
          ((G.dist_eq_zero_iff_eq_or_not_reachable.mp hd0).resolve_right
            (not_not.mpr (h u x))).symm
        subst hxu
        refine ⟨.nil, fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact huD
      | succ k ih =>
        intro x hxD hxk
        by_cases hxu : x = u
        · subst hxu
          refine ⟨.nil, fun z hz => ?_⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz; exact huD
        · rcases Finset.mem_union.mp hxD with hxE | hxQ
          · have hpx_mem : par x ∈ D2 :=
              hQset_sub (Finset.mem_image_of_mem par (Finset.mem_erase.mpr ⟨hxu, hxE⟩))
            have hpx := hpar x hxu
            exact reachIn_step hxD hpx.1 (ih (par x) hpx_mem (by omega))
          · obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp hxQ
            obtain ⟨hwu, hwE⟩ := Finset.mem_erase.mp hw
            have hpw := (hpar w hwu).2
            rw [hw_eq] at hpw
            have hpx := hpar x hxu
            have hpxE : par x ∈ Eu := by
              apply Finset.mem_filter.mpr
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases (Finset.mem_filter.mp hwE).2 with ⟨m, hm⟩
              exact ⟨m - 1, by omega⟩
            exact reachIn_step hxD hpx.1 (ih (par x) (hEu_sub hpxE) (by omega))
    exact ⟨⟨u, huD⟩, fun a ha b hb =>
      reachIn_trans (h_to_u (G.dist u a) a ha le_rfl)
        (reachIn_symm (h_to_u (G.dist u b) b hb le_rfl))⟩
  have hEu_pos : 1 ≤ Eu.card := Finset.card_pos.mpr ⟨u, huEu⟩
  have hD2_card : D2.card ≤ 2 * Eu.card - 1 := by
    dsimp only [D2]
    have hu := Finset.card_union_le Eu Qset
    have hq : Qset.card ≤ (Eu.erase u).card := Finset.card_image_le
    rw [Finset.card_erase_of_mem huEu] at hq
    omega
  have hLs := ls_ge_of_cds G D2 hConn hDom
  have hD2_real : (D2.card : ℝ) ≤ 2 * (Eu.card : ℝ) - 1 := by
    have hpos : 1 ≤ 2 * Eu.card := by omega
    have hle : (D2.card : ℝ) ≤ ((2 * Eu.card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hD2_card
    rw [Nat.cast_sub hpos] at hle
    simpa using hle
  rw [← hEu_card]
  linarith

/-- **WOWII Conjecture #169 (100% unconditional, 0 sorry, standard axioms only)**. -/
theorem conjecture169 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G := by
  dsimp only
  set S := Finset.univ.image (distEven G)
  have hSne : S.Nonempty := by simp [S]
  have hmax_mem : S.max' hSne ∈ S := Finset.max'_mem S hSne
  have hmin_mem : S.min' hSne ∈ S := Finset.min'_mem S hSne
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmax_mem
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmin_mem
  have hA := odd_layer_cds_bound G h v
  have hB := even_layer_cds_bound G h u
  rw [hv] at hA
  rw [hu] at hB
  linarith

end WOWII169
