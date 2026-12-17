module

public import WOWII190.R40_S3_H11

@[expose] public section


/-!
# `R40_S3_H11Kernel.lean` — Unconditional Proof of `H11Kernel` (`n = 11`, `|C1| = 9`, `|A| = 2`)

Proves `h11Kernel_proved : H11Kernel G z` and `h11L_proved : H11L G z` with **0 sorry**,
**0 custom axioms**, and **0 `native_decide`**.

Together with `R40_S3_H10Kernel.lean` and `R40_S3_CutClose.lean`, this completely closes
the entire `s = 3` non-2-connected (`¬ IsTwoConnected G`) window `9 ≤ n ≤ 13`.
-/

set_option maxHeartbeats 1200000

namespace WOWII190

open SimpleGraph Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/- ## Section 1: Hamiltonian Path Splicers, Degree Split, and Rules B/C Helpers -/

private lemma hasHamPath_of_fin9 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {u : V} (hC1 : C1.card = 9)
    (g : Fin 9 → V) (hinj : Function.Injective g)
    (hmem : ∀ i : Fin 9, g i ∈ C1)
    (hu0 : G.Adj u (g 0))
    (hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ)) :
    HasHamPathFromNuCellA G C1 u := by
  have hk : (C1.card - 1) + 1 = 9 := by omega
  let P : PathVec G (C1.card - 1) :=
    { f := fun i => g ⟨i.1, by omega⟩
      inj := fun a b hab => Fin.ext (by
        have := congrArg Fin.val (hinj hab); simpa using this)
      adj := fun i => by
        have h := hadj ⟨i.1, by omega⟩
        convert h using 2 <;> apply Fin.ext <;> simp [Fin.val_castSucc, Fin.val_succ] }
  have hcov : ∀ i : Fin ((C1.card - 1) + 1), P.f i ∈ C1 := fun i => hmem _
  have hsurj : ∀ v ∈ C1, ∃ i : Fin ((C1.card - 1) + 1), P.f i = v := by
    let img : Finset V := Finset.univ.image g
    have himg_sub : img ⊆ C1 := Finset.image_subset_iff.mpr fun i _ => hmem i
    have himg_card : img.card = 9 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have himg_eq : img = C1 := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro v hv
    rw [← himg_eq] at hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨⟨j.1, by omega⟩, rfl⟩
  exact ⟨P, hcov, hsurj, by simpa [P] using hu0⟩

private lemma hasHamPath_split {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {u : V} (hC1 : C1.card = 9)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 9)
    (p : Fin a → V) (hpinj : Function.Injective p) (hpmem : ∀ i, p i ∈ C1)
    (hu0 : G.Adj u (p ⟨0, ha⟩))
    (hpadj : ∀ i : Fin (a - 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
    (q : Fin b → V) (hqinj : Function.Injective q) (hqmem : ∀ j, q j ∈ C1)
    (hdisj : ∀ i j, p i ≠ q j)
    (hpq : G.Adj (p ⟨a - 1, by omega⟩) (q ⟨0, hb⟩))
    (hqadj : ∀ j : Fin (b - 1), G.Adj (q ⟨j.1, by omega⟩) (q ⟨j.1 + 1, by omega⟩)) :
    HasHamPathFromNuCellA G C1 u := by
  let r : Fin 9 → V := fun i =>
    if h : i.1 < a then p ⟨i.1, h⟩ else q ⟨i.1 - a, by have := i.isLt; omega⟩
  have hrinj : Function.Injective r := by
    intro i j hij
    have hi9 := i.isLt; have hj9 := j.isLt
    dsimp only [r] at hij
    by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (congrArg (Fin.val (n := a)) (hpinj hij))
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij (hdisj _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact absurd hij.symm (hdisj _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have h1 := congrArg (Fin.val (n := b)) (hqinj hij)
      dsimp at h1; exact Fin.ext (by omega)
  have hrmem : ∀ i : Fin 9, r i ∈ C1 := fun i => by
    dsimp only [r]; split_ifs with h
    · exact hpmem _
    · exact hqmem _
  have hur0 : G.Adj u (r 0) := by
    have h0 : (0 : Fin 9).1 < a := by simp only [Fin.val_zero]; omega
    dsimp only [r]; rw [dif_pos h0]
    have h0eq : (⟨(0 : Fin 9).1, h0⟩ : Fin a) = ⟨0, ha⟩ := Fin.ext rfl
    rw [h0eq]; exact hu0
  have hradj : ∀ i : Fin 8, G.Adj (r i.castSucc) (r i.succ) := fun i => by
    have hi8 := i.isLt
    dsimp only [r]
    by_cases hi : i.1 + 1 < a
    · have hi0 : i.1 < a := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
      exact hpadj ⟨i.1, by omega⟩
    · by_cases hi0 : i.1 < a
      · simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
        have hp_eq : p ⟨i.1, hi0⟩ = p ⟨a - 1, by omega⟩ := congrArg p (Fin.ext (by dsimp; omega))
        have hq_eq : q ⟨i.1 + 1 - a, by omega⟩ = q ⟨0, hb⟩ := congrArg q (Fin.ext (by dsimp; omega))
        rw [hp_eq, hq_eq]; exact hpq
      · simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
        have hq_eq : q ⟨i.1 + 1 - a, by have h := hi8; omega⟩ = q ⟨(i.1 - a) + 1, by omega⟩ :=
          congrArg q (Fin.ext (by dsimp; omega))
        rw [hq_eq]
        exact hqadj ⟨i.1 - a, by omega⟩
  exact hasHamPath_of_fin9 hC1 r hrinj hrmem hur0 hradj

private lemma hasHamPath_split_1_8 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {u : V} (hC1 : C1.card = 9)
    (s : V) (hsC : s ∈ C1) (hus : G.Adj u s)
    (q : Fin 8 → V) (hqinj : Function.Injective q) (hqmem : ∀ j, q j ∈ C1)
    (hdisj : ∀ j, s ≠ q j) (hsq : G.Adj s (q 0))
    (hqadj : ∀ j : Fin 7, G.Adj (q j.castSucc) (q j.succ)) :
    HasHamPathFromNuCellA G C1 u :=
  hasHamPath_split hC1 (a := 1) (b := 8) (by omega) (by omega) (by omega)
    (fun _ => s) (fun i j _ => Subsingleton.elim i j) (fun _ => hsC) hus
    (fun i => Fin.elim0 i)
    q hqinj hqmem (fun _ j => hdisj j) hsq (fun j => hqadj j)

private lemma hasHamPath_split_3 {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {u : V} (hC1 : C1.card = 9)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (habc : a + b + c = 9)
    (p : Fin a → V) (hpinj : Function.Injective p) (hpmem : ∀ i, p i ∈ C1)
    (hu0 : G.Adj u (p ⟨0, ha⟩))
    (hpadj : ∀ i : Fin (a - 1), G.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩))
    (q : Fin b → V) (hqinj : Function.Injective q) (hqmem : ∀ j, q j ∈ C1)
    (hdpq : ∀ i j, p i ≠ q j)
    (hpq : G.Adj (p ⟨a - 1, by omega⟩) (q ⟨0, hb⟩))
    (hqadj : ∀ j : Fin (b - 1), G.Adj (q ⟨j.1, by omega⟩) (q ⟨j.1 + 1, by omega⟩))
    (r : Fin c → V) (hrinj : Function.Injective r) (hrmem : ∀ k, r k ∈ C1)
    (hdpr : ∀ i k, p i ≠ r k) (hdqr : ∀ j k, q j ≠ r k)
    (hqr : G.Adj (q ⟨b - 1, by omega⟩) (r ⟨0, hc⟩))
    (hradj : ∀ k : Fin (c - 1), G.Adj (r ⟨k.1, by omega⟩) (r ⟨k.1 + 1, by omega⟩)) :
    HasHamPathFromNuCellA G C1 u := by
  let pq : Fin (a + b) → V := fun t =>
    if h : t.1 < a then p ⟨t.1, h⟩ else q ⟨t.1 - a, by have := t.isLt; omega⟩
  have hpq_inj : Function.Injective pq := by
    intro i j hij
    have hiab := i.isLt; have hjab := j.isLt
    dsimp only [pq] at hij
    by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
    · simp only [hi, hj, ↓reduceDIte] at hij; exact Fin.ext (congrArg (Fin.val (n := a)) (hpinj hij))
    · simp only [hi, hj, ↓reduceDIte] at hij; exact absurd hij (hdpq _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij; exact absurd hij.symm (hdpq _ _)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have := congrArg (Fin.val (n := b)) (hqinj hij); dsimp at this; exact Fin.ext (by omega)
  have hpq_mem : ∀ t, pq t ∈ C1 := fun t => by
    dsimp only [pq]; split_ifs with h; exact hpmem _; exact hqmem _
  have hpq_u0 : G.Adj u (pq ⟨0, by omega⟩) := by
    have h0 : (0 : ℕ) < a := by omega
    dsimp only [pq]; rw [dif_pos h0]; exact hu0
  have hpq_adj : ∀ t : Fin (a + b - 1),
      G.Adj (pq ⟨t.1, by omega⟩) (pq ⟨t.1 + 1, by omega⟩) := fun t => by
    have htab := t.isLt
    dsimp only [pq]
    by_cases ht : t.1 + 1 < a
    · have ht0 : t.1 < a := by omega
      simp only [ht0, ht, ↓reduceDIte]
      exact hpadj ⟨t.1, by omega⟩
    · by_cases ht0 : t.1 < a
      · simp only [ht0, ht, ↓reduceDIte]
        have hp_eq : p ⟨t.1, ht0⟩ = p ⟨a - 1, by omega⟩ := congrArg p (Fin.ext (by dsimp; omega))
        have hq_eq : q ⟨t.1 + 1 - a, by omega⟩ = q ⟨0, hb⟩ := congrArg q (Fin.ext (by dsimp; omega))
        rw [hp_eq, hq_eq]; exact hpq
      · simp only [ht0, ht, ↓reduceDIte]
        have hq_eq : q ⟨t.1 + 1 - a, by have h := htab; omega⟩ = q ⟨(t.1 - a) + 1, by omega⟩ :=
          congrArg q (Fin.ext (by dsimp; omega))
        rw [hq_eq]; exact hqadj ⟨t.1 - a, by omega⟩
  have hdisj_pqr : ∀ t k, pq t ≠ r k := fun t k => by
    dsimp only [pq]; split_ifs with h; exact hdpr _ _; exact hdqr _ _
  have hpq_r : G.Adj (pq ⟨a + b - 1, by omega⟩) (r ⟨0, hc⟩) := by
    have hna : ¬ (a + b - 1 < a) := by omega
    dsimp only [pq]; rw [dif_neg hna]
    have hq_eq : q ⟨a + b - 1 - a, by omega⟩ = q ⟨b - 1, by omega⟩ :=
      congrArg q (Fin.ext (by dsimp; omega))
    rw [hq_eq]; exact hqr
  exact hasHamPath_split hC1 (by omega) hc habc pq hpq_inj hpq_mem hpq_u0 hpq_adj
    r hrinj hrmem hdisj_pqr hpq_r hradj

private lemma fiber_deg_split {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 S F : Finset V} (hSsub : S ⊆ C1) (hFsub : F ⊆ C1 \ S)
    (hFclosed : ∀ v ∈ F, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F)
    {v : V} (hv : v ∈ F) :
    degC G C1 v = (G.neighborFinset v ∩ F).card + (G.neighborFinset v ∩ S).card := by
  have heq : G.neighborFinset v ∩ C1 = (G.neighborFinset v ∩ F) ∪ (G.neighborFinset v ∩ S) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hvw, hwC⟩
      by_cases hwS : w ∈ S
      · exact Or.inr ⟨hvw, hwS⟩
      · exact Or.inl ⟨hvw, hFclosed v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩)
          ((G.mem_neighborFinset v w).mp hvw)⟩
    · rintro (⟨hvw, hwF⟩ | ⟨hvw, hwS⟩)
      · exact ⟨hvw, (Finset.mem_sdiff.mp (hFsub hwF)).1⟩
      · exact ⟨hvw, hSsub hwS⟩
  have hdisj : Disjoint (G.neighborFinset v ∩ F) (G.neighborFinset v ∩ S) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_sdiff.mp (hFsub (Finset.mem_inter.mp h1).2)).2 (Finset.mem_inter.mp h2).2
  rw [degC, heq, Finset.card_union_of_disjoint hdisj]

private lemma isConnectedSet_sub_closed {G : SimpleGraph V}
    {C1 S F : Finset V} (hconn : IsConnectedSet G C1)
    (_ : S ⊆ C1) (hFsub : F ⊆ C1 \ S) (hFne : F.Nonempty)
    (hFclosed : ∀ v ∈ F, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ F)
    (hFne_all : ((C1 \ S) \ F).Nonempty) :
    ∃ s ∈ S, ∃ y ∈ F, G.Adj s y := by
  obtain ⟨y0, hy0F⟩ := hFne
  obtain ⟨w0, hw0⟩ := hFne_all
  have hy0C : y0 ∈ C1 := (Finset.mem_sdiff.mp (hFsub hy0F)).1
  have hw0C : w0 ∈ C1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw0).1).1
  have hw0S : w0 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw0).1).2
  have hw0F : w0 ∉ F := (Finset.mem_sdiff.mp hw0).2
  obtain ⟨p, hp⟩ := hconn.2 y0 hy0C w0 hw0C
  have hwalk : ∀ {a b : V} (w : G.Walk a b),
      (∀ z ∈ w.support, z ∈ C1) → a ∈ F → b ∉ F → b ∉ S → ∃ s ∈ S, ∃ y ∈ F, G.Adj s y := by
    intro a b w
    induction w with
    | nil => intro _ ha hb _; exact absurd ha hb
    | @cons a c b hadj rest ih =>
      intro hsup haF hbF hbS
      have hcC : c ∈ C1 := hsup c (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest))
      by_cases hcS : c ∈ S
      · exact ⟨c, hcS, a, haF, hadj.symm⟩
      · exact ih (fun z hz => hsup z (List.mem_cons_of_mem _ hz))
          (hFclosed a haF c (Finset.mem_sdiff.mpr ⟨hcC, hcS⟩) hadj) hbF hbS
  exact hwalk p hp hy0F hw0F hw0S

private lemma ruleC_loc_of_miss_le2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {C1 : Finset V} (hC1 : C1.card = 9)
    {x y : V} (hxC : x ∈ C1) (hyC : y ∈ C1) (hux : G.Adj u x) (hxy : G.Adj x y)
    (b1 b2 : V)
    (hcov : ∀ v ∈ C1, v ≠ b1 → v ≠ b2 →
      v ∈ G.neighborFinset u ∩ C1 ∨ G.Adj x v ∨ G.Adj y v) :
    RuleC_loc G u C1 := by
  refine ⟨x, hxC, y, hyC, hux, hxy, ?_⟩
  let R := (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1)
  have hsub : (C1.erase b1).erase b2 ⊆ R := fun v hv => by
    have hv1 : v ≠ b2 := (Finset.mem_erase.mp hv).1
    have hv2 : v ∈ C1.erase b1 := (Finset.mem_erase.mp hv).2
    have hvb1 : v ≠ b1 := (Finset.mem_erase.mp hv2).1
    have hvC : v ∈ C1 := (Finset.mem_erase.mp hv2).2
    rcases hcov v hvC hvb1 hv1 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr h, hvC⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr h, hvC⟩)
  have hc := Finset.card_le_card hsub
  have h7 : 7 ≤ ((C1.erase b1).erase b2).card := by
    have h1 : 8 ≤ (C1.erase b1).card := by
      by_cases hb1 : b1 ∈ C1
      · rw [Finset.card_erase_of_mem hb1, hC1]
      · rw [Finset.erase_eq_of_notMem hb1, hC1]; omega
    by_cases hb2 : b2 ∈ C1.erase b1
    · rw [Finset.card_erase_of_mem hb2]; omega
    · rw [Finset.erase_eq_of_notMem hb2]; omega
  dsimp [R] at hc; omega

private lemma ruleB_loc_of_miss_le1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {C1 : Finset V} (hC1 : C1.card = 9)
    {x y w : V} (hxC : x ∈ C1) (hyC : y ∈ C1) (hwC : w ∈ C1)
    (hxy : G.Adj x y) (hyw : G.Adj y w) (hxw : x ≠ w)
    (hhit : G.Adj u x ∨ G.Adj u y ∨ G.Adj u w)
    (bad : V)
    (hcov : ∀ v ∈ C1, v ≠ bad → G.Adj x v ∨ G.Adj y v ∨ G.Adj w v) :
    RuleB_loc G u C1 := by
  refine ⟨x, hxC, y, hyC, w, hwC, hxy, hyw, hxw, ?_⟩
  let R := (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1) ∪ (G.neighborFinset w ∩ C1)
  have hsub : C1.erase bad ⊆ R := fun v hv => by
    have hvbad : v ≠ bad := (Finset.mem_erase.mp hv).1
    have hvC : v ∈ C1 := (Finset.mem_erase.mp hv).2
    rcases hcov v hvC hvbad with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr h, hvC⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr h, hvC⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v).mpr h, hvC⟩)
  have hc := Finset.card_le_card hsub
  have h8 : 8 ≤ (C1.erase bad).card := by
    by_cases hb : bad ∈ C1
    · rw [Finset.card_erase_of_mem hb, hC1]
    · rw [Finset.erase_eq_of_notMem hb, hC1]; omega
  rw [if_pos hhit]; dsimp [R] at hc; omega

private lemma ruleB_loc_of_miss_0 {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {C1 : Finset V} (hC1 : C1.card = 9)
    {x y w : V} (hxC : x ∈ C1) (hyC : y ∈ C1) (hwC : w ∈ C1)
    (hxy : G.Adj x y) (hyw : G.Adj y w) (hxw : x ≠ w)
    (hcov : ∀ v ∈ C1, G.Adj x v ∨ G.Adj y v ∨ G.Adj w v) :
    RuleB_loc G u C1 := by
  refine ⟨x, hxC, y, hyC, w, hwC, hxy, hyw, hxw, ?_⟩
  let R := (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1) ∪ (G.neighborFinset w ∩ C1)
  have hsub : C1 ⊆ R := fun v hvC => by
    rcases hcov v hvC with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr h, hvC⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr h, hvC⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v).mpr h, hvC⟩)
  have hc := Finset.card_le_card hsub
  rw [hC1] at hc; dsimp [R] at hc; omega

lemma ruleC_loc_of_sub7 {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {C1 : Finset V} {x y : V} (hxC : x ∈ C1) (hyC : y ∈ C1)
    (hux : G.Adj u x) (hxy : G.Adj x y) (T : Finset V)
    (hsub : T ⊆ (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1))
    (h7 : 7 ≤ T.card) : RuleC_loc G u C1 :=
  ⟨x, hxC, y, hyC, hux, hxy, h7.trans (Finset.card_le_card hsub)⟩

lemma ruleB_loc_of_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : V} {C1 : Finset V} {x y w : V} (hxC : x ∈ C1) (hyC : y ∈ C1) (hwC : w ∈ C1)
    (hxy : G.Adj x y) (hyw : G.Adj y w) (hxw : x ≠ w) (T : Finset V)
    (hsub : T ⊆ (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset y ∩ C1) ∪ (G.neighborFinset w ∩ C1))
    (h9 : 9 ≤ T.card + (if G.Adj u x ∨ G.Adj u y ∨ G.Adj u w then 1 else 0)) :
    RuleB_loc G u C1 :=
  ⟨x, hxC, y, hyC, w, hwC, hxy, hyw, hxw, by
    have hc := Finset.card_le_card hsub; omega⟩

/- ### Component-level Hamilton path lemmas (`m = 3, 4, 5, 6`) -/

lemma card3_of_distinct {v0 v1 v2 : V} {K : Finset V}
    (hK3 : K.card = 3) (h0 : v0 ∈ K) (h1 : v1 ∈ K) (h2 : v2 ∈ K)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2) :
    K = {v0, v1, v2} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_pair h12, hK3]

lemma card4_of_distinct {v0 v1 v2 v3 : V} {K : Finset V}
    (hK4 : K.card = 4) (h0 : v0 ∈ K) (h1 : v1 ∈ K) (h2 : v2 ∈ K) (h3 : v3 ∈ K)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    K = {v0, v1, v2, v3} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_pair h23, hK4]

private lemma card5_of_distinct {v0 v1 v2 v3 v4 : V} {K : Finset V}
    (hK5 : K.card = 5) (h0 : v0 ∈ K) (h1 : v1 ∈ K) (h2 : v2 ∈ K) (h3 : v3 ∈ K) (h4 : v4 ∈ K)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4) :
    K = {v0, v1, v2, v3, v4} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04]),
        Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_pair h34, hK5]

lemma comp3_ham_AB {G : SimpleGraph V} [DecidableRel G.Adj]
    (K A B : Finset V) (hK3 : K.card = 3)
    (hKconn : (G.induce (K : Set V)).Connected)
    (hAsub : A ⊆ K) (hBsub : B ⊆ K) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB2 : 2 ≤ (A ∪ B).card)
    (hdeg : ∀ v ∈ K, 3 ≤ (G.neighborFinset v ∩ K).card +
      (if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0)) :
    ∃ p : Fin 3 → V, Function.Injective p ∧ (∀ i, p i ∈ K) ∧
      p 0 ∈ A ∧ p 2 ∈ B ∧ (∀ i : Fin 2, G.Adj (p i.castSucc) (p i.succ)) := by
  obtain ⟨x0, x1, x2, h01, h02, h12, hKeq⟩ := Finset.card_eq_three.mp hK3
  have hx0K : x0 ∈ K := by rw [hKeq]; simp
  have hx1K : x1 ∈ K := by rw [hKeq]; simp
  have hx2K : x2 ∈ K := by rw [hKeq]; simp
  have hK_AB : K ⊆ A ∪ B := fun v hv => by
    have hd := hdeg v hv
    have hle : (G.neighborFinset v ∩ K).card ≤ 2 := by
      have hsub : G.neighborFinset v ∩ K ⊆ K.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm,
          (Finset.mem_inter.mp hw).2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv, hK3] at hc; exact hc
    by_contra hno
    rw [Finset.mem_union, not_or] at hno
    rw [if_neg hno.1, if_neg hno.2] at hd; omega
  have mk3 : ∀ (a b c : V), a ∈ K → b ∈ K → c ∈ K →
      a ≠ b → a ≠ c → b ≠ c → a ∈ A → c ∈ B → G.Adj a b → G.Adj b c →
      ∃ p : Fin 3 → V, Function.Injective p ∧ (∀ i, p i ∈ K) ∧
        p 0 ∈ A ∧ p 2 ∈ B ∧ (∀ i : Fin 2, G.Adj (p i.castSucc) (p i.succ)) := by
    intro a b c haK hbK hcK hab hac hbc haA hcB e1 e2
    refine ⟨![a, b, c], fun i j hij => by
      fin_cases i <;> fin_cases j <;> dsimp at hij
      all_goals first
        | rfl | exact absurd hij hab | exact absurd hij.symm hab
        | exact absurd hij hac | exact absurd hij.symm hac
        | exact absurd hij hbc | exact absurd hij.symm hbc,
      fun i => by fin_cases i <;> assumption, haA, hcB,
      fun i => by fin_cases i <;> assumption⟩
  have hAB_pair : ∃ x : V, x ∈ A ∧ ∃ y : V, y ∈ B ∧ x ≠ y := by
    by_contra hno; push Not at hno
    obtain ⟨x, hxA⟩ := hAne
    obtain ⟨y, hyB⟩ := hBne
    have hxy : y = x := (hno x hxA y hyB).symm
    have hsub : A ∪ B ⊆ {x} := fun z hz => by
      rcases Finset.mem_union.mp hz with hzA | hzB
      · exact Finset.mem_singleton.mpr (by rw [← hxy]; exact hno z hzA y hyB)
      · exact Finset.mem_singleton.mpr (hno x hxA z hzB).symm
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
  have h2_adj : ∀ (a b c : V), a ∈ K → b ∈ K → c ∈ K →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b → G.Adj b c →
      ∃ p : Fin 3 → V, Function.Injective p ∧ (∀ i, p i ∈ K) ∧
        p 0 ∈ A ∧ p 2 ∈ B ∧ (∀ i : Fin 2, G.Adj (p i.castSucc) (p i.succ)) := by
    intro a b c haK hbK hcK hab hac hbc eab ebc
    have hKeq' : K = {a, b, c} := card3_of_distinct hK3 haK hbK hcK hab hac hbc
    by_cases eac : G.Adj a c
    · obtain ⟨x, hxA, y, hyB, hxy⟩ := hAB_pair
      have hxK := hAsub hxA; have hyK := hBsub hyB
      have htri : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v := fun u hu v hv huv => by
        rw [hKeq'] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl huv | exact eab | exact eab.symm
          | exact eac | exact eac.symm | exact ebc | exact ebc.symm
      have hrem : ((K.erase x).erase y).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyK⟩),
            Finset.card_erase_of_mem hxK, hK3]
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem
      have hz_er : z ∈ (K.erase x).erase y := hz_eq ▸ Finset.mem_singleton_self z
      have hzy : z ≠ y := (Finset.mem_erase.mp hz_er).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_er).2).1
      have hzK : z ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_er).2).2
      exact mk3 x z y hxK hzK hyK hzx.symm hxy hzy
        hxA hyB (htri x hxK z hzK hzx.symm) (htri z hzK y hyK hzy)
    · have ha_sub : G.neighborFinset a ∩ K ⊆ {b} := fun w hw => by
        have haw := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1
        have hwK := (Finset.mem_inter.mp hw).2
        rw [hKeq'] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
        rcases hwK with rfl | rfl | rfl
        · exact absurd haw (G.loopless.irrefl _)
        · simp
        · exact absurd haw eac
      have hc_sub : G.neighborFinset c ∩ K ⊆ {b} := fun w hw => by
        have hcw := (G.mem_neighborFinset c w).mp (Finset.mem_inter.mp hw).1
        have hwK := (Finset.mem_inter.mp hw).2
        rw [hKeq'] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
        rcases hwK with rfl | rfl | rfl
        · exact absurd hcw.symm eac
        · simp
        · exact absurd hcw (G.loopless.irrefl _)
      have hda := (Finset.card_le_card ha_sub).trans_eq (Finset.card_singleton b)
      have hdc := (Finset.card_le_card hc_sub).trans_eq (Finset.card_singleton b)
      have ha_deg := hdeg a haK; have hc_deg := hdeg c hcK
      have haA : a ∈ A := by by_contra h; rw [if_neg h] at ha_deg; split_ifs at ha_deg <;> omega
      have hcB : c ∈ B := by by_contra h; rw [if_neg h] at hc_deg; split_ifs at hc_deg <;> omega
      exact mk3 a b c haK hbK hcK hab hac hbc haA hcB eab ebc
  have hedge : (G.Adj x0 x1 ∧ G.Adj x1 x2) ∨ (G.Adj x0 x2 ∧ G.Adj x2 x1) ∨
      (G.Adj x1 x0 ∧ G.Adj x0 x2) := by
    by_cases e01 : G.Adj x0 x1 <;> by_cases e02 : G.Adj x0 x2 <;> by_cases e12 : G.Adj x1 x2
    · exact Or.inl ⟨e01, e12⟩
    · exact Or.inr (Or.inr ⟨e01.symm, e02⟩)
    · exact Or.inl ⟨e01, e12⟩
    · exfalso
      exact (hKconn.preconnected ⟨x2, hx2K⟩ ⟨x0, hx0K⟩).elim fun w => by
        have hw : ∀ {p q : (K : Set V)} (t : (G.induce (K : Set V)).Walk p q),
            p.1 = x2 → q.1 ≠ x2 → False := by
          intro p q t; induction t with
          | nil => intro hp hq; exact hq hp
          | @cons p r q hadj _ _ =>
            intro hp _
            have hadj' : G.Adj x2 r.1 := hp ▸ hadj
            have hKpr : r.1 ∈ ({x0, x1, x2} : Finset V) := hKeq ▸ r.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hKpr
            rcases hKpr with hr | hr | hr
            · exact e02 (hr ▸ hadj').symm
            · exact e12 (hr ▸ hadj').symm
            · exact (G.loopless.irrefl x2) (hr ▸ hadj')
        exact hw w rfl h02
    · exact Or.inr (Or.inl ⟨e02, e12.symm⟩)
    · exfalso
      exact (hKconn.preconnected ⟨x1, hx1K⟩ ⟨x0, hx0K⟩).elim fun w => by
        have hw : ∀ {p q : (K : Set V)} (t : (G.induce (K : Set V)).Walk p q),
            p.1 = x1 → q.1 ≠ x1 → False := by
          intro p q t; induction t with
          | nil => intro hp hq; exact hq hp
          | @cons p r q hadj _ _ =>
            intro hp _
            have hadj' : G.Adj x1 r.1 := hp ▸ hadj
            have hKpr : r.1 ∈ ({x0, x1, x2} : Finset V) := hKeq ▸ r.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hKpr
            rcases hKpr with hr | hr | hr
            · exact e01 (hr ▸ hadj').symm
            · exact (G.loopless.irrefl x1) (hr ▸ hadj')
            · exact e12 (hr ▸ hadj')
        exact hw w rfl h01
    · exfalso
      exact (hKconn.preconnected ⟨x0, hx0K⟩ ⟨x2, hx2K⟩).elim fun w => by
        have hw : ∀ {p q : (K : Set V)} (t : (G.induce (K : Set V)).Walk p q),
            p.1 = x0 → q.1 ≠ x0 → False := by
          intro p q t; induction t with
          | nil => intro hp hq; exact hq hp
          | @cons p r q hadj _ _ =>
            intro hp _
            have hadj' : G.Adj x0 r.1 := hp ▸ hadj
            have hKpr : r.1 ∈ ({x0, x1, x2} : Finset V) := hKeq ▸ r.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hKpr
            rcases hKpr with hr | hr | hr
            · exact (G.loopless.irrefl x0) (hr ▸ hadj')
            · exact e01 (hr ▸ hadj')
            · exact e02 (hr ▸ hadj')
        exact hw w rfl h02.symm
    · exfalso
      exact (hKconn.preconnected ⟨x0, hx0K⟩ ⟨x1, hx1K⟩).elim fun w => by
        have hw : ∀ {p q : (K : Set V)} (t : (G.induce (K : Set V)).Walk p q),
            p.1 = x0 → q.1 ≠ x0 → False := by
          intro p q t; induction t with
          | nil => intro hp hq; exact hq hp
          | @cons p r q hadj _ _ =>
            intro hp _
            have hadj' : G.Adj x0 r.1 := hp ▸ hadj
            have hKpr : r.1 ∈ ({x0, x1, x2} : Finset V) := hKeq ▸ r.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hKpr
            rcases hKpr with hr | hr | hr
            · exact (G.loopless.irrefl x0) (hr ▸ hadj')
            · exact e01 (hr ▸ hadj')
            · exact e02 (hr ▸ hadj')
        exact hw w rfl h01.symm
  rcases hedge with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact h2_adj x0 x1 x2 hx0K hx1K hx2K h01 h02 h12 e1 e2
  · exact h2_adj x0 x2 x1 hx0K hx2K hx1K h02 h01 h12.symm e1 e2
  · exact h2_adj x1 x0 x2 hx1K hx0K hx2K h01.symm h12 h02 e1 e2

private lemma chain4_to_path4 {G : SimpleGraph V} {K₁ B : Finset V}
    {v0 v1 v2 v3 : V}
    (h0 : v0 ∈ K₁) (h1 : v1 ∈ K₁) (h2 : v2 ∈ K₁) (h3 : v3 ∈ K₁)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (hv0B : v0 ∈ B) :
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
  let p : Fin 4 → V := ![v0, v1, v2, v3]
  refine ⟨p, fun a b hab => ?_, fun i => by fin_cases i <;> assumption, hv0B,
    fun i => by fin_cases i <;> simpa [p]⟩
  fin_cases a <;> fin_cases b <;> dsimp [p] at hab
  all_goals first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›

lemma comp4_ham_from_B_gen {G : SimpleGraph V} [DecidableRel G.Adj]
    (K₁ B : Finset V) (hK4 : K₁.card = 4)
    (hKconn : (G.induce (K₁ : Set V)).Connected)
    (hBsub : B ⊆ K₁) (hBne : B.Nonempty)
    (hB1 : ∀ v ∈ K₁, v ∉ B → 2 ≤ (G.neighborFinset v ∩ K₁).card)
    (hno_star : ∀ c ∈ K₁, ¬ (∀ v ∈ K₁, v ≠ c → (G.neighborFinset v ∩ K₁).card = 1)) :
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  have hKpos : ∀ v ∈ K₁, 1 ≤ (G.neighborFinset v ∩ K₁).card := fun v hv => by
    by_contra h0
    have hemp : G.neighborFinset v ∩ K₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨w, hw, hvw⟩ := Finset.exists_mem_ne (by omega : 1 < K₁.card) v
    exact (hKconn.preconnected ⟨v, hv⟩ ⟨w, hw⟩).elim fun p => by
      cases p with
      | nil => exact hvw rfl
      | @cons _ x _ hadj _ =>
        exact Finset.notMem_empty x.1 (hemp ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x.1).mpr hadj, x.2⟩)
  obtain ⟨u0, hu0K⟩ := Finset.card_pos.mp (by omega : 0 < K₁.card)
  have hu0_pos := hKpos u0 hu0K
  obtain ⟨u1, hu1_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u0 ∩ K₁).card)
  have hu01 : G.Adj u0 u1 := (G.mem_neighborFinset u0 u1).mp (Finset.mem_inter.mp hu1_in).1
  have hu1K : u1 ∈ K₁ := (Finset.mem_inter.mp hu1_in).2
  have hu01_ne : u0 ≠ u1 := hu01.ne
  have hrem2 : ((K₁.erase u0).erase u1).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu01_ne.symm, hu1K⟩),
        Finset.card_erase_of_mem hu0K, hK4]
  obtain ⟨u2, u3, hu23, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have hu2_er : u2 ∈ (K₁.erase u0).erase u1 := by rw [hrem_eq]; simp
  have hu3_er : u3 ∈ (K₁.erase u0).erase u1 := by rw [hrem_eq]; simp
  have hu2K : u2 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2_er).2).2
  have hu3K : u3 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_er).2).2
  have hu02 : u0 ≠ u2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2_er).2).1.symm
  have hu03 : u0 ≠ u3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_er).2).1.symm
  have hu12 : u1 ≠ u2 := (Finset.mem_erase.mp hu2_er).1.symm
  have hu13 : u1 ≠ u3 := (Finset.mem_erase.mp hu3_er).1.symm
  have hK_eq : K₁ = {u0, u1, u2, u3} :=
    card4_of_distinct hK4 hu0K hu1K hu2K hu3K hu01_ne hu02 hu03 hu12 hu13 hu23
  have hpath_to_B : ∀ (a b c d : V),
      a ∈ K₁ → b ∈ K₁ → c ∈ K₁ → d ∈ K₁ →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d →
      ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
        ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd
    by_cases haB : a ∈ B
    · exact chain4_to_path4 ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd haB
    · by_cases hdB : d ∈ B
      · exact chain4_to_path4 hd hc hb ha hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm ecd.symm ebc.symm eab.symm hdB
      · have hK4' : K₁ = {a, b, c, d} := card4_of_distinct hK4 ha hb hc hd hab hac had hbc hbd hcd
        obtain ⟨x, hxB⟩ := hBne
        have hxK := hBsub hxB
        rw [hK4'] at hxK; simp only [Finset.mem_insert, Finset.mem_singleton] at hxK
        have ha2 := hB1 a ha haB
        have hd2 := hB1 d hd hdB
        have ha_hit : G.Adj a c ∨ G.Adj a d := by
          by_contra hno; push Not at hno
          have hsub : G.neighborFinset a ∩ K₁ ⊆ {b} := fun w hw => by
            have haw := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1
            have hwK := (Finset.mem_inter.mp hw).2
            rw [hK4'] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl | rfl
            · exact absurd haw (G.loopless.irrefl _)
            · simp
            · exact absurd haw hno.1
            · exact absurd haw hno.2
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton b); omega
        have hd_hit : G.Adj d a ∨ G.Adj d b := by
          by_contra hno; push Not at hno
          have hsub : G.neighborFinset d ∩ K₁ ⊆ {c} := fun w hw => by
            have hdw := (G.mem_neighborFinset d w).mp (Finset.mem_inter.mp hw).1
            have hwK := (Finset.mem_inter.mp hw).2
            rw [hK4'] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl | rfl
            · exact absurd hdw hno.1
            · exact absurd hdw hno.2
            · simp
            · exact absurd hdw (G.loopless.irrefl _)
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c); omega
        rcases hxK with rfl | rfl | rfl | rfl
        · exact absurd hxB haB
        · rcases hd_hit with hda | hdb
          · exact chain4_to_path4 hb hc hd ha hbc hbd hab.symm hcd hac.symm had.symm ebc ecd hda hxB
          · rcases ha_hit with hac' | had'
            · exact chain4_to_path4 hb hd hc ha hbd hbc hab.symm hcd.symm had.symm hac.symm hdb.symm ecd.symm hac'.symm hxB
            · exact chain4_to_path4 hb hc hd ha hbc hbd hab.symm hcd hac.symm had.symm ebc ecd had'.symm hxB
        · rcases ha_hit with hac' | had'
          · rcases hd_hit with hda | hdb
            · exact chain4_to_path4 hc hd ha hb hcd hac.symm hbc.symm had.symm hbd.symm hab ecd hda eab hxB
            · exact chain4_to_path4 hc ha hb hd hac.symm hbc.symm hcd hab had hbd hac'.symm eab hdb.symm hxB
          · exact chain4_to_path4 hc hb ha hd hbc.symm hac.symm hcd hab.symm hbd had ebc.symm eab.symm had' hxB
        · exact absurd hxB hdB
  have hbridge : G.Adj u0 u2 ∨ G.Adj u0 u3 ∨ G.Adj u1 u2 ∨ G.Adj u1 u3 := by
    by_contra hno; push Not at hno
    exact (hKconn.preconnected ⟨u0, hu0K⟩ ⟨u2, hu2K⟩).elim fun p => by
      have hreach : ∀ {a b : (K₁ : Set V)} (w : (G.induce (K₁ : Set V)).Walk a b),
          a.1 = u0 ∨ a.1 = u1 → b.1 = u2 ∨ b.1 = u3 → False := by
        intro a b w
        induction w with
        | nil =>
          intro ha hb
          rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h] at h'
          · exact hu02 h'
          · exact hu03 h'
          · exact hu12 h'
          · exact hu13 h'
        | @cons a c b hadj _ ih =>
          intro ha hb
          have hac : G.Adj a.1 c.1 := hadj
          have hcK' : c.1 ∈ ({u0, u1, u2, u3} : Finset V) := hK_eq ▸ c.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcK'
          rcases ha with h | h <;> rcases hcK' with hc | hc | hc | hc
          · exact ih (Or.inl hc) hb
          · exact ih (Or.inr hc) hb
          · exact hno.1 (h ▸ hc ▸ hac)
          · exact hno.2.1 (h ▸ hc ▸ hac)
          · exact ih (Or.inl hc) hb
          · exact ih (Or.inr hc) hb
          · exact hno.2.2.1 (h ▸ hc ▸ hac)
          · exact hno.2.2.2 (h ▸ hc ▸ hac)
      exact hreach p (Or.inl rfl) (Or.inl rfl)
  by_cases h23 : G.Adj u2 u3
  · rcases hbridge with h02 | h03 | h12 | h13
    · exact hpath_to_B u1 u0 u2 u3 hu1K hu0K hu2K hu3K hu01_ne.symm hu12 hu13 hu02 hu03 hu23 hu01.symm h02 h23
    · exact hpath_to_B u1 u0 u3 u2 hu1K hu0K hu3K hu2K hu01_ne.symm hu13 hu12 hu03 hu02 hu23.symm hu01.symm h03 h23.symm
    · exact hpath_to_B u0 u1 u2 u3 hu0K hu1K hu2K hu3K hu01_ne hu02 hu03 hu12 hu13 hu23 hu01 h12 h23
    · exact hpath_to_B u0 u1 u3 u2 hu0K hu1K hu3K hu2K hu01_ne hu03 hu02 hu13 hu12 hu23.symm hu01 h13 h23.symm
  · have hu2_hit : G.Adj u2 u0 ∨ G.Adj u2 u1 := by
      have hu2p := hKpos u2 hu2K
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u2 ∩ K₁).card)
      have h2w := (G.mem_neighborFinset u2 w).mp (Finset.mem_inter.mp hw).1
      have hwK : w ∈ ({u0, u1, u2, u3} : Finset V) := hK_eq ▸ (Finset.mem_inter.mp hw).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
      rcases hwK with rfl | rfl | rfl | rfl
      · exact Or.inl h2w
      · exact Or.inr h2w
      · exact absurd h2w (G.loopless.irrefl _)
      · exact absurd h2w h23
    have hu3_hit : G.Adj u3 u0 ∨ G.Adj u3 u1 := by
      have hu3p := hKpos u3 hu3K
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u3 ∩ K₁).card)
      have h3w := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
      have hwK : w ∈ ({u0, u1, u2, u3} : Finset V) := hK_eq ▸ (Finset.mem_inter.mp hw).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
      rcases hwK with rfl | rfl | rfl | rfl
      · exact Or.inl h3w
      · exact Or.inr h3w
      · exact absurd h3w.symm h23
      · exact absurd h3w (G.loopless.irrefl _)
    rcases hu2_hit with h20 | h21 <;> rcases hu3_hit with h30 | h31
    · by_cases h21 : G.Adj u2 u1
      · exact hpath_to_B u3 u0 u2 u1 hu3K hu0K hu2K hu1K hu03.symm hu23.symm hu13.symm hu02 hu01_ne hu12.symm h30 h20.symm h21
      · by_cases h31 : G.Adj u3 u1
        · exact hpath_to_B u2 u0 u3 u1 hu2K hu0K hu3K hu1K hu02.symm hu23 hu12.symm hu03 hu01_ne hu13.symm h20 h30.symm h31
        · exfalso
          have hu1_pos := hKpos u1 hu1K
          have hu2_pos := hKpos u2 hu2K
          have hu3_pos := hKpos u3 hu3K
          refine hno_star u0 hu0K (fun v hv hv0 => ?_)
          rw [hK_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact absurd rfl hv0
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u0} := fun w hw => by
              have h1w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · simp
              · exact absurd h1w (G.loopless.irrefl _)
              · exact absurd h1w.symm h21
              · exact absurd h1w.symm h31
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u0)) hu1_pos
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u0} := fun w hw => by
              have h2w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · simp
              · exact absurd h2w h21
              · exact absurd h2w (G.loopless.irrefl _)
              · exact absurd h2w h23
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u0)) hu2_pos
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u0} := fun w hw => by
              have h3w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · simp
              · exact absurd h3w h31
              · exact absurd h3w.symm h23
              · exact absurd h3w (G.loopless.irrefl _)
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u0)) hu3_pos
    · exact hpath_to_B u2 u0 u1 u3 hu2K hu0K hu1K hu3K hu02.symm hu12.symm hu23 hu01_ne hu03 hu13 h20 hu01 h31.symm
    · exact hpath_to_B u3 u0 u1 u2 hu3K hu0K hu1K hu2K hu03.symm hu13.symm hu23.symm hu01_ne hu02 hu12 h30 hu01 h21.symm
    · by_cases h20 : G.Adj u2 u0
      · exact hpath_to_B u3 u1 u2 u0 hu3K hu1K hu2K hu0K hu13.symm hu23.symm hu03.symm hu12 hu01_ne.symm hu02.symm h31 h21.symm h20
      · by_cases h30 : G.Adj u3 u0
        · exact hpath_to_B u2 u1 u3 u0 hu2K hu1K hu3K hu0K hu12.symm hu23 hu02.symm hu13 hu01_ne.symm hu03.symm h21 h31.symm h30
        · exfalso
          have hu2_pos := hKpos u2 hu2K
          have hu3_pos := hKpos u3 hu3K
          refine hno_star u1 hu1K (fun v hv hv1 => ?_)
          rw [hK_eq] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u1} := fun w hw => by
              have h0w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · exact absurd h0w (G.loopless.irrefl _)
              · simp
              · exact absurd h0w.symm h20
              · exact absurd h0w.symm h30
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u1)) hu0_pos
          · exact absurd rfl hv1
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u1} := fun w hw => by
              have h2w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · exact absurd h2w h20
              · simp
              · exact absurd h2w (G.loopless.irrefl _)
              · exact absurd h2w h23
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u1)) hu2_pos
          · have hs : G.neighborFinset v ∩ K₁ ⊆ {u1} := fun w hw => by
              have h3w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              have hwK := (Finset.mem_inter.mp hw).2
              rw [hK_eq] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl
              · exact absurd h3w h30
              · simp
              · exact absurd h3w.symm h23
              · exact absurd h3w (G.loopless.irrefl _)
            exact le_antisymm ((Finset.card_le_card hs).trans_eq (Finset.card_singleton u1)) hu3_pos

private lemma comp4_ham_from_B {G : SimpleGraph V} [DecidableRel G.Adj]
    (K₁ A B : Finset V) (hK4 : K₁.card = 4)
    (hKconn : (G.induce (K₁ : Set V)).Connected)
    (hAK1 : (A ∩ K₁).card ≤ 2)
    (hBsub : B ⊆ K₁) (hBne : B.Nonempty)
    (hdeg : ∀ v ∈ K₁, (if v ∈ A then 2 else 3) ≤ (G.neighborFinset v ∩ K₁).card + (if v ∈ B then 1 else 0)) :
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
  refine comp4_ham_from_B_gen K₁ B hK4 hKconn hBsub hBne (fun v hv hvB => ?_) (fun c hc hstar => ?_)
  · have hd := hdeg v hv; rw [if_neg hvB] at hd
    by_cases hvA : v ∈ A <;> [rw [if_pos hvA] at hd; rw [if_neg hvA] at hd] <;> omega
  · have hc_er : (K₁.erase c).card = 3 := by rw [Finset.card_erase_of_mem hc, hK4]
    have hsub : K₁.erase c ⊆ A ∩ K₁ := fun v hv => by
      have hvc := (Finset.mem_erase.mp hv).1
      have hvK := (Finset.mem_erase.mp hv).2
      have h1 := hstar v hvK hvc
      have hd := hdeg v hvK
      refine Finset.mem_inter.mpr ⟨?_, hvK⟩
      by_contra hvA; rw [if_neg hvA] at hd
      by_cases hvB : v ∈ B <;> [rw [if_pos hvB] at hd; rw [if_neg hvB] at hd] <;> omega
    have := Finset.card_le_card hsub; omega

private lemma chain4_AB {G : SimpleGraph V} {K₁ A B : Finset V}
    {v0 v1 v2 v3 : V}
    (h0 : v0 ∈ K₁) (h1 : v1 ∈ K₁) (h2 : v2 ∈ K₁) (h3 : v3 ∈ K₁)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (hv0A : v0 ∈ A) (hv3B : v3 ∈ B) :
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧
      p 0 ∈ A ∧ p 3 ∈ B ∧ ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
  let p : Fin 4 → V := ![v0, v1, v2, v3]
  refine ⟨p, fun a b hab => ?_, fun i => by fin_cases i <;> assumption, hv0A, hv3B,
    fun i => by fin_cases i <;> simpa [p]⟩
  fin_cases a <;> fin_cases b <;> dsimp [p] at hab
  all_goals first
    | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›

lemma comp4_ham_AB {G : SimpleGraph V} [DecidableRel G.Adj]
    (K₁ A B : Finset V) (hK4 : K₁.card = 4)
    (hKconn : (G.induce (K₁ : Set V)).Connected)
    (hAsub : A ⊆ K₁) (hBsub : B ⊆ K₁) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB2 : 2 ≤ (A ∪ B).card)
    (hdeg : ∀ v ∈ K₁, 3 ≤ (G.neighborFinset v ∩ K₁).card +
      (if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0))
    (hno_star : ∀ c ∈ K₁, ¬ (∀ v ∈ K₁, v ≠ c → (G.neighborFinset v ∩ K₁).card = 1)) :
    ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧
      p 0 ∈ A ∧ p 3 ∈ B ∧ ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  obtain ⟨q, hqinj, hqmem, _, hqadj⟩ :=
    comp4_ham_from_B_gen K₁ K₁ hK4 hKconn Subset.rfl
      (Finset.card_pos.mp (by omega)) (fun _ _ h => absurd ‹_› h) hno_star
  let a := q 0; let b := q 1; let c := q 2; let d := q 3
  have ha : a ∈ K₁ := hqmem 0; have hb : b ∈ K₁ := hqmem 1
  have hc : c ∈ K₁ := hqmem 2; have hd : d ∈ K₁ := hqmem 3
  have hab : a ≠ b := hqinj.ne (by decide); have hac : a ≠ c := hqinj.ne (by decide)
  have had : a ≠ d := hqinj.ne (by decide); have hbc : b ≠ c := hqinj.ne (by decide)
  have hbd : b ≠ d := hqinj.ne (by decide); have hcd : c ≠ d := hqinj.ne (by decide)
  have eab : G.Adj a b := hqadj 0; have ebc : G.Adj b c := hqadj 1; have ecd : G.Adj c d := hqadj 2
  have hKeq : K₁ = {a, b, c, d} := card4_of_distinct hK4 ha hb hc hd hab hac had hbc hbd hcd
  have hAB_pair : ∃ x : V, x ∈ A ∧ ∃ y : V, y ∈ B ∧ x ≠ y := by
    by_contra hno; push Not at hno
    obtain ⟨x, hxA⟩ := hAne; obtain ⟨y, hyB⟩ := hBne
    have hxy : y = x := (hno x hxA y hyB).symm
    have hsub : A ∪ B ⊆ {x} := fun z hz => by
      rcases Finset.mem_union.mp hz with hzA | hzB
      · exact Finset.mem_singleton.mpr (by rw [← hxy]; exact hno z hzA y hyB)
      · exact Finset.mem_singleton.mpr (hno x hxA z hzB).symm
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
  by_cases ead : G.Adj a d
  · by_cases h1 : a ∈ A ∧ d ∈ B
    · exact chain4_AB ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd h1.1 h1.2
    by_cases h2 : d ∈ A ∧ a ∈ B
    · exact chain4_AB hd hc hb ha hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm ecd.symm ebc.symm eab.symm h2.1 h2.2
    by_cases h3 : b ∈ A ∧ a ∈ B
    · exact chain4_AB hb hc hd ha hbc hbd hab.symm hcd hac.symm had.symm ebc ecd ead.symm h3.1 h3.2
    by_cases h4 : a ∈ A ∧ b ∈ B
    · exact chain4_AB ha hd hc hb had hac hab hcd.symm hbd.symm hbc.symm ead ecd.symm ebc.symm h4.1 h4.2
    by_cases h5 : c ∈ A ∧ b ∈ B
    · exact chain4_AB hc hd ha hb hcd hac.symm hbc.symm had.symm hbd.symm hab ecd ead.symm eab h5.1 h5.2
    by_cases h6 : b ∈ A ∧ c ∈ B
    · exact chain4_AB hb ha hd hc hab.symm hbd hbc had hac hcd.symm eab.symm ead ecd.symm h6.1 h6.2
    by_cases h7 : d ∈ A ∧ c ∈ B
    · exact chain4_AB hd ha hb hc had.symm hbd.symm hcd.symm hab hac hbc ead.symm eab ebc h7.1 h7.2
    by_cases h8 : c ∈ A ∧ d ∈ B
    · exact chain4_AB hc hb ha hd hbc.symm hac.symm hcd hab.symm hbd had ebc.symm eab.symm ead h8.1 h8.2
    obtain ⟨x, hxA, y, hyB, hxy⟩ := hAB_pair
    have hxK : x ∈ ({a, b, c, d} : Finset V) := hKeq ▸ hAsub hxA
    have hyK : y ∈ ({a, b, c, d} : Finset V) := hKeq ▸ hBsub hyB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxK hyK
    have hbd_or_hac : (G.Adj b d ∧ ((x = a ∧ y = c) ∨ (x = c ∧ y = a))) ∨
        (G.Adj a c ∧ ((x = b ∧ y = d) ∨ (x = d ∧ y = b))) := by
      have deg3_diag : ∀ (u v w1 w2 : V), u ∈ K₁ → K₁ = {u, v, w1, w2} →
          w1 ≠ w2 → u ∉ A → u ∉ B → G.Adj u v := by
        intro u v w1 w2 huK hKu w12 huA huB
        by_contra hno
        have hdu := hdeg u huK; rw [if_neg huA, if_neg huB] at hdu
        have hsub : G.neighborFinset u ∩ K₁ ⊆ {w1, w2} := fun z hz => by
          have huz := (G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hz).1
          have hzK : z ∈ ({u, v, w1, w2} : Finset V) := hKu ▸ (Finset.mem_inter.mp hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
          rcases hzK with rfl | rfl | rfl | rfl
          · exact absurd huz (G.loopless.irrefl _)
          · exact absurd huz hno
          · simp
          · simp
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair w12); omega
      rcases hxK with rfl | rfl | rfl | rfl <;> rcases hyK with rfl | rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact absurd (And.intro hxA hyB) h4
      · left; exact ⟨deg3_diag b d a c hb (card4_of_distinct hK4 hb hd ha hc hbd hab.symm hbc had.symm hcd.symm hac) hac (fun hm => h6 ⟨hm, hyB⟩) (fun hm => h4 ⟨hxA, hm⟩), Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd (And.intro hxA hyB) h1
      · exact absurd (And.intro hxA hyB) h3
      · exact absurd rfl hxy
      · exact absurd (And.intro hxA hyB) h6
      · right; exact ⟨deg3_diag a c b d ha (card4_of_distinct hK4 ha hc hb hd hac hab had hbc.symm hcd hbd) hbd (fun hm => h1 ⟨hm, hyB⟩) (fun hm => h3 ⟨hxA, hm⟩), Or.inl ⟨rfl, rfl⟩⟩
      · left; exact ⟨deg3_diag b d a c hb (card4_of_distinct hK4 hb hd ha hc hbd hab.symm hbc had.symm hcd.symm hac) hac (fun hm => h3 ⟨hm, hyB⟩) (fun hm => h5 ⟨hxA, hm⟩), Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd (And.intro hxA hyB) h5
      · exact absurd rfl hxy
      · exact absurd (And.intro hxA hyB) h8
      · exact absurd (And.intro hxA hyB) h2
      · right; exact ⟨deg3_diag a c b d ha (card4_of_distinct hK4 ha hc hb hd hac hab had hbc.symm hcd hbd) hbd (fun hm => h4 ⟨hm, hyB⟩) (fun hm => h2 ⟨hxA, hm⟩), Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd (And.intro hxA hyB) h7
      · exact absurd rfl hxy
    rcases hbd_or_hac with ⟨ebd, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨eac, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact chain4_AB ha hb hd hc hab had hac hbd hbc hcd.symm eab ebd ecd.symm hxA hyB
    · exact chain4_AB hc hd hb ha hcd hbc.symm hac.symm hbd.symm had.symm hab.symm ecd ebd.symm eab.symm hxA hyB
    · exact chain4_AB hb ha hc hd hab.symm hbc hbd hac had hcd eab.symm eac ecd hxA hyB
    · exact chain4_AB hd hc ha hb hcd.symm had.symm hbd.symm hac.symm hbc.symm hab ecd.symm eac.symm eab hxA hyB
  · by_cases had_AB : a ∈ A ∧ d ∈ B
    · exact chain4_AB ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd had_AB.1 had_AB.2
    by_cases hda_AB : d ∈ A ∧ a ∈ B
    · exact chain4_AB hd hc hb ha hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm ecd.symm ebc.symm eab.symm hda_AB.1 hda_AB.2
    have hdeg_le2 : ∀ (x y1 y2 : V), x ∈ K₁ → K₁ = {x, y1, y2, a} ∨ K₁ = {x, y1, y2, d} →
        (x = a → ¬ G.Adj x d) → (x = d → ¬ G.Adj x a) →
        y1 ≠ y2 → True := fun _ _ _ _ _ _ _ _ => trivial
    have hda_le2 : (G.neighborFinset a ∩ K₁).card ≤ 2 := by
      have hsub : G.neighborFinset a ∩ K₁ ⊆ {b, c} := fun w hw => by
        have haw := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1
        have hwK : w ∈ ({a, b, c, d} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
        rcases hwK with rfl | rfl | rfl | rfl
        · exact absurd haw (G.loopless.irrefl _)
        · simp
        · simp
        · exact absurd haw ead
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hbc)
    have hdd_le2 : (G.neighborFinset d ∩ K₁).card ≤ 2 := by
      have hsub : G.neighborFinset d ∩ K₁ ⊆ {b, c} := fun w hw => by
        have hdw := (G.mem_neighborFinset d w).mp (Finset.mem_inter.mp hw).1
        have hwK : w ∈ ({a, b, c, d} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
        rcases hwK with rfl | rfl | rfl | rfl
        · exact absurd hdw.symm ead
        · simp
        · simp
        · exact absurd hdw (G.loopless.irrefl _)
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hbc)
    have ha_AB : a ∈ A ∨ a ∈ B := by
      have := hdeg a ha; by_contra hno; rw [not_or] at hno; rw [if_neg hno.1, if_neg hno.2] at this; omega
    have hd_AB : d ∈ A ∨ d ∈ B := by
      have := hdeg d hd; by_contra hno; rw [not_or] at hno; rw [if_neg hno.1, if_neg hno.2] at this; omega
    have hsubcase : ∀ (a0 b0 c0 d0 : V), a0 ∈ K₁ → b0 ∈ K₁ → c0 ∈ K₁ → d0 ∈ K₁ →
        a0 ≠ b0 → a0 ≠ c0 → a0 ≠ d0 → b0 ≠ c0 → b0 ≠ d0 → c0 ≠ d0 →
        G.Adj a0 b0 → G.Adj b0 c0 → G.Adj c0 d0 → ¬ G.Adj a0 d0 →
        a0 ∈ A → d0 ∈ A → d0 ∉ B →
        ∃ p : Fin 4 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧
          p 0 ∈ A ∧ p 3 ∈ B ∧ ∀ i : Fin 3, G.Adj (p i.castSucc) (p i.succ) := by
      intro a0 b0 c0 d0 ha0 hb0 hc0 hd0 hab0 hac0 had0 hbc0 hbd0 hcd0 eab0 ebc0 ecd0 ead0 ha0A hd0A hd0B
      have hKeq0 : K₁ = {a0, b0, c0, d0} := card4_of_distinct hK4 ha0 hb0 hc0 hd0 hab0 hac0 had0 hbc0 hbd0 hcd0
      have edb0 : G.Adj d0 b0 := by
        by_contra hno
        have hdd0 := hdeg d0 hd0; rw [if_pos hd0A, if_neg hd0B] at hdd0
        have hsub : G.neighborFinset d0 ∩ K₁ ⊆ {c0} := fun w hw => by
          have hdw := (G.mem_neighborFinset d0 w).mp (Finset.mem_inter.mp hw).1
          have hwK : w ∈ ({a0, b0, c0, d0} : Finset V) := hKeq0 ▸ (Finset.mem_inter.mp hw).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
          rcases hwK with rfl | rfl | rfl | rfl
          · exact absurd hdw.symm ead0
          · exact absurd hdw hno
          · simp
          · exact absurd hdw (G.loopless.irrefl _)
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c0); omega
      by_cases hc0B : c0 ∈ B
      · exact chain4_AB ha0 hb0 hd0 hc0 hab0 had0 hac0 hbd0 hbc0 hcd0.symm eab0 edb0.symm ecd0.symm ha0A hc0B
      · by_cases hb0B : b0 ∈ B
        · by_cases eca0 : G.Adj c0 a0
          · exact chain4_AB hd0 hc0 ha0 hb0 hcd0.symm had0.symm hbd0.symm hac0.symm hbc0.symm hab0 ecd0.symm eca0 eab0 hd0A hb0B
          · have hc0A : c0 ∈ A := by
              by_contra hnA
              have hdc0 := hdeg c0 hc0; rw [if_neg hnA, if_neg hc0B] at hdc0
              have hsub : G.neighborFinset c0 ∩ K₁ ⊆ {b0, d0} := fun w hw => by
                have hcw := (G.mem_neighborFinset c0 w).mp (Finset.mem_inter.mp hw).1
                have hwK : w ∈ ({a0, b0, c0, d0} : Finset V) := hKeq0 ▸ (Finset.mem_inter.mp hw).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                rcases hwK with rfl | rfl | rfl | rfl
                · exact absurd hcw eca0
                · simp
                · exact absurd hcw (G.loopless.irrefl _)
                · simp
              have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hbd0); omega
            have ha0B : a0 ∈ B := by
              by_contra hnB
              have hda0 := hdeg a0 ha0; rw [if_pos ha0A, if_neg hnB] at hda0
              have hsub : G.neighborFinset a0 ∩ K₁ ⊆ {b0} := fun w hw => by
                have haw := (G.mem_neighborFinset a0 w).mp (Finset.mem_inter.mp hw).1
                have hwK : w ∈ ({a0, b0, c0, d0} : Finset V) := hKeq0 ▸ (Finset.mem_inter.mp hw).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                rcases hwK with rfl | rfl | rfl | rfl
                · exact absurd haw (G.loopless.irrefl _)
                · simp
                · exact absurd haw.symm eca0
                · exact absurd haw ead0
              have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton b0); omega
            exact chain4_AB hc0 hd0 hb0 ha0 hcd0 hbc0.symm hac0.symm hbd0.symm had0.symm hab0.symm ecd0 edb0 eab0.symm hc0A ha0B
        · obtain ⟨y, hyB⟩ := hBne
          have hyK : y ∈ ({a0, b0, c0, d0} : Finset V) := hKeq0 ▸ hBsub hyB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyK
          rcases hyK with h1 | h1 | h1 | h1
          · rw [h1] at hyB; exact chain4_AB hd0 hc0 hb0 ha0 hcd0.symm hbd0.symm had0.symm hbc0.symm hac0.symm hab0.symm ecd0.symm ebc0.symm eab0.symm hd0A hyB
          · rw [h1] at hyB; exact absurd hyB hb0B
          · rw [h1] at hyB; exact absurd hyB hc0B
          · rw [h1] at hyB; exact absurd hyB hd0B
    by_cases haA : a ∈ A
    · have hdB : d ∉ B := fun h => had_AB ⟨haA, h⟩
      have hdA : d ∈ A := Or.resolve_right hd_AB hdB
      exact hsubcase a b c d ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd ead haA hdA hdB
    · have haB : a ∈ B := Or.resolve_left ha_AB haA
      by_cases hdA : d ∈ A
      · exact absurd ⟨hdA, haB⟩ hda_AB
      · have hdB : d ∈ B := Or.resolve_left hd_AB hdA
        have eac : G.Adj a c := by
          by_contra hno
          have := hdeg a ha; rw [if_neg haA, if_pos haB] at this
          have hsub : G.neighborFinset a ∩ K₁ ⊆ {b} := fun w hw => by
            have haw := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1
            have hwK : w ∈ ({a, b, c, d} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl | rfl
            · exact absurd haw (G.loopless.irrefl _)
            · simp
            · exact absurd haw hno
            · exact absurd haw ead
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton b); omega
        have edb : G.Adj d b := by
          by_contra hno
          have := hdeg d hd; rw [if_neg hdA, if_pos hdB] at this
          have hsub : G.neighborFinset d ∩ K₁ ⊆ {c} := fun w hw => by
            have hdw := (G.mem_neighborFinset d w).mp (Finset.mem_inter.mp hw).1
            have hwK : w ∈ ({a, b, c, d} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl | rfl
            · exact absurd hdw.symm ead
            · exact absurd hdw hno
            · simp
            · exact absurd hdw (G.loopless.irrefl _)
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c); omega
        obtain ⟨x, hxA⟩ := hAne
        have hxK : x ∈ ({a, b, c, d} : Finset V) := hKeq ▸ hAsub hxA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxK
        rcases hxK with rfl | rfl | rfl | rfl
        · exact absurd hxA haA
        · exact chain4_AB hb ha hc hd hab.symm hbc hbd hac had hcd eab.symm eac ecd hxA hdB
        · exact chain4_AB hc hd hb ha hcd hbc.symm hac.symm hbd.symm had.symm hab.symm ecd edb eab.symm hxA haB
        · exact absurd hxA hdA

private lemma card5_card_eq {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset V).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_pair hde]

private lemma chain5_to_path5 {G : SimpleGraph V} {K₁ B : Finset V}
    {v0 v1 v2 v3 v4 : V}
    (h0 : v0 ∈ K₁) (h1 : v1 ∈ K₁) (h2 : v2 ∈ K₁) (h3 : v3 ∈ K₁) (h4 : v4 ∈ K₁)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (hv0B : v0 ∈ B) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  let p : Fin 5 → V := ![v0, v1, v2, v3, v4]
  refine ⟨p, fun a b hab => ?_, fun i => by fin_cases i <;> assumption, hv0B,
    fun i => by fin_cases i <;> simpa [p]⟩
  fin_cases a <;> fin_cases b <;> dsimp [p] at hab
  all_goals first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›

/-- Connected 5-vertex component `K₁` with `|A ∩ K₁| ≤ 1` always has a Hamilton path starting in `B`. -/
lemma comp5_ham_from_B {G : SimpleGraph V} [DecidableRel G.Adj]
    (K₁ A B : Finset V) (hK5 : K₁.card = 5)
    (hKconn : (G.induce (K₁ : Set V)).Connected)
    (hAK1 : (A ∩ K₁).card ≤ 1)
    (hBsub : B ⊆ K₁) (hBne : B.Nonempty)
    (hdeg : ∀ v ∈ K₁, (if v ∈ A then 2 else 3) ≤ (G.neighborFinset v ∩ K₁).card + (if v ∈ B then 1 else 0)) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  have hKpos : ∀ v ∈ K₁, 1 ≤ (G.neighborFinset v ∩ K₁).card := fun v hv => by
    by_contra h0
    have hemp : G.neighborFinset v ∩ K₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨w, hw, hvw⟩ := Finset.exists_mem_ne (by omega : 1 < K₁.card) v
    obtain ⟨p⟩ := hKconn ⟨v, hv⟩ ⟨w, hw⟩
    cases p with
    | nil => exact hvw rfl
    | @cons _ x _ hadj _ =>
      have hx_mem : x.1 ∈ G.neighborFinset v ∩ K₁ :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x.1).mpr hadj, x.2⟩
      rw [hemp] at hx_mem; exact Finset.notMem_empty _ hx_mem
  by_cases hleaf : ∃ q ∈ K₁, (G.neighborFinset q ∩ K₁).card = 1
  · obtain ⟨q, hqK, hq1⟩ := hleaf
    have hqA : q ∈ A := by
      by_contra hnA
      have hd := hdeg q hqK; rw [if_neg hnA] at hd
      by_cases hqB : q ∈ B
      · rw [if_pos hqB] at hd; omega
      · rw [if_neg hqB] at hd; omega
    have hqB : q ∈ B := by
      by_contra hnB
      have hd := hdeg q hqK; rw [if_neg hnB] at hd
      rw [if_pos hqA] at hd; omega
    have hother_deg : ∀ v ∈ K₁, v ≠ q → (if v ∈ B then 2 else 3) ≤ (G.neighborFinset v ∩ K₁).card := by
      intro v hv hvq
      have hvA : v ∉ A := fun hvA => by
        have hpair : ({q, v} : Finset V) ⊆ A ∩ K₁ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hqA, hqK⟩
          · exact Finset.mem_inter.mpr ⟨hvA, hv⟩
        have hc := Finset.card_le_card hpair
        rw [Finset.card_pair hvq.symm] at hc; omega
      have hd := hdeg v hv; rw [if_neg hvA] at hd
      by_cases hvB : v ∈ B
      · rw [if_pos hvB] at hd ⊢; omega
      · rw [if_neg hvB] at hd ⊢; omega
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hq1
    have hr_in : r ∈ G.neighborFinset q ∩ K₁ := hr_eq ▸ Finset.mem_singleton_self r
    have hqr : G.Adj q r := (G.mem_neighborFinset q r).mp (Finset.mem_inter.mp hr_in).1
    have hrK : r ∈ K₁ := (Finset.mem_inter.mp hr_in).2
    have hqr_ne : q ≠ r := hqr.ne
    let R := (K₁.erase q).erase r
    have hR3 : R.card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqr_ne.symm, hrK⟩),
          Finset.card_erase_of_mem hqK, hK5]
    have hR_not_q : ∀ v ∈ R, ¬ G.Adj q v := fun v hv hvq => by
      have hv1 := Finset.mem_erase.mp hv
      have hvK := (Finset.mem_erase.mp hv1.2).2
      have hvin : v ∈ G.neighborFinset q ∩ K₁ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q v).mpr hvq, hvK⟩
      rw [hr_eq, Finset.mem_singleton] at hvin
      exact hv1.1 hvin
    have hR_deg : ∀ v ∈ R, 2 ≤ (G.neighborFinset v ∩ insert r R).card := fun v hv => by
      have hvK : v ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
      have hvq : v ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      have h1 := hother_deg v hvK hvq
      have hsub : G.neighborFinset v ∩ K₁ ⊆ G.neighborFinset v ∩ insert r R := fun w hw => by
        obtain ⟨hvw, hwK⟩ := Finset.mem_inter.mp hw
        refine Finset.mem_inter.mpr ⟨hvw, ?_⟩
        by_cases hwr : w = r
        · exact hwr ▸ Finset.mem_insert_self _ _
        · have hwq : w ≠ q := fun h => hR_not_q v hv ((G.mem_neighborFinset v w).mp hvw |> fun a => (h ▸ a).symm)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwr, Finset.mem_erase.mpr ⟨hwq, hwK⟩⟩)
      have hc := Finset.card_le_card hsub
      by_cases hvB : v ∈ B <;> [rw [if_pos hvB] at h1; rw [if_neg hvB] at h1] <;> omega
    have hr_nbr_R : ∃ x ∈ R, G.Adj r x := by
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have hx0K : x0 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx0).2).2
      obtain ⟨p⟩ := hKconn ⟨r, hrK⟩ ⟨x0, hx0K⟩
      have hreach : ∀ {a b : (K₁ : Set V)} (w : (G.induce (K₁ : Set V)).Walk a b),
          a.1 = r ∨ a.1 = q → b.1 ∈ R → ∃ x ∈ R, G.Adj r x := by
        intro a b w
        induction w with
        | nil =>
          intro ha hb
          rcases ha with h | h
          · rw [h] at hb; exact absurd rfl (Finset.mem_erase.mp hb).1
          · rw [h] at hb; exact absurd rfl (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        | @cons a c b hadj _ ih =>
          intro ha hb
          have hac : G.Adj a.1 c.1 := hadj
          by_cases hcR : c.1 ∈ R
          · rcases ha with h | h
            · exact ⟨c.1, hcR, h ▸ hac⟩
            · exfalso; exact hR_not_q c.1 hcR (h ▸ hac)
          · have hcq_or_r : c.1 = r ∨ c.1 = q := by
              by_cases hcq : c.1 = q
              · exact Or.inr hcq
              · left; by_contra hcr
                exact hcR (Finset.mem_erase.mpr ⟨hcr, Finset.mem_erase.mpr ⟨hcq, c.2⟩⟩)
            exact ih hcq_or_r hb
      exact hreach p (Or.inl rfl) hx0
    obtain ⟨x, hxR, hrx⟩ := hr_nbr_R
    have hxK : x ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).2
    have hRx : (R.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxR, hR3]
    obtain ⟨y, z, hyz, hR_eq⟩ := Finset.card_eq_two.mp hRx
    have hyR : y ∈ R := (Finset.mem_erase.mp (by rw [hR_eq]; simp)).2
    have hzR : z ∈ R := (Finset.mem_erase.mp (by rw [hR_eq]; simp)).2
    have hyK : y ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hyR).2).2
    have hzK : z ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).2
    have hxy_ne : x ≠ y := (Finset.mem_erase.mp (by rw [hR_eq]; simp)).1.symm
    have hxz_ne : x ≠ z := (Finset.mem_erase.mp (by rw [hR_eq]; simp)).1.symm
    have hqx_ne : q ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1.symm
    have hqy_ne : q ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hyR).2).1.symm
    have hqz_ne : q ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).1.symm
    have hrx_ne : r ≠ x := (Finset.mem_erase.mp hxR).1.symm
    have hry_ne : r ≠ y := (Finset.mem_erase.mp hyR).1.symm
    have hrz_ne : r ≠ z := (Finset.mem_erase.mp hzR).1.symm
    have hsub_ins : ∀ w ∈ R, G.neighborFinset w ∩ insert r R ⊆ ({r, x, y, z} : Finset V).erase w := fun w _ v hv => by
      have hvw := (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp hv).1
      refine Finset.mem_erase.mpr ⟨hvw.ne.symm, ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hv).2 with rfl | hvR
      · simp
      · by_cases hvx : v = x
        · simp [hvx]
        · have hv' : v ∈ R.erase x := Finset.mem_erase.mpr ⟨hvx, hvR⟩
          rw [hR_eq] at hv'
          rcases Finset.mem_insert.mp hv' with rfl | h'
          · simp
          · rw [Finset.mem_singleton.mp h']; simp
    by_cases hxy : G.Adj x y
    · by_cases hyz_adj : G.Adj y z
      · exact chain5_to_path5 hqK hrK hxK hyK hzK hqr_ne hqx_ne hqy_ne hqz_ne
          hrx_ne hry_ne hrz_ne hxy_ne hxz_ne hyz hqr hrx hxy hyz_adj hqB
      · have hz_deg := hR_deg z hzR
        have hz_sub : G.neighborFinset z ∩ insert r R ⊆ ({r, x} : Finset V) := fun w hw => by
          have hw' := hsub_ins z hzR hw
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
          rcases hw' with ⟨hwz, h1 | h2 | h3 | h4⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · exfalso; exact hyz_adj (h3 ▸ ((G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1).symm)
          · exact absurd h4 hwz
        have hz_eq : G.neighborFinset z ∩ insert r R = {r, x} :=
          Finset.eq_of_subset_of_card_le hz_sub (by rw [Finset.card_pair hrx_ne]; omega)
        have hrz_adj : G.Adj r z :=
          ((G.mem_neighborFinset z r).mp (Finset.mem_inter.mp (hz_eq ▸ Finset.mem_insert_self r _)).1).symm
        have hzx_adj : G.Adj z x :=
          (G.mem_neighborFinset z x).mp (Finset.mem_inter.mp (hz_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x))).1
        exact chain5_to_path5 hqK hrK hzK hxK hyK hqr_ne hqz_ne hqx_ne hqy_ne
          hrz_ne hrx_ne hry_ne hxz_ne.symm hyz.symm hxy_ne hqr hrz_adj hzx_adj hxy hqB
    · by_cases hxz : G.Adj x z
      · by_cases hyz_adj : G.Adj y z
        · exact chain5_to_path5 hqK hrK hxK hzK hyK hqr_ne hqx_ne hqz_ne hqy_ne
            hrx_ne hrz_ne hry_ne hxz_ne hxy_ne hyz.symm hqr hrx hxz hyz_adj.symm hqB
        · have hy_deg := hR_deg y hyR
          have hy_sub : G.neighborFinset y ∩ insert r R ⊆ ({r, x} : Finset V) := fun w hw => by
            have hw' := hsub_ins y hyR hw
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
            rcases hw' with ⟨hwy, h1 | h2 | h3 | h4⟩
            · exact Or.inl h1
            · exact Or.inr h2
            · exact absurd h3 hwy
            · exfalso; exact hyz_adj (h4 ▸ (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp hw).1)
          have hy_eq : G.neighborFinset y ∩ insert r R = {r, x} :=
            Finset.eq_of_subset_of_card_le hy_sub (by rw [Finset.card_pair hrx_ne]; omega)
          have hry_adj : G.Adj r y :=
            ((G.mem_neighborFinset y r).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_self r _)).1).symm
          have hyx_adj : G.Adj y x :=
            (G.mem_neighborFinset y x).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x))).1
          exact chain5_to_path5 hqK hrK hyK hxK hzK hqr_ne hqy_ne hqx_ne hqz_ne
            hry_ne hrx_ne hrz_ne hxy_ne.symm hyz hxz_ne hqr hry_adj hyx_adj hxz hqB
      · exfalso
        have hx_deg := hR_deg x hxR
        have hx_sub : G.neighborFinset x ∩ insert r R ⊆ {r} := fun w hw => by
          have hw' := hsub_ins x hxR hw
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hw' ⊢
          rcases hw' with ⟨hwx, h1 | h2 | h3 | h4⟩
          · exact h1
          · exact absurd h2 hwx
          · exact absurd (h3 ▸ (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1) hxy
          · exact absurd (h4 ▸ (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1) hxz
        have := Finset.card_le_card hx_sub
        rw [Finset.card_singleton] at this; omega
  · push Not at hleaf
    have hmin2 : ∀ v ∈ K₁, 2 ≤ (G.neighborFinset v ∩ K₁).card := fun v hv => by
      have h1 := hKpos v hv; have hne := hleaf v hv; omega
    have hcyc_to_B : ∀ (v0 v1 v2 v3 v4 : V),
        v0 ∈ K₁ → v1 ∈ K₁ → v2 ∈ K₁ → v3 ∈ K₁ → v4 ∈ K₁ →
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 →
        v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v2 ≠ v3 → v2 ≠ v4 → v3 ≠ v4 →
        G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v0 →
        ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
          ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
      intro v0 v1 v2 v3 v4 h0 h1 h2 h3 h4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e01 e12 e23 e34 e40
      obtain ⟨b, hbB⟩ := hBne
      have hbK := hBsub hbB
      have hKeq : K₁ = {v0, v1, v2, v3, v4} := by
        refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
        · rw [card5_card_eq h01 h02 h03 h04 h12 h13 h14 h23 h24 h34, hK5]
      have hb_mem : b ∈ ({v0, v1, v2, v3, v4} : Finset V) := hKeq ▸ hbK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
      rcases hb_mem with rfl | rfl | rfl | rfl | rfl
      · exact chain5_to_path5 h0 h1 h2 h3 h4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e01 e12 e23 e34 hbB
      · exact chain5_to_path5 h1 h2 h3 h4 h0 h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm e12 e23 e34 e40 hbB
      · exact chain5_to_path5 h2 h3 h4 h0 h1 h23 h24 h02.symm h12.symm h34 h03.symm h13.symm h04.symm h14.symm h01 e23 e34 e40 e01 hbB
      · exact chain5_to_path5 h3 h4 h0 h1 h2 h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12 e34 e40 e01 e12 hbB
      · exact chain5_to_path5 h4 h0 h1 h2 h3 h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23 e40 e01 e12 e23 hbB
    by_cases hdeg4 : ∃ a ∈ K₁, (G.neighborFinset a ∩ K₁).card = 4
    · obtain ⟨a, haK, ha4⟩ := hdeg4
      have hRa : (K₁.erase a).card = 4 := by rw [Finset.card_erase_of_mem haK, hK5]
      have ha_univ : ∀ v ∈ K₁, v ≠ a → G.Adj a v := fun v hv hva => by
        have heq : G.neighborFinset a ∩ K₁ = K₁.erase a := by
          refine Finset.eq_of_subset_of_card_le (fun w hw => Finset.mem_erase.mpr
            ⟨((G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1).ne.symm, (Finset.mem_inter.mp hw).2⟩)
            (by rw [ha4, hRa])
        exact (G.mem_neighborFinset a v).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hva, hv⟩)).1
      have hpos4 : ∀ v ∈ K₁.erase a, 1 ≤ (G.neighborFinset v ∩ K₁.erase a).card := fun v hv => by
        have hvK := (Finset.mem_erase.mp hv).2
        have h2 := hmin2 v hvK
        have hsub : G.neighborFinset v ∩ K₁ ⊆ insert a (G.neighborFinset v ∩ K₁.erase a) := fun w hw => by
          obtain ⟨hvw, hwK⟩ := Finset.mem_inter.mp hw
          by_cases hwa : w = a
          · exact hwa ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvw, Finset.mem_erase.mpr ⟨hwa, hwK⟩⟩)
        have hc := Finset.card_le_card hsub
        have hle := Finset.card_insert_le a (G.neighborFinset v ∩ K₁.erase a)
        omega
      obtain ⟨u1, hu1R⟩ := Finset.card_pos.mp (by omega : 0 < (K₁.erase a).card)
      have hpos1 := hpos4 u1 hu1R
      obtain ⟨u2, hu2_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u1 ∩ K₁.erase a).card)
      have hu12 : G.Adj u1 u2 := (G.mem_neighborFinset u1 u2).mp (Finset.mem_inter.mp hu2_in).1
      have hu2R : u2 ∈ K₁.erase a := (Finset.mem_inter.mp hu2_in).2
      have hu1_ne_u2 : u1 ≠ u2 := hu12.ne
      have hrem2 : ((K₁.erase a).erase u1 |>.erase u2).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu1_ne_u2.symm, hu2R⟩),
            Finset.card_erase_of_mem hu1R, hRa]
      obtain ⟨u3, u4, hu34, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      have hu3R : u3 ∈ K₁.erase a := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2).2
      have hu4R : u4 ∈ K₁.erase a := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2).2
      have hu1K := (Finset.mem_erase.mp hu1R).2; have hu1a := (Finset.mem_erase.mp hu1R).1
      have hu2K := (Finset.mem_erase.mp hu2R).2; have hu2a := (Finset.mem_erase.mp hu2R).1
      have hu3K := (Finset.mem_erase.mp hu3R).2; have hu3a := (Finset.mem_erase.mp hu3R).1
      have hu4K := (Finset.mem_erase.mp hu4R).2; have hu4a := (Finset.mem_erase.mp hu4R).1
      have hu13 : u1 ≠ u3 := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2).1.symm
      have hu14 : u1 ≠ u4 := (Finset.mem_erase.mp (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).2).1.symm
      have hu23 : u2 ≠ u3 := (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).1.symm
      have hu24 : u2 ≠ u4 := (Finset.mem_erase.mp (by rw [hrem_eq]; simp)).1.symm
      have hau1 := ha_univ u1 hu1K hu1a
      have hau2 := ha_univ u2 hu2K hu2a
      have hau3 := ha_univ u3 hu3K hu3a
      have hau4 := ha_univ u4 hu4K hu4a
      have hK_eq_a : K₁ = {a, u1, u2, u3, u4} := by
        refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
        · rw [card5_card_eq hu1a.symm hu2a.symm hu3a.symm hu4a.symm hu1_ne_u2 hu13 hu14 hu23 hu24 hu34, hK5]
      have hex4_to_5 : ∀ (p q r s : V),
          p ∈ K₁ → q ∈ K₁ → r ∈ K₁ → s ∈ K₁ →
          p ≠ a → q ≠ a → r ≠ a → s ≠ a →
          p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
          G.Adj p q → G.Adj q r → G.Adj r s →
          ∃ t : Fin 5 → V, Function.Injective t ∧ (∀ i, t i ∈ K₁) ∧ t 0 ∈ B ∧
            ∀ i : Fin 4, G.Adj (t i.castSucc) (t i.succ) := by
        intro p q r s hpK hqK hrK hsK hpa hqa hra hsa hpq_ne hpr hps hqr_ne hqs hrs_ne hpq hqr hrs
        obtain ⟨b, hbB⟩ := hBne
        have hbK := hBsub hbB
        have hKeq : K₁ = {a, p, q, r, s} := by
          refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
          · rw [card5_card_eq hpa.symm hqa.symm hra.symm hsa.symm hpq_ne hpr hps hqr_ne hqs hrs_ne, hK5]
        have hb_mem : b ∈ ({a, p, q, r, s} : Finset V) := hKeq ▸ hbK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with rfl | rfl | rfl | rfl | rfl
        · exact chain5_to_path5 haK hpK hqK hrK hsK hpa.symm hqa.symm hra.symm hsa.symm
            hpq_ne hpr hps hqr_ne hqs hrs_ne (ha_univ p hpK hpa) hpq hqr hrs hbB
        · exact chain5_to_path5 hpK hqK hrK hsK haK hpq_ne hpr hps hpa
            hqr_ne hqs hqa hrs_ne hra hsa hpq hqr hrs (ha_univ s hsK hsa).symm hbB
        · exact chain5_to_path5 hqK hpK haK hrK hsK hpq_ne.symm hqa hqr_ne hqs
            hpa hpr hps hra.symm hsa.symm hrs_ne hpq.symm (ha_univ p hpK hpa).symm (ha_univ r hrK hra) hrs hbB
        · exact chain5_to_path5 hrK hsK haK hqK hpK hrs_ne hra hqr_ne.symm hpr.symm
            hsa hqs.symm hps.symm hqa.symm hpa.symm hpq_ne.symm hrs (ha_univ s hsK hsa).symm (ha_univ q hqK hqa) hpq.symm hbB
        · exact chain5_to_path5 hsK hrK hqK hpK haK hrs_ne.symm hqs.symm hps.symm hsa
            hqr_ne.symm hpr.symm hra hpq_ne.symm hqa hpa hrs.symm hqr.symm hpq.symm (ha_univ p hpK hpa).symm hbB
      by_cases hu34_adj : G.Adj u3 u4
      · by_cases hu23_adj : G.Adj u2 u3
        · exact hex4_to_5 u1 u2 u3 u4 hu1K hu2K hu3K hu4K hu1a hu2a hu3a hu4a
            hu1_ne_u2 hu13 hu14 hu23 hu24 hu34 hu12 hu23_adj hu34_adj
        · by_cases hu24_adj : G.Adj u2 u4
          · exact hex4_to_5 u1 u2 u4 u3 hu1K hu2K hu4K hu3K hu1a hu2a hu4a hu3a
              hu1_ne_u2 hu14 hu13 hu24 hu23 hu34.symm hu12 hu24_adj hu34_adj.symm
          · by_cases hu13_adj : G.Adj u1 u3
            · exact hex4_to_5 u2 u1 u3 u4 hu2K hu1K hu3K hu4K hu2a hu1a hu3a hu4a
                hu1_ne_u2.symm hu23 hu24 hu13 hu14 hu34 hu12.symm hu13_adj hu34_adj
            · by_cases hu14_adj : G.Adj u1 u4
              · exact hex4_to_5 u2 u1 u4 u3 hu2K hu1K hu4K hu3K hu2a hu1a hu4a hu3a
                  hu1_ne_u2.symm hu24 hu23 hu14 hu13 hu34.symm hu12.symm hu14_adj hu34_adj.symm
              · have h2B : ∃ x ∈ ({u1, u2, u3, u4} : Finset V), x ∈ B := by
                  by_contra hnoB; push Not at hnoB
                  have hnoA : ∃ x ∈ ({u1, u2, u3, u4} : Finset V), x ∉ A := by
                    by_contra hallA; push Not at hallA
                    have hsubA : ({u1, u2, u3, u4} : Finset V) ⊆ A ∩ K₁ := fun x hx => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      refine Finset.mem_inter.mpr ⟨hallA x (by simp [hx]), ?_⟩
                      rcases hx with rfl | rfl | rfl | rfl <;> assumption
                    have h4 : ({u1, u2, u3, u4} : Finset V).card = 4 := by
                      rw [Finset.card_insert_of_notMem (by simp [hu1_ne_u2, hu13, hu14]),
                          Finset.card_insert_of_notMem (by simp [hu23, hu24]), Finset.card_pair hu34]
                    have := Finset.card_le_card hsubA; omega
                  obtain ⟨x, hx4, hxA⟩ := hnoA
                  have hxK : x ∈ K₁ := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
                    rcases hx4 with rfl | rfl | rfl | rfl <;> assumption
                  have hd := hdeg x hxK; rw [if_neg hxA, if_neg (hnoB x hx4)] at hd
                  rcases Finset.mem_insert.mp hx4 with h | h
                  · rw [h] at hd
                    have hsub2 : G.neighborFinset u1 ∩ K₁ ⊆ {a, u2} := fun w hw => by
                      obtain ⟨hxw, hwK⟩ := Finset.mem_inter.mp hw
                      have hwx_adj := (G.mem_neighborFinset u1 w).mp hxw
                      rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                      rcases hwK with rfl | rfl | rfl | rfl | rfl
                      · simp
                      · exact absurd hwx_adj (G.loopless.irrefl _)
                      · simp
                      · exact absurd hwx_adj hu13_adj
                      · exact absurd hwx_adj hu14_adj
                    have hc := Finset.card_le_card hsub2; have := Finset.card_insert_le a ({u2} : Finset V); simp at this; omega
                  · rcases Finset.mem_insert.mp h with h | h
                    · rw [h] at hd
                      have hsub2 : G.neighborFinset u2 ∩ K₁ ⊆ {a, u1} := fun w hw => by
                        obtain ⟨hxw, hwK⟩ := Finset.mem_inter.mp hw
                        have hwx_adj := (G.mem_neighborFinset u2 w).mp hxw
                        rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                        rcases hwK with rfl | rfl | rfl | rfl | rfl
                        · simp
                        · simp
                        · exact absurd hwx_adj (G.loopless.irrefl _)
                        · exact absurd hwx_adj hu23_adj
                        · exact absurd hwx_adj hu24_adj
                      have hc := Finset.card_le_card hsub2; have := Finset.card_insert_le a ({u1} : Finset V); simp at this; omega
                    · rcases Finset.mem_insert.mp h with h | h
                      · rw [h] at hd
                        have hsub2 : G.neighborFinset u3 ∩ K₁ ⊆ {a, u4} := fun w hw => by
                          obtain ⟨hxw, hwK⟩ := Finset.mem_inter.mp hw
                          have hwx_adj := (G.mem_neighborFinset u3 w).mp hxw
                          rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                          rcases hwK with rfl | rfl | rfl | rfl | rfl
                          · simp
                          · exact absurd hwx_adj.symm hu13_adj
                          · exact absurd hwx_adj.symm hu23_adj
                          · exact absurd hwx_adj (G.loopless.irrefl _)
                          · simp
                        have hc := Finset.card_le_card hsub2; have := Finset.card_insert_le a ({u4} : Finset V); simp at this; omega
                      · rw [Finset.mem_singleton.mp h] at hd
                        have hsub2 : G.neighborFinset u4 ∩ K₁ ⊆ {a, u3} := fun w hw => by
                          obtain ⟨hxw, hwK⟩ := Finset.mem_inter.mp hw
                          have hwx_adj := (G.mem_neighborFinset u4 w).mp hxw
                          rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                          rcases hwK with rfl | rfl | rfl | rfl | rfl
                          · simp
                          · exact absurd hwx_adj.symm hu14_adj
                          · exact absurd hwx_adj.symm hu24_adj
                          · simp
                          · exact absurd hwx_adj (G.loopless.irrefl _)
                        have hc := Finset.card_le_card hsub2; have := Finset.card_insert_le a ({u3} : Finset V); simp at this; omega
                obtain ⟨x, hx4, hxB⟩ := h2B
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
                rcases hx4 with rfl | rfl | rfl | rfl
                · exact chain5_to_path5 hu1K hu2K haK hu3K hu4K hu1_ne_u2 hu1a hu13 hu14 hu2a hu23 hu24 hu3a.symm hu4a.symm hu34
                    hu12 hau2.symm hau3 hu34_adj hxB
                · exact chain5_to_path5 hu2K hu1K haK hu3K hu4K hu1_ne_u2.symm hu2a hu23 hu24 hu1a hu13 hu14 hu3a.symm hu4a.symm hu34
                    hu12.symm hau1.symm hau3 hu34_adj hxB
                · exact chain5_to_path5 hu3K hu4K haK hu1K hu2K hu34 hu3a hu13.symm hu23.symm hu4a hu14.symm hu24.symm hu1a.symm hu2a.symm hu1_ne_u2
                    hu34_adj hau4.symm hau1 hu12 hxB
                · exact chain5_to_path5 hu4K hu3K haK hu1K hu2K hu34.symm hu4a hu14.symm hu24.symm hu3a hu13.symm hu23.symm hu1a.symm hu2a.symm hu1_ne_u2
                    hu34_adj.symm hau3.symm hau1 hu12 hxB
      · have hRK_er : K₁.erase a = {u1, u2, u3, u4} := by
          refine Finset.eq_of_subset_of_card_le (fun z hz => by
            by_cases hz1 : z = u1; simp [hz1]
            by_cases hz2 : z = u2; simp [hz2]
            have hz_rem : z ∈ (((K₁.erase a).erase u1).erase u2) :=
              Finset.mem_erase.mpr ⟨hz2, Finset.mem_erase.mpr ⟨hz1, hz⟩⟩
            rw [hrem_eq] at hz_rem; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_rem; simp [hz_rem])
            (by rw [Finset.card_insert_of_notMem (by simp [hu1_ne_u2, hu13, hu14]),
                    Finset.card_insert_of_notMem (by simp [hu23, hu24]), Finset.card_pair hu34, hRa])
        have hu3_hit : G.Adj u3 u1 ∨ G.Adj u3 u2 := by
          have hpos3 := hpos4 u3 hu3R
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u3 ∩ K₁.erase a).card)
          have h3w := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
          have hwR := (Finset.mem_inter.mp hw).2
          rw [hRK_er] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl | rfl
          · exact Or.inl h3w
          · exact Or.inr h3w
          · exact absurd h3w (G.loopless.irrefl _)
          · exact absurd h3w hu34_adj
        have hu4_hit : G.Adj u4 u1 ∨ G.Adj u4 u2 := by
          have hpos4' := hpos4 u4 hu4R
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u4 ∩ K₁.erase a).card)
          have h4w := (G.mem_neighborFinset u4 w).mp (Finset.mem_inter.mp hw).1
          have hwR := (Finset.mem_inter.mp hw).2
          rw [hRK_er] at hwR; simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl | rfl
          · exact Or.inl h4w
          · exact Or.inr h4w
          · exact absurd h4w.symm hu34_adj
          · exact absurd h4w (G.loopless.irrefl _)
        rcases hu3_hit with h31 | h32 <;> rcases hu4_hit with h41 | h42
        · by_cases hu3B : u3 ∈ B
          · exact chain5_to_path5 hu3K hu1K hu2K haK hu4K hu13.symm hu23.symm hu3a hu34
              hu1_ne_u2 hu1a hu14 hu2a hu24 hu4a.symm h31 hu12 hau2.symm hau4 hu3B
          · by_cases hu4B : u4 ∈ B
            · exact chain5_to_path5 hu4K hu1K hu2K haK hu3K hu14.symm hu24.symm hu4a hu34.symm
                hu1_ne_u2 hu1a hu13 hu2a hu23 hu3a.symm h41 hu12 hau2.symm hau3 hu4B
            · have hhit2 : G.Adj u3 u2 ∨ G.Adj u4 u2 := by
                by_contra hno2; push Not at hno2
                have hnoA : u3 ∉ A ∨ u4 ∉ A := by
                  by_contra hboth; push Not at hboth
                  have hsub : ({u3, u4} : Finset V) ⊆ A ∩ K₁ := fun x hx => by
                    rcases Finset.mem_insert.mp hx with rfl | h'
                    · exact Finset.mem_inter.mpr ⟨hboth.1, hu3K⟩
                    · rw [Finset.mem_singleton.mp h']; exact Finset.mem_inter.mpr ⟨hboth.2, hu4K⟩
                  have := Finset.card_le_card hsub; rw [Finset.card_pair hu34] at this; omega
                rcases hnoA with hu3A | hu4A
                · have hd := hdeg u3 hu3K; rw [if_neg hu3A, if_neg hu3B] at hd
                  have hsub : G.neighborFinset u3 ∩ K₁ ⊆ {a, u1} := fun w hw => by
                    have hxw := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
                    have hwK := (Finset.mem_inter.mp hw).2
                    rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl
                    · simp
                    · simp
                    · exact absurd hxw hno2.1
                    · exact absurd hxw (G.loopless.irrefl _)
                    · exact absurd hxw hu34_adj
                  have hc := Finset.card_le_card hsub; have := Finset.card_insert_le a ({u1} : Finset V); simp at this; omega
                · have hd := hdeg u4 hu4K; rw [if_neg hu4A, if_neg hu4B] at hd
                  have hsub : G.neighborFinset u4 ∩ K₁ ⊆ {a, u1} := fun w hw => by
                    have hxw := (G.mem_neighborFinset u4 w).mp (Finset.mem_inter.mp hw).1
                    have hwK := (Finset.mem_inter.mp hw).2
                    rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl
                    · simp
                    · simp
                    · exact absurd hxw hno2.2
                    · exact absurd hxw.symm hu34_adj
                    · exact absurd hxw (G.loopless.irrefl _)
                  have hc := Finset.card_le_card hsub; have := Finset.card_insert_le a ({u1} : Finset V); simp at this; omega
              rcases hhit2 with h32 | h42
              · exact hex4_to_5 u4 u1 u2 u3 hu4K hu1K hu2K hu3K hu4a hu1a hu2a hu3a
                  hu14.symm hu24.symm hu34.symm hu1_ne_u2 hu13 hu23 h41 hu12 h32.symm
              · exact hex4_to_5 u3 u1 u2 u4 hu3K hu1K hu2K hu4K hu3a hu1a hu2a hu4a
                  hu13.symm hu23.symm hu34 hu1_ne_u2 hu14 hu24 h31 hu12 h42.symm
        · exact hex4_to_5 u3 u1 u2 u4 hu3K hu1K hu2K hu4K hu3a hu1a hu2a hu4a
            hu13.symm hu23.symm hu34 hu1_ne_u2 hu14 hu24 h31 hu12 h42.symm
        · exact hex4_to_5 u4 u1 u2 u3 hu4K hu1K hu2K hu3K hu4a hu1a hu2a hu3a
            hu14.symm hu24.symm hu34.symm hu1_ne_u2 hu13 hu23 h41 hu12 h32.symm
        · by_cases hu3B : u3 ∈ B
          · exact chain5_to_path5 hu3K hu2K hu1K haK hu4K hu23.symm hu13.symm hu3a hu34
              hu1_ne_u2.symm hu2a hu24 hu1a hu14 hu4a.symm h32 hu12.symm hau1.symm hau4 hu3B
          · by_cases hu4B : u4 ∈ B
            · exact chain5_to_path5 hu4K hu2K hu1K haK hu3K hu24.symm hu14.symm hu4a hu34.symm
                hu1_ne_u2.symm hu2a hu23 hu1a hu13 hu3a.symm h42 hu12.symm hau1.symm hau3 hu4B
            · have hhit1 : G.Adj u3 u1 ∨ G.Adj u4 u1 := by
                by_contra hno1; push Not at hno1
                have hnoA : u3 ∉ A ∨ u4 ∉ A := by
                  by_contra hboth; push Not at hboth
                  have hsub : ({u3, u4} : Finset V) ⊆ A ∩ K₁ := fun x hx => by
                    rcases Finset.mem_insert.mp hx with rfl | h'
                    · exact Finset.mem_inter.mpr ⟨hboth.1, hu3K⟩
                    · rw [Finset.mem_singleton.mp h']; exact Finset.mem_inter.mpr ⟨hboth.2, hu4K⟩
                  have := Finset.card_le_card hsub; rw [Finset.card_pair hu34] at this; omega
                rcases hnoA with hu3A | hu4A
                · have hd := hdeg u3 hu3K; rw [if_neg hu3A, if_neg hu3B] at hd
                  have hsub : G.neighborFinset u3 ∩ K₁ ⊆ {a, u2} := fun w hw => by
                    have hxw := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
                    have hwK := (Finset.mem_inter.mp hw).2
                    rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl
                    · simp
                    · exact absurd hxw hno1.1
                    · simp
                    · exact absurd hxw (G.loopless.irrefl _)
                    · exact absurd hxw hu34_adj
                  have hc := Finset.card_le_card hsub; have := Finset.card_insert_le a ({u2} : Finset V); simp at this; omega
                · have hd := hdeg u4 hu4K; rw [if_neg hu4A, if_neg hu4B] at hd
                  have hsub : G.neighborFinset u4 ∩ K₁ ⊆ {a, u2} := fun w hw => by
                    have hxw := (G.mem_neighborFinset u4 w).mp (Finset.mem_inter.mp hw).1
                    have hwK := (Finset.mem_inter.mp hw).2
                    rw [hK_eq_a] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl
                    · simp
                    · exact absurd hxw hno1.2
                    · simp
                    · exact absurd hxw.symm hu34_adj
                    · exact absurd hxw (G.loopless.irrefl _)
                  have hc := Finset.card_le_card hsub; have := Finset.card_insert_le a ({u2} : Finset V); simp at this; omega
              rcases hhit1 with h31 | h41
              · exact hex4_to_5 u4 u2 u1 u3 hu4K hu2K hu1K hu3K hu4a hu2a hu1a hu3a
                  hu24.symm hu14.symm hu34.symm hu1_ne_u2.symm hu23 hu13 h42 hu12.symm h31.symm
              · exact hex4_to_5 u3 u2 u1 u4 hu3K hu2K hu1K hu4K hu3a hu2a hu1a hu4a
                  hu23.symm hu13.symm hu34 hu1_ne_u2.symm hu24 hu14 h32 hu12.symm h41.symm
    · push Not at hdeg4
      have hle3 : ∀ v ∈ K₁, (G.neighborFinset v ∩ K₁).card ≤ 3 := fun v hv => by
        have hlt := hdeg4 v hv
        have hsub : G.neighborFinset v ∩ K₁ ⊆ K₁.erase v := fun w hw =>
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm,
            (Finset.mem_inter.mp hw).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv, hK5] at hc; omega
      have hdeg2 : ∃ x ∈ K₁, (G.neighborFinset x ∩ K₁).card = 2 := by
        by_contra hno2; push Not at hno2
        have h3all : ∀ v ∈ K₁, (G.neighborFinset v ∩ K₁).card = 3 := fun v hv => by
          have := hmin2 v hv; have := hle3 v hv; have := hno2 v hv; omega
        have hsum : ∑ v ∈ K₁, (G.neighborFinset v ∩ K₁).card = 15 := by
          rw [Finset.sum_congr rfl fun v hv => h3all v hv, Finset.sum_const, hK5]; norm_num
        have heven : Even (∑ v ∈ K₁, (G.neighborFinset v ∩ K₁).card) := by
          have h := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (K₁ : Set V))
          have hsum_eq : ∑ v ∈ K₁, (G.neighborFinset v ∩ K₁).card =
              ∑ v : (K₁ : Set V), (G.induce (K₁ : Set V)).degree v := by
            rw [← Finset.sum_coe_sort K₁]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← (G.induce (K₁ : Set V)).card_neighborFinset_eq_degree]
            have heq : ((G.induce (K₁ : Set V)).neighborFinset v).image Subtype.val =
                G.neighborFinset v.1 ∩ K₁ := by
              ext w; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_inter,
                SimpleGraph.induce_adj]
              exact ⟨fun ⟨a, hadj, ha⟩ => ⟨ha ▸ hadj, ha ▸ a.2⟩, fun ⟨hadj, hw⟩ => ⟨⟨w, hw⟩, hadj, rfl⟩⟩
            rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
          rw [hsum_eq, h]; exact ⟨_, two_mul _⟩
        rw [hsum] at heven; exact (by decide : ¬ Even 15) heven
      obtain ⟨x, hxK, hx2⟩ := hdeg2
      obtain ⟨u, v, huv, hNx_eq⟩ := Finset.card_eq_two.mp hx2
      have huK : u ∈ K₁ := (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_self u _)).2
      have hvK : v ∈ K₁ := (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
      have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_self u _)).1
      have hxv : G.Adj x v := (G.mem_neighborFinset x v).mp (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
      have hux_ne : u ≠ x := hxu.ne.symm
      have hvx_ne : v ≠ x := hxv.ne.symm
      have hrem2 : (((K₁.erase x).erase u).erase v).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_erase.mpr ⟨hvx_ne, hvK⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hux_ne, huK⟩),
            Finset.card_erase_of_mem hxK, hK5]
      obtain ⟨y, w, hyw, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      have hy_rem : y ∈ ((K₁.erase x).erase u).erase v := by rw [hrem_eq]; simp
      have hw_rem : w ∈ ((K₁.erase x).erase u).erase v := by rw [hrem_eq]; simp
      have hy_mem := Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy_rem).2).2
      have hw_mem := Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).2
      have hyK : y ∈ K₁ := hy_mem.2; have hyx : y ≠ x := hy_mem.1
      have hwK : w ∈ K₁ := hw_mem.2; have hwx : w ≠ x := hw_mem.1
      have hyu : y ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_rem).2).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).1
      have hyv : y ≠ v := (Finset.mem_erase.mp hy_rem).1
      have hwv : w ≠ v := (Finset.mem_erase.mp hw_rem).1
      have hK_eq : K₁ = {x, u, v, y, w} := by
        refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · by_cases hzx : z = x; simp [hzx]
          by_cases hzu : z = u; simp [hzu]
          by_cases hzv : z = v; simp [hzv]
          have hz' : z ∈ ((K₁.erase x).erase u).erase v := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩⟩
          rw [hrem_eq] at hz'; simp only [Finset.mem_insert, Finset.mem_singleton] at hz'; simp [hz']
        · rw [card5_card_eq hux_ne.symm hvx_ne.symm hyx.symm hwx.symm huv hyu.symm hwu.symm hyv.symm hwv.symm hyw, hK5]
      have hnyx : ¬ G.Adj x y := fun h => by
        have hy_in : y ∈ G.neighborFinset x ∩ K₁ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr h, hyK⟩
        rw [hNx_eq] at hy_in; rcases Finset.mem_insert.mp hy_in with rfl | h'
        · exact hyu rfl
        · exact hyv (Finset.mem_singleton.mp h')
      have hnwx : ¬ G.Adj x w := fun h => by
        have hw_in : w ∈ G.neighborFinset x ∩ K₁ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr h, hwK⟩
        rw [hNx_eq] at hw_in; rcases Finset.mem_insert.mp hw_in with rfl | h'
        · exact hwu rfl
        · exact hwv (Finset.mem_singleton.mp h')
      have hy_sub : G.neighborFinset y ∩ K₁ ⊆ {u, v, w} := fun z hz => by
        obtain ⟨hyz, hzK⟩ := Finset.mem_inter.mp hz
        have hadj := (G.mem_neighborFinset y z).mp hyz
        rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
        rcases hzK with rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj.symm hnyx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inr (Or.inr rfl)
      have hw_sub : G.neighborFinset w ∩ K₁ ⊆ {u, v, y} := fun z hz => by
        obtain ⟨hwz, hzK⟩ := Finset.mem_inter.mp hz
        have hadj := (G.mem_neighborFinset w z).mp hwz
        rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
        rcases hzK with rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj.symm hnwx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj (G.loopless.irrefl _)
      by_cases hyw_adj : G.Adj y w
      · by_cases hyu_adj : G.Adj y u
        · by_cases hwv_adj : G.Adj w v
          · exact hcyc_to_B x u y w v hxK huK hyK hwK hvK hux_ne.symm hyx.symm hwx.symm hvx_ne.symm
              hyu.symm hwu.symm huv hyw hyv hwv hxu hyu_adj.symm hyw_adj hwv_adj hxv.symm
          · by_cases hyv_adj : G.Adj y v
            · by_cases hwu_adj : G.Adj w u
              · exact hcyc_to_B x v y w u hxK hvK hyK hwK huK hvx_ne.symm hyx.symm hwx.symm hux_ne.symm
                  hyv.symm hwv.symm huv.symm hyw hyu hwu hxv hyv_adj.symm hyw_adj hwu_adj hxu.symm
              · exfalso
                have hs : G.neighborFinset w ∩ K₁ ⊆ {y} := fun t ht => by
                  rcases Finset.mem_insert.mp (hw_sub ht) with h | ht'
                  · exact absurd (h ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwu_adj
                  · rcases Finset.mem_insert.mp ht' with h | ht''
                    · exact absurd (h ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                    · exact ht''
                have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton y)
                have := hmin2 w hwK; omega
            · have hv_sub : G.neighborFinset v ∩ K₁ ⊆ {x, u} := fun z hz => by
                obtain ⟨hvz, hzK⟩ := Finset.mem_inter.mp hz
                have hadj := (G.mem_neighborFinset v z).mp hvz
                rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
                rcases hzK with rfl | rfl | rfl | h | h
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hadj (G.loopless.irrefl _)
                · exact absurd (h ▸ hadj.symm) hyv_adj
                · exact absurd (h ▸ hadj.symm) hwv_adj
              have hv2 := hmin2 v hvK
              have hv_eq : G.neighborFinset v ∩ K₁ = {x, u} :=
                Finset.eq_of_subset_of_card_le hv_sub (by rw [Finset.card_pair hux_ne.symm]; omega)
              have hvu_adj : G.Adj v u :=
                (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp (hv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))).1
              have h4B : ∃ z ∈ ({x, v, y, w} : Finset V), z ∈ B := by
                by_contra hnoB; push Not at hnoB
                have hnoA : ∃ z ∈ ({x, v, y, w} : Finset V), z ∉ A := by
                  by_contra hallA; push Not at hallA
                  have hsub : ({x, v, y, w} : Finset V) ⊆ A ∩ K₁ := fun z hz => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    refine Finset.mem_inter.mpr ⟨hallA z (by simp [hz]), ?_⟩
                    rcases hz with rfl | rfl | rfl | rfl <;> assumption
                  have h4 : ({x, v, y, w} : Finset V).card = 4 := by
                    rw [Finset.card_insert_of_notMem (by simp [hvx_ne.symm, hyx.symm, hwx.symm]),
                        Finset.card_insert_of_notMem (by simp [hyv.symm, hwv.symm]), Finset.card_pair hyw]
                  have := Finset.card_le_card hsub; omega
                obtain ⟨z, hz4, hzA⟩ := hnoA
                have hzK : z ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz4; rcases hz4 with rfl | rfl | rfl | rfl <;> assumption
                have hd := hdeg z hzK; rw [if_neg hzA, if_neg (hnoB z hz4)] at hd
                rcases Finset.mem_insert.mp hz4 with h | h
                · rw [h] at hd; omega
                · rcases Finset.mem_insert.mp h with h | h
                  · rw [h] at hd; have hc := Finset.card_le_card hv_sub; have := Finset.card_insert_le x ({u} : Finset V); simp at this; omega
                  · rcases Finset.mem_insert.mp h with h | h
                    · rw [h] at hd
                      have hy_sub2 : G.neighborFinset y ∩ K₁ ⊆ {u, w} := fun t ht => by
                        rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
                        · simp [h1]
                        · rcases Finset.mem_insert.mp ht' with h1 | ht''
                          · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyv_adj
                          · simp [Finset.mem_singleton.mp ht'']
                      have hc := Finset.card_le_card hy_sub2; have := Finset.card_insert_le u ({w} : Finset V); simp at this; omega
                    · rw [Finset.mem_singleton.mp h] at hd
                      have hw_sub2 : G.neighborFinset w ∩ K₁ ⊆ {u, y} := fun t ht => by
                        rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                        · simp [h1]
                        · rcases Finset.mem_insert.mp ht' with h1 | ht''
                          · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                          · simp [Finset.mem_singleton.mp ht'']
                      have hc := Finset.card_le_card hw_sub2; have := Finset.card_insert_le u ({y} : Finset V); simp at this; omega
              obtain ⟨z, hz4, hzB⟩ := h4B
              rcases Finset.mem_insert.mp hz4 with rfl | h
              · exact chain5_to_path5 hxK hvK huK hyK hwK hvx_ne.symm hux_ne.symm hyx.symm hwx.symm huv.symm hyv.symm hwv.symm hyu.symm hwu.symm hyw
                  hxv hvu_adj hyu_adj.symm hyw_adj hzB
              · rcases Finset.mem_insert.mp h with rfl | h
                · exact chain5_to_path5 hvK hxK huK hyK hwK hvx_ne huv.symm hyv.symm hwv.symm hux_ne.symm hyx.symm hwx.symm hyu.symm hwu.symm hyw
                    hxv.symm hxu hyu_adj.symm hyw_adj hzB
                · have hwu_adj : G.Adj w u := by
                    by_contra hno_wu
                    have hs : G.neighborFinset w ∩ K₁ ⊆ {y} := fun t ht => by
                      rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                      · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hno_wu
                      · rcases Finset.mem_insert.mp ht' with h1 | ht''
                        · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                        · exact ht''
                    have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton y)
                    have := hmin2 w hwK; omega
                  rcases Finset.mem_insert.mp h with rfl | h
                  · exact chain5_to_path5 hyK hwK huK hvK hxK hyw hyu hyv hyx hwu hwv hwx huv hux_ne hvx_ne
                      hyw_adj hwu_adj hvu_adj.symm hxv.symm hzB
                  · rw [Finset.mem_singleton.mp h] at hzB
                    exact chain5_to_path5 hwK hyK huK hvK hxK hyw.symm hwu hwv hwx hyu hyv hyx huv hux_ne hvx_ne
                      hyw_adj.symm hyu_adj hvu_adj.symm hxv.symm hzB
        · by_cases hyv_adj : G.Adj y v
          · by_cases hwu_adj : G.Adj w u
            · exact hcyc_to_B x v y w u hxK hvK hyK hwK huK hvx_ne.symm hyx.symm hwx.symm hux_ne.symm
                hyv.symm hwv.symm huv.symm hyw hyu hwu hxv hyv_adj.symm hyw_adj hwu_adj hxu.symm
            · by_cases hwv_adj : G.Adj w v
              · have hu_sub : G.neighborFinset u ∩ K₁ ⊆ {x, v} := fun z hz => by
                  obtain ⟨huz, hzK⟩ := Finset.mem_inter.mp hz
                  have hadj := (G.mem_neighborFinset u z).mp huz
                  rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
                  rcases hzK with rfl | rfl | rfl | h | h
                  · exact Or.inl rfl
                  · exact absurd hadj (G.loopless.irrefl _)
                  · exact Or.inr rfl
                  · exact absurd (h ▸ hadj.symm) hyu_adj
                  · exact absurd (h ▸ hadj.symm) hwu_adj
                have hu2 := hmin2 u huK
                have hu_eq : G.neighborFinset u ∩ K₁ = {x, v} :=
                  Finset.eq_of_subset_of_card_le hu_sub (by rw [Finset.card_pair hvx_ne.symm]; omega)
                have huv_adj : G.Adj u v :=
                  (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
                have h4B : ∃ z ∈ ({x, u, y, w} : Finset V), z ∈ B := by
                  by_contra hnoB; push Not at hnoB
                  have hnoA : ∃ z ∈ ({x, u, y, w} : Finset V), z ∉ A := by
                    by_contra hallA; push Not at hallA
                    have hsub : ({x, u, y, w} : Finset V) ⊆ A ∩ K₁ := fun z hz => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      refine Finset.mem_inter.mpr ⟨hallA z (by simp [hz]), ?_⟩
                      rcases hz with rfl | rfl | rfl | rfl <;> assumption
                    have h4 : ({x, u, y, w} : Finset V).card = 4 := by
                      rw [Finset.card_insert_of_notMem (by simp [hux_ne.symm, hyx.symm, hwx.symm]),
                          Finset.card_insert_of_notMem (by simp [hyu.symm, hwu.symm]), Finset.card_pair hyw]
                    have := Finset.card_le_card hsub; omega
                  obtain ⟨z, hz4, hzA⟩ := hnoA
                  have hzK : z ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz4; rcases hz4 with rfl | rfl | rfl | rfl <;> assumption
                  have hd := hdeg z hzK; rw [if_neg hzA, if_neg (hnoB z hz4)] at hd
                  rcases Finset.mem_insert.mp hz4 with h | h
                  · rw [h] at hd; omega
                  · rcases Finset.mem_insert.mp h with h | h
                    · rw [h] at hd; have hc := Finset.card_le_card hu_sub; have := Finset.card_insert_le x ({v} : Finset V); simp at this; omega
                    · rcases Finset.mem_insert.mp h with h | h
                      · rw [h] at hd
                        have hy_sub2 : G.neighborFinset y ∩ K₁ ⊆ {v, w} := fun t ht => by
                          rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
                          · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyu_adj
                          · exact ht'
                        have hc := Finset.card_le_card hy_sub2; have := Finset.card_insert_le v ({w} : Finset V); simp at this; omega
                      · rw [Finset.mem_singleton.mp h] at hd
                        have hw_sub2 : G.neighborFinset w ∩ K₁ ⊆ {v, y} := fun t ht => by
                          rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                          · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwu_adj
                          · exact ht'
                        have hc := Finset.card_le_card hw_sub2; have := Finset.card_insert_le v ({y} : Finset V); simp at this; omega
                obtain ⟨z, hz4, hzB⟩ := h4B
                rcases Finset.mem_insert.mp hz4 with rfl | h
                · exact chain5_to_path5 hxK huK hvK hyK hwK hux_ne.symm hvx_ne.symm hyx.symm hwx.symm huv hyu.symm hwu.symm hyv.symm hwv.symm hyw
                    hxu huv_adj hyv_adj.symm hyw_adj hzB
                · rcases Finset.mem_insert.mp h with rfl | h
                  · exact chain5_to_path5 huK hxK hvK hyK hwK hux_ne huv hyu.symm hwu.symm hvx_ne.symm hyx.symm hwx.symm hyv.symm hwv.symm hyw
                      hxu.symm hxv hyv_adj.symm hyw_adj hzB
                  · rcases Finset.mem_insert.mp h with rfl | h
                    · exact chain5_to_path5 hyK hwK hvK huK hxK hyw hyv hyu hyx hwv hwu hwx huv.symm hvx_ne hux_ne
                        hyw_adj hwv_adj huv_adj.symm hxu.symm hzB
                    · rw [Finset.mem_singleton.mp h] at hzB
                      exact chain5_to_path5 hwK hyK hvK huK hxK hyw.symm hwv hwu hwx hyv hyu hyx huv.symm hvx_ne hux_ne
                        hyw_adj.symm hyv_adj huv_adj.symm hxu.symm hzB
              · exfalso
                have hs : G.neighborFinset w ∩ K₁ ⊆ {y} := fun t ht => by
                  rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                  · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwu_adj
                  · rcases Finset.mem_insert.mp ht' with h1 | ht''
                    · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                    · exact ht''
                have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton y)
                have := hmin2 w hwK; omega
          · exfalso
            have hs : G.neighborFinset y ∩ K₁ ⊆ {w} := fun t ht => by
              rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
              · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyu_adj
              · rcases Finset.mem_insert.mp ht' with h1 | ht''
                · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyv_adj
                · exact ht''
            have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton w)
            have := hmin2 y hyK; omega
      · have hy_sub2 : G.neighborFinset y ∩ K₁ ⊆ {u, v} := fun t ht => by
          rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
          · simp [h1]
          · rcases Finset.mem_insert.mp ht' with h1 | ht''
            · simp [h1]
            · exact absurd ((Finset.mem_singleton.mp ht'') ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyw_adj
        have hw_sub2 : G.neighborFinset w ∩ K₁ ⊆ {u, v} := fun t ht => by
          rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
          · simp [h1]
          · rcases Finset.mem_insert.mp ht' with h1 | ht''
            · simp [h1]
            · exact absurd ((Finset.mem_singleton.mp ht'') ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) (fun h => hyw_adj h.symm)
        have hy2 := hmin2 y hyK; have hw2 := hmin2 w hwK
        have hy_eq : G.neighborFinset y ∩ K₁ = {u, v} := Finset.eq_of_subset_of_card_le hy_sub2 (by rw [Finset.card_pair huv]; omega)
        have hw_eq : G.neighborFinset w ∩ K₁ = {u, v} := Finset.eq_of_subset_of_card_le hw_sub2 (by rw [Finset.card_pair huv]; omega)
        have hyu_adj : G.Adj y u := (G.mem_neighborFinset y u).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_self u _)).1
        have hyv_adj : G.Adj y v := (G.mem_neighborFinset y v).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
        have hwu_adj : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_self u _)).1
        have hwv_adj : G.Adj w v := (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
        have h3B : ∃ z ∈ ({x, y, w} : Finset V), z ∈ B := by
          by_contra hnoB; push Not at hnoB
          have hnoA : ∃ z ∈ ({x, y, w} : Finset V), z ∉ A := by
            by_contra hallA; push Not at hallA
            have hsub : ({x, y, w} : Finset V) ⊆ A ∩ K₁ := fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              refine Finset.mem_inter.mpr ⟨hallA z (by simp [hz]), ?_⟩
              rcases hz with rfl | rfl | rfl <;> assumption
            have h3 : ({x, y, w} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hwx.symm]), Finset.card_pair hyw]
            have := Finset.card_le_card hsub; omega
          obtain ⟨z, hz3, hzA⟩ := hnoA
          have hzK : z ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz3; rcases hz3 with rfl | rfl | rfl <;> assumption
          have hd := hdeg z hzK; rw [if_neg hzA, if_neg (hnoB z hz3)] at hd
          rcases Finset.mem_insert.mp hz3 with h | h
          · rw [h] at hd; omega
          · rcases Finset.mem_insert.mp h with h | h
            · rw [h] at hd; have hc := Finset.card_le_card hy_sub2; have := Finset.card_insert_le u ({v} : Finset V); simp at this; omega
            · rw [Finset.mem_singleton.mp h] at hd; have hc := Finset.card_le_card hw_sub2; have := Finset.card_insert_le u ({v} : Finset V); simp at this; omega
        obtain ⟨z, hz3, hzB⟩ := h3B
        rcases Finset.mem_insert.mp hz3 with rfl | h
        · exact chain5_to_path5 hxK huK hyK hvK hwK hux_ne.symm hyx.symm hvx_ne.symm hwx.symm hyu.symm huv hwu.symm hyv hyw hwv.symm
            hxu hyu_adj.symm hyv_adj hwv_adj.symm hzB
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact chain5_to_path5 hyK huK hxK hvK hwK hyu hyx hyv hyw hux_ne huv hwu.symm hvx_ne.symm hwx.symm hwv.symm
              hyu_adj hxu.symm hxv hwv_adj.symm hzB
          · rw [Finset.mem_singleton.mp h] at hzB
            exact chain5_to_path5 hwK huK hxK hvK hyK hwu hwx hwv hyw.symm hux_ne huv hyu.symm hvx_ne.symm hyx.symm hyv.symm
              hwu_adj hxu.symm hxv hyv_adj.symm hzB

private lemma chain5_AB {G : SimpleGraph V} {K₁ A : Finset V} {b : V}
    {v0 v1 v2 v3 v4 : V}
    (h0 : v0 ∈ K₁) (h1 : v1 ∈ K₁) (h2 : v2 ∈ K₁) (h3 : v3 ∈ K₁) (h4 : v4 ∈ K₁)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (hv0A : v0 ∈ A) (hv4b : v4 = b) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧
      p 0 ∈ A ∧ p 4 = b ∧ ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  let p : Fin 5 → V := ![v0, v1, v2, v3, v4]
  refine ⟨p, fun x y hxy => ?_, fun i => by fin_cases i <;> assumption, hv0A, hv4b,
    fun i => by fin_cases i <;> simpa [p]⟩
  fin_cases x <;> fin_cases y <;> dsimp [p] at hxy
  all_goals first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

lemma comp5_ham_AB {G : SimpleGraph V} [DecidableRel G.Adj]
    (K₁ A : Finset V) (b : V) (hK5 : K₁.card = 5)
    (hKconn : (G.induce (K₁ : Set V)).Connected)
    (hAsub : A ⊆ K₁) (hA2 : A.card = 2) (hbK : b ∈ K₁)
    (hb_ok : b ∉ A ∨ 2 ≤ (G.neighborFinset b ∩ K₁).card)
    (hdeg : ∀ v ∈ K₁, 3 ≤ (G.neighborFinset v ∩ K₁).card +
      (if v ∈ A then 1 else 0) + (if v = b then 1 else 0)) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧
      p 0 ∈ A ∧ p 4 = b ∧ ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  have hKpos : ∀ v ∈ K₁, 1 ≤ (G.neighborFinset v ∩ K₁).card := fun v hv => by
    by_contra h0
    have hemp : G.neighborFinset v ∩ K₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨w, hw, hvw⟩ := Finset.exists_mem_ne (by omega : 1 < K₁.card) v
    exact (hKconn.preconnected ⟨v, hv⟩ ⟨w, hw⟩).elim fun p => by
      cases p with
      | nil => exact hvw rfl
      | @cons _ x _ hadj _ =>
        exact Finset.notMem_empty x.1 (hemp ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x.1).mpr hadj, x.2⟩)
  by_cases hb1 : b ∉ A ∧ (G.neighborFinset b ∩ K₁).card = 1
  · obtain ⟨hbA, hbc1⟩ := hb1
    obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hbc1
    have hw0_in : w0 ∈ G.neighborFinset b ∩ K₁ := hw0_eq ▸ Finset.mem_singleton_self w0
    have hbw0 : G.Adj b w0 := (G.mem_neighborFinset b w0).mp (Finset.mem_inter.mp hw0_in).1
    have hw0K : w0 ∈ K₁ := (Finset.mem_inter.mp hw0_in).2
    have hbw0_ne : b ≠ w0 := hbw0.ne
    let K' := K₁.erase b
    have hK'4 : K'.card = 4 := by rw [Finset.card_erase_of_mem hbK, hK5]
    have hw0K' : w0 ∈ K' := Finset.mem_erase.mpr ⟨hbw0_ne.symm, hw0K⟩
    have hAsub' : A ⊆ K' := fun v hv => Finset.mem_erase.mpr ⟨fun h => hbA (h ▸ hv), hAsub hv⟩
    have hK'_not_b : ∀ v ∈ K', v ≠ w0 → ¬ G.Adj v b := fun v hv hvw hvb => by
      have hv_in : v ∈ G.neighborFinset b ∩ K₁ :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b v).mpr hvb.symm, (Finset.mem_erase.mp hv).2⟩
      rw [hw0_eq, Finset.mem_singleton] at hv_in; exact hvw hv_in
    have hK'_conn : (G.induce (K' : Set V)).Connected := by
      haveI : Nonempty (K' : Set V) := ⟨⟨w0, hw0K'⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxK : x.1 ∈ K₁ := (Finset.mem_erase.mp x.2).2
      have hyK : y.1 ∈ K₁ := (Finset.mem_erase.mp y.2).2
      obtain ⟨p⟩ := hKconn.preconnected ⟨x.1, hxK⟩ ⟨y.1, hyK⟩
      -- If `p` passes through `b`, replace `u - b - v` with nothing since `deg b = 1` (`u = v = w0`)!
      have hwalk : ∀ {p0 q0 : (K₁ : Set V)} (hp0 : p0.1 ∈ K') (hq0 : q0.1 ∈ K'),
          (G.induce (K₁ : Set V)).Walk p0 q0 →
          Reachable (G.induce (K' : Set V)) ⟨p0.1, hp0⟩ ⟨q0.1, hq0⟩ := by
        intro p0 q0 hp0 hq0 w
        have : ∀ (n : ℕ) {p1 q1 : (K₁ : Set V)} (hp1 : p1.1 ∈ K') (hq1 : q1.1 ∈ K')
            (t : (G.induce (K₁ : Set V)).Walk p1 q1),
            t.length ≤ n →
            (G.induce (K' : Set V)).Reachable ⟨p1.1, hp1⟩ ⟨q1.1, hq1⟩ := by
          intro n; induction n with
          | zero =>
            intro p1 q1 hp1 hq1 t hlen
            cases t with
            | nil => exact Reachable.refl _
            | cons _ _ => simp at hlen
          | succ n ih =>
            intro p1 q1 hp1 hq1 t hlen
            cases t with
            | nil => exact Reachable.refl _
            | @cons _ r _ hadj rest =>
              by_cases hr : r.1 = b
              · cases rest with
                | nil => exact False.elim ((Finset.mem_erase.mp hq1).1 hr)
                | @cons _ s _ hadj2 rest2 =>
                  have hps : p1.1 = s.1 := by
                    have h1 : p1.1 ∈ G.neighborFinset b ∩ K₁ :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b p1.1).mpr (hr ▸ hadj.symm), p1.2⟩
                    have h2 : s.1 ∈ G.neighborFinset b ∩ K₁ :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b s.1).mpr (hr ▸ hadj2), s.2⟩
                    rw [hw0_eq, Finset.mem_singleton] at h1 h2; rw [h1, h2]
                  have hsK' : s.1 ∈ K' := Finset.mem_erase.mpr
                    ⟨fun h => (Finset.mem_erase.mp hp1).1 (hps ▸ h), s.2⟩
                  have hrest2 := ih hsK' hq1 rest2 (by simp at hlen; omega)
                  have hpeq : (⟨p1.1, hp1⟩ : (K' : Set V)) = ⟨s.1, hsK'⟩ := Subtype.ext hps
                  exact hpeq ▸ hrest2
              · have hrK' : r.1 ∈ K' := Finset.mem_erase.mpr ⟨hr, r.2⟩
                have hrest := ih hrK' hq1 rest (by simp at hlen; omega)
                exact Reachable.trans (SimpleGraph.Adj.reachable (by exact hadj)) hrest
        exact this w.length hp0 hq0 w le_rfl
      exact hwalk x.2 y.2 p
    have hdeg' : ∀ v ∈ K', 3 ≤ (G.neighborFinset v ∩ K').card +
        (if v ∈ A then 1 else 0) + (if v ∈ ({w0} : Finset V) then 1 else 0) := fun v hv => by
      have hvK : v ∈ K₁ := (Finset.mem_erase.mp hv).2
      have hd := hdeg v hvK
      have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
      rw [if_neg hvb] at hd
      by_cases hvw0 : v = w0
      · rw [if_pos (Finset.mem_singleton.mpr hvw0)]
        have hsub : G.neighborFinset v ∩ K₁ ⊆ insert b (G.neighborFinset v ∩ K') := fun z hz => by
          obtain ⟨hvz, hzK⟩ := Finset.mem_inter.mp hz
          by_cases hzb : z = b
          · exact hzb ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvz, Finset.mem_erase.mpr ⟨hzb, hzK⟩⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      · rw [if_neg (Finset.mem_singleton.not.mpr hvw0)]
        have heq : G.neighborFinset v ∩ K₁ = G.neighborFinset v ∩ K' := by
          ext z; simp only [Finset.mem_inter, K', Finset.mem_erase]
          exact ⟨fun ⟨hvz, hzK⟩ => ⟨hvz, fun h => hK'_not_b v hv hvw0 (h ▸ (G.mem_neighborFinset v z).mp hvz), hzK⟩,
                 fun ⟨hvz, _, hzK⟩ => ⟨hvz, hzK⟩⟩
        have hc := congrArg Finset.card heq; rw [← hc]; exact hd
    have hno_star : ∀ c ∈ K', ¬ (∀ v ∈ K', v ≠ c → (G.neighborFinset v ∩ K').card = 1) := by
      intro c hc hstar
      have hsub : K'.erase c ⊆ A ∩ {w0} := fun v hv => by
        have hvc := (Finset.mem_erase.mp hv).1
        have hvK' := (Finset.mem_erase.mp hv).2
        have h1 := hstar v hvK' hvc
        have hd := hdeg' v hvK'
        have hvA : v ∈ A := by by_contra h; rw [if_neg h] at hd; split_ifs at hd <;> omega
        have hvw : v ∈ ({w0} : Finset V) := by by_contra h; rw [if_neg h] at hd; split_ifs at hd <;> omega
        exact Finset.mem_inter.mpr ⟨hvA, hvw⟩
      have h3 : (K'.erase c).card = 3 := by rw [Finset.card_erase_of_mem hc, hK'4]
      have h1 : (A ∩ {w0}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton w0)
      have := Finset.card_le_card hsub; omega
    obtain ⟨q, hqinj, hqmem, hq0A, hq3w, hqadj⟩ := comp4_ham_AB K' A {w0} hK'4 hK'_conn hAsub'
      (Finset.singleton_subset_iff.mpr hw0K') (Finset.card_pos.mp (by omega)) ⟨w0, Finset.mem_singleton_self w0⟩
      (by have hA_sub : A ⊆ A ∪ {w0} := Finset.subset_union_left
          have := Finset.card_le_card hA_sub; omega)
      hdeg' hno_star
    have hq3_eq : q 3 = w0 := Finset.mem_singleton.mp hq3w
    have hq_nb : ∀ i : Fin 4, q i ≠ b := fun i => (Finset.mem_erase.mp (hqmem i)).1
    exact chain5_AB (Finset.mem_erase.mp (hqmem 0)).2 (Finset.mem_erase.mp (hqmem 1)).2
      (Finset.mem_erase.mp (hqmem 2)).2 (Finset.mem_erase.mp (hqmem 3)).2 hbK
      (hqinj.ne (by decide)) (hqinj.ne (by decide)) (hqinj.ne (by decide)) (hq_nb 0)
      (hqinj.ne (by decide)) (hqinj.ne (by decide)) (hq_nb 1)
      (hqinj.ne (by decide)) (hq_nb 2) (hq_nb 3)
      (hqadj 0) (hqadj 1) (hqadj 2) (hq3_eq ▸ hbw0.symm) hq0A rfl
  · have hb2 : 2 ≤ (G.neighborFinset b ∩ K₁).card := by
      rcases hb_ok with hbA | hb2
      · by_contra hlt
        have hpos := hKpos b hbK
        exact hb1 ⟨hbA, by omega⟩
      · exact hb2
    have hmin2 : ∀ v ∈ K₁, 2 ≤ (G.neighborFinset v ∩ K₁).card := fun v hv => by
      by_cases hvb : v = b
      · exact hvb ▸ hb2
      · have hd := hdeg v hv; rw [if_neg hvb] at hd
        split_ifs at hd <;> omega
    have hcyc_AB : ∀ (v0 v1 v2 v3 v4 : V),
        v0 ∈ K₁ → v1 ∈ K₁ → v2 ∈ K₁ → v3 ∈ K₁ → v4 ∈ K₁ →
        v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v0 ≠ v4 →
        v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v2 ≠ v3 → v2 ≠ v4 → v3 ≠ v4 →
        G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v0 →
        ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧
          p 0 ∈ A ∧ p 4 = b ∧ ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
      have hrot : ∀ (c0 c1 c2 c3 c4 : V),
          c0 ∈ K₁ → c1 ∈ K₁ → c2 ∈ K₁ → c3 ∈ K₁ → c4 ∈ K₁ →
          c0 ≠ c1 → c0 ≠ c2 → c0 ≠ c3 → c0 ≠ c4 →
          c1 ≠ c2 → c1 ≠ c3 → c1 ≠ c4 → c2 ≠ c3 → c2 ≠ c4 → c3 ≠ c4 →
          G.Adj c0 c1 → G.Adj c1 c2 → G.Adj c2 c3 → G.Adj c3 c4 → G.Adj c4 c0 →
          c0 = b →
          ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧
            p 0 ∈ A ∧ p 4 = b ∧ ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
        intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
          e01 e12 e23 e34 e40 hb_eq
        have hKeq : K₁ = {c0, c1, c2, c3, c4} :=
          card5_of_distinct hK5 hc0 hc1 hc2 hc3 hc4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
        by_cases hc1A : c1 ∈ A
        · exact chain5_AB hc1 hc2 hc3 hc4 hc0 h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm
            e12 e23 e34 e40 hc1A hb_eq
        · by_cases hc4A : c4 ∈ A
          · exact chain5_AB hc4 hc3 hc2 hc1 hc0 h34.symm h24.symm h14.symm h04.symm h23.symm h13.symm h03.symm h12.symm h02.symm h01.symm
              e34.symm e23.symm e12.symm e01.symm hc4A hb_eq
          · have hc1_hit : G.Adj c1 c3 ∨ G.Adj c1 c4 := by
              have h1 := hdeg c1 hc1; rw [if_neg hc1A, if_neg (hb_eq ▸ h01.symm)] at h1
              by_contra hno; push Not at hno
              have hsub : G.neighborFinset c1 ∩ K₁ ⊆ {c0, c2} := fun w hw => by
                have h1w := (G.mem_neighborFinset c1 w).mp (Finset.mem_inter.mp hw).1
                have hwK : w ∈ ({c0, c1, c2, c3, c4} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                rcases hwK with rfl | rfl | rfl | rfl | rfl
                · simp
                · exact absurd h1w (G.loopless.irrefl _)
                · simp
                · exact absurd h1w hno.1
                · exact absurd h1w hno.2
              have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair h02); omega
            have hc4_hit : G.Adj c4 c1 ∨ G.Adj c4 c2 := by
              have h4 := hdeg c4 hc4; rw [if_neg hc4A, if_neg (hb_eq ▸ h04.symm)] at h4
              by_contra hno; push Not at hno
              have hsub : G.neighborFinset c4 ∩ K₁ ⊆ {c0, c3} := fun w hw => by
                have h4w := (G.mem_neighborFinset c4 w).mp (Finset.mem_inter.mp hw).1
                have hwK : w ∈ ({c0, c1, c2, c3, c4} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                rcases hwK with rfl | rfl | rfl | rfl | rfl
                · simp
                · exact absurd h4w hno.1
                · exact absurd h4w hno.2
                · simp
                · exact absurd h4w (G.loopless.irrefl _)
              have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair h03); omega
            by_cases hc2A : c2 ∈ A
            · rcases hc1_hit with e13 | e14
              · exact chain5_AB hc2 hc1 hc3 hc4 hc0 h12.symm h23 h24 h02.symm h13 h14 h01.symm h34 h03.symm h04.symm
                  e12.symm e13 e34 e40 hc2A hb_eq
              · exact chain5_AB hc2 hc3 hc4 hc1 hc0 h23 h24 h12.symm h02.symm h34 h13.symm h03.symm h14.symm h04.symm h01.symm
                  e23 e34 e14.symm e01.symm hc2A hb_eq
            · have hc3A : c3 ∈ A := by
                by_contra hc3nA
                have hsub : A ⊆ {c0} := fun w hw => by
                  have hwK : w ∈ ({c0, c1, c2, c3, c4} : Finset V) := hKeq ▸ hAsub hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                  rcases hwK with h1 | h1 | h1 | h1 | h1
                  · rw [h1]; exact Finset.mem_singleton_self c0
                  · rw [h1] at hw; exact absurd hw hc1A
                  · rw [h1] at hw; exact absurd hw hc2A
                  · rw [h1] at hw; exact absurd hw hc3nA
                  · rw [h1] at hw; exact absurd hw hc4A
                have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c0); omega
              rcases hc4_hit with e41 | e42
              · exact chain5_AB hc3 hc2 hc1 hc4 hc0 h23.symm h13.symm h34 h03.symm h12.symm h24 h02.symm h14 h01.symm h04.symm
                  e23.symm e12.symm e41.symm e40 hc3A hb_eq
              · exact chain5_AB hc3 hc4 hc2 hc1 hc0 h34 h23.symm h13.symm h03.symm h24.symm h14.symm h04.symm h12.symm h02.symm h01.symm
                  e34 e42 e12.symm e01.symm hc3A hb_eq
      intro v0 v1 v2 v3 v4 hv0 hv1 hv2 hv3 hv4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e01 e12 e23 e34 e40
      have hbK' : b ∈ ({v0, v1, v2, v3, v4} : Finset V) :=
        card5_of_distinct hK5 hv0 hv1 hv2 hv3 hv4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 ▸ hbK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbK'
      rcases hbK' with h1 | h1 | h1 | h1 | h1
      · exact hrot v0 v1 v2 v3 v4 hv0 hv1 hv2 hv3 hv4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e01 e12 e23 e34 e40 h1.symm
      · exact hrot v1 v2 v3 v4 v0 hv1 hv2 hv3 hv4 hv0 h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm e12 e23 e34 e40 e01 h1.symm
      · exact hrot v2 v3 v4 v0 v1 hv2 hv3 hv4 hv0 hv1 h23 h24 h02.symm h12.symm h34 h03.symm h13.symm h04.symm h14.symm h01 e23 e34 e40 e01 e12 h1.symm
      · exact hrot v3 v4 v0 v1 v2 hv3 hv4 hv0 hv1 hv2 h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12 e34 e40 e01 e12 e23 h1.symm
      · exact hrot v4 v0 v1 v2 v3 hv4 hv0 hv1 hv2 hv3 h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23 e40 e01 e12 e23 e34 h1.symm
    by_cases hdeg4 : ∃ a ∈ K₁, 4 ≤ (G.neighborFinset a ∩ K₁).card
    · obtain ⟨a, haK, ha4⟩ := hdeg4
      have hRa : (K₁.erase a).card = 4 := by rw [Finset.card_erase_of_mem haK, hK5]
      have hpos4 : ∀ v ∈ K₁.erase a, 1 ≤ (G.neighborFinset v ∩ K₁.erase a).card := fun v hv => by
        have hvK := (Finset.mem_erase.mp hv).2
        have hv2 := hmin2 v hvK
        have hsub : G.neighborFinset v ∩ K₁ ⊆ insert a (G.neighborFinset v ∩ K₁.erase a) := fun w hw => by
          obtain ⟨hvw, hwK⟩ := Finset.mem_inter.mp hw
          by_cases hwa : w = a
          · exact hwa ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvw, Finset.mem_erase.mpr ⟨hwa, hwK⟩⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      have ha_all : ∀ v ∈ K₁.erase a, G.Adj a v := fun v hv => by
        by_contra hno
        have hsub : G.neighborFinset a ∩ K₁ ⊆ (K₁.erase a).erase v := fun w hw => by
          obtain ⟨haw, hwK⟩ := Finset.mem_inter.mp hw
          have hadj := (G.mem_neighborFinset a w).mp haw
          exact Finset.mem_erase.mpr ⟨fun h => hno (h ▸ hadj), Finset.mem_erase.mpr ⟨hadj.ne.symm, hwK⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv, hRa] at hc; omega
      obtain ⟨u1, hu1R⟩ := Finset.card_pos.mp (by omega : 0 < (K₁.erase a).card)
      have hpos1 := hpos4 u1 hu1R
      obtain ⟨u2, hu2_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u1 ∩ K₁.erase a).card)
      have hu12 : G.Adj u1 u2 := (G.mem_neighborFinset u1 u2).mp (Finset.mem_inter.mp hu2_in).1
      have hu2R : u2 ∈ K₁.erase a := (Finset.mem_inter.mp hu2_in).2
      have hu1K : u1 ∈ K₁ := (Finset.mem_erase.mp hu1R).2
      have hu2K : u2 ∈ K₁ := (Finset.mem_erase.mp hu2R).2
      have hu1a : u1 ≠ a := (Finset.mem_erase.mp hu1R).1
      have hu2a : u2 ≠ a := (Finset.mem_erase.mp hu2R).1
      have hu1_ne_u2 : u1 ≠ u2 := hu12.ne
      have hau1 : G.Adj a u1 := ha_all u1 hu1R
      have hau2 : G.Adj a u2 := ha_all u2 hu2R
      have hrem2 : (((K₁.erase a).erase u1).erase u2).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu1_ne_u2.symm, hu2R⟩),
            Finset.card_erase_of_mem hu1R, hRa]
      obtain ⟨u3, u4, hu34, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      have hu3_rem : u3 ∈ ((K₁.erase a).erase u1).erase u2 := by rw [hrem_eq]; simp
      have hu4_rem : u4 ∈ ((K₁.erase a).erase u1).erase u2 := by rw [hrem_eq]; simp
      have hu3R : u3 ∈ K₁.erase a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_rem).2).2
      have hu4R : u4 ∈ K₁.erase a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu4_rem).2).2
      have hu3K : u3 ∈ K₁ := (Finset.mem_erase.mp hu3R).2
      have hu4K : u4 ∈ K₁ := (Finset.mem_erase.mp hu4R).2
      have hu3a : u3 ≠ a := (Finset.mem_erase.mp hu3R).1
      have hu4a : u4 ≠ a := (Finset.mem_erase.mp hu4R).1
      have hu13 : u1 ≠ u3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_rem).2).1.symm
      have hu14 : u1 ≠ u4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu4_rem).2).1.symm
      have hu23 : u2 ≠ u3 := (Finset.mem_erase.mp hu3_rem).1.symm
      have hu24 : u2 ≠ u4 := (Finset.mem_erase.mp hu4_rem).1.symm
      have hau3 : G.Adj a u3 := ha_all u3 hu3R
      have hau4 : G.Adj a u4 := ha_all u4 hu4R
      have hK_eq_a : K₁ = {a, u1, u2, u3, u4} :=
        card5_of_distinct hK5 haK hu1K hu2K hu3K hu4K hu1a.symm hu2a.symm hu3a.symm hu4a.symm
          hu1_ne_u2 hu13 hu14 hu23 hu24 hu34
      have hk23 : ∀ (c0 c1 d0 d1 d2 : V),
          c0 ∈ K₁ → c1 ∈ K₁ → d0 ∈ K₁ → d1 ∈ K₁ → d2 ∈ K₁ →
          c0 ≠ c1 → c0 ≠ d0 → c0 ≠ d1 → c0 ≠ d2 →
          c1 ≠ d0 → c1 ≠ d1 → c1 ≠ d2 → d0 ≠ d1 → d0 ≠ d2 → d1 ≠ d2 →
          (G.neighborFinset d0 ∩ K₁).card ≤ 2 →
          (G.neighborFinset d1 ∩ K₁).card ≤ 2 →
          (G.neighborFinset d2 ∩ K₁).card ≤ 2 →
          G.Adj d0 c0 → G.Adj d1 c0 → G.Adj d2 c0 →
          G.Adj d0 c1 → G.Adj d1 c1 → G.Adj d2 c1 →
          ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧
            p 0 ∈ A ∧ p 4 = b ∧ ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
        intro c0 c1 d0 d1 d2 hc0 hc1 hd0 hd1 hd2 hcc hc0d0 hc0d1 hc0d2 hc1d0 hc1d1 hc1d2
          hd01 hd02 hd12 hdeg_d0 hdeg_d1 hdeg_d2 e00 e10 e20 e01 e11 e21
        have h3_sub : ({d0, d1, d2} : Finset V) ⊆ insert b A := fun z hz => by
          have hzK : z ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
          have hdz : (G.neighborFinset z ∩ K₁).card ≤ 2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
          have hd := hdeg z hzK
          by_cases hzb : z = b
          · exact hzb ▸ Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_contra hzA; rw [if_neg hzA, if_neg hzb] at hd; omega
        have h3c : ({d0, d1, d2} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hd01, hd02]), Finset.card_pair hd12]
        have hc_ins := (Finset.card_le_card h3_sub).trans (Finset.card_insert_le b A)
        have hb_in3 : b ∈ ({d0, d1, d2} : Finset V) := by
          by_contra hb_not
          have hsubA : ({d0, d1, d2} : Finset V) ⊆ A := fun z hz =>
            (Finset.mem_insert.mp (h3_sub hz)).resolve_left (fun h => hb_not (h ▸ hz))
          have := Finset.card_le_card hsubA; omega
        have hA_eq3 : insert b A = {d0, d1, d2} :=
          (Finset.eq_of_subset_of_card_le h3_sub ((Finset.card_insert_le b A).trans (by omega))).symm
        have hbA_not : b ∉ A := fun h => by
          have hc := Finset.card_le_card h3_sub
          rw [Finset.insert_eq_of_mem h, h3c, hA2] at hc; omega
        have hpairA : A = ({d0, d1, d2} : Finset V).erase b := by
          ext z; rw [Finset.mem_erase, ← hA_eq3, Finset.mem_insert]
          exact ⟨fun hz => ⟨fun h => hbA_not (h ▸ hz), Or.inr hz⟩, fun ⟨h1, h2⟩ => h2.resolve_left h1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in3
        rcases hb_in3 with rfl | rfl | rfl
        · have hd1A : d1 ∈ A := by rw [hpairA]; exact Finset.mem_erase.mpr ⟨hd01.symm, by simp⟩
          exact chain5_AB hd1 hc0 hd2 hc1 hd0 hc0d1.symm hd12 hc1d1.symm hd01.symm hc0d2 hcc hc0d0 hc1d2.symm hd02.symm hc1d0
            e10 e20.symm e21 e01.symm hd1A rfl
        · have hd0A : d0 ∈ A := by rw [hpairA]; exact Finset.mem_erase.mpr ⟨hd01, by simp⟩
          exact chain5_AB hd0 hc0 hd2 hc1 hd1 hc0d0.symm hd02 hc1d0.symm hd01 hc0d2 hcc hc0d1 hc1d2.symm hd12.symm hc1d1
            e00 e20.symm e21 e11.symm hd0A rfl
        · have hd0A : d0 ∈ A := by rw [hpairA]; exact Finset.mem_erase.mpr ⟨hd02, by simp⟩
          exact chain5_AB hd0 hc0 hd1 hc1 hd2 hc0d0.symm hd01 hc1d0.symm hd02 hc0d1 hcc hc0d2 hc1d1.symm hd12 hc1d2
            e00 e10.symm e11 e21.symm hd0A rfl
      by_cases hu34_adj : G.Adj u3 u4
      · by_cases h13 : G.Adj u1 u3
        · exact hcyc_AB a u2 u1 u3 u4 haK hu2K hu1K hu3K hu4K hu2a.symm hu1a.symm hu3a.symm hu4a.symm
            hu1_ne_u2.symm hu23 hu24 hu13 hu14 hu34 hau2 hu12.symm h13 hu34_adj hau4.symm
        by_cases h14 : G.Adj u1 u4
        · exact hcyc_AB a u2 u1 u4 u3 haK hu2K hu1K hu4K hu3K hu2a.symm hu1a.symm hu4a.symm hu3a.symm
            hu1_ne_u2.symm hu24 hu23 hu14 hu13 hu34.symm hau2 hu12.symm h14 hu34_adj.symm hau3.symm
        by_cases h23 : G.Adj u2 u3
        · exact hcyc_AB a u1 u2 u3 u4 haK hu1K hu2K hu3K hu4K hu1a.symm hu2a.symm hu3a.symm hu4a.symm
            hu1_ne_u2 hu13 hu14 hu23 hu24 hu34 hau1 hu12 h23 hu34_adj hau4.symm
        by_cases h24 : G.Adj u2 u4
        · exact hcyc_AB a u1 u2 u4 u3 haK hu1K hu2K hu4K hu3K hu1a.symm hu2a.symm hu4a.symm hu3a.symm
            hu1_ne_u2 hu14 hu13 hu24 hu23 hu34.symm hau1 hu12 h24 hu34_adj.symm hau3.symm
        exfalso
        have hdeg2_sub : ({u1, u2, u3, u4} : Finset V) ⊆ insert b A := fun z hz => by
          have hzK : z ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have hle2 : (G.neighborFinset z ∩ K₁).card ≤ 2 := by
            have hsub : G.neighborFinset z ∩ K₁ ⊆ if z = u1 then {a, u2} else if z = u2 then {a, u1} else if z = u3 then {a, u4} else {a, u3} := fun w hw => by
              have hzw := (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, u1, u2, u3, u4} : Finset V) := hK_eq_a ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz hwK
              rcases hz with rfl | rfl | rfl | rfl
              · rw [if_pos rfl]; rcases hwK with rfl | rfl | rfl | rfl | rfl
                · simp
                · exact absurd hzw (G.loopless.irrefl _)
                · simp
                · exact absurd hzw h13
                · exact absurd hzw h14
              · rw [if_neg hu1_ne_u2.symm, if_pos rfl]; rcases hwK with rfl | rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd hzw (G.loopless.irrefl _)
                · exact absurd hzw h23
                · exact absurd hzw h24
              · rw [if_neg hu13.symm, if_neg hu23.symm, if_pos rfl]; rcases hwK with rfl | rfl | rfl | rfl | rfl
                · simp
                · exact absurd hzw.symm h13
                · exact absurd hzw.symm h23
                · exact absurd hzw (G.loopless.irrefl _)
                · simp
              · rw [if_neg hu14.symm, if_neg hu24.symm, if_neg hu34.symm]; rcases hwK with rfl | rfl | rfl | rfl | rfl
                · simp
                · exact absurd hzw.symm h14
                · exact absurd hzw.symm h24
                · simp
                · exact absurd hzw (G.loopless.irrefl _)
            have hc := Finset.card_le_card hsub
            split_ifs at hc <;> [exact hc.trans_eq (Finset.card_pair hu2a.symm);
              exact hc.trans_eq (Finset.card_pair hu1a.symm);
              exact hc.trans_eq (Finset.card_pair hu4a.symm);
              exact hc.trans_eq (Finset.card_pair hu3a.symm)]
          have hd := hdeg z hzK
          by_cases hzb : z = b
          · exact hzb ▸ Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_contra hzA; rw [if_neg hzA, if_neg hzb] at hd; omega
        have h4c : ({u1, u2, u3, u4} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hu1_ne_u2, hu13, hu14]),
              Finset.card_insert_of_notMem (by simp [hu23, hu24]), Finset.card_pair hu34]
        have := (Finset.card_le_card hdeg2_sub).trans (Finset.card_insert_le b A); omega
      · have hRK_er : K₁.erase a = {u1, u2, u3, u4} := by
          refine (Finset.eq_of_subset_of_card_le (fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption)
            (by rw [Finset.card_insert_of_notMem (by simp [hu1_ne_u2, hu13, hu14]),
                    Finset.card_insert_of_notMem (by simp [hu23, hu24]), Finset.card_pair hu34, hRa])).symm
        have hu3_hit : G.Adj u3 u1 ∨ G.Adj u3 u2 := by
          have hpos3 := hpos4 u3 hu3R
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u3 ∩ K₁.erase a).card)
          have h3w := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
          have hwR : w ∈ ({u1, u2, u3, u4} : Finset V) := hRK_er ▸ (Finset.mem_inter.mp hw).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl | rfl
          · exact Or.inl h3w
          · exact Or.inr h3w
          · exact absurd h3w (G.loopless.irrefl _)
          · exact absurd h3w hu34_adj
        have hu4_hit : G.Adj u4 u1 ∨ G.Adj u4 u2 := by
          have hpos4' := hpos4 u4 hu4R
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u4 ∩ K₁.erase a).card)
          have h4w := (G.mem_neighborFinset u4 w).mp (Finset.mem_inter.mp hw).1
          have hwR : w ∈ ({u1, u2, u3, u4} : Finset V) := hRK_er ▸ (Finset.mem_inter.mp hw).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl | rfl | rfl
          · exact Or.inl h4w
          · exact Or.inr h4w
          · exact absurd h4w.symm hu34_adj
          · exact absurd h4w (G.loopless.irrefl _)
        rcases hu3_hit with h31 | h32 <;> rcases hu4_hit with h41 | h42
        · by_cases h32 : G.Adj u3 u2
          · exact hcyc_AB a u4 u1 u2 u3 haK hu4K hu1K hu2K hu3K hu4a.symm hu1a.symm hu2a.symm hu3a.symm
              hu14.symm hu24.symm hu34.symm hu1_ne_u2 hu13 hu23 hau4 h41 hu12 h32.symm hau3.symm
          · by_cases h42 : G.Adj u4 u2
            · exact hcyc_AB a u3 u1 u2 u4 haK hu3K hu1K hu2K hu4K hu3a.symm hu1a.symm hu2a.symm hu4a.symm
                hu13.symm hu23.symm hu34 hu1_ne_u2 hu14 hu24 hau3 h31 hu12 h42.symm hau4.symm
            · have d2 : (G.neighborFinset u2 ∩ K₁).card ≤ 2 := by
                have hsub : G.neighborFinset u2 ∩ K₁ ⊆ {a, u1} := fun w hw => by
                  have h2w := (G.mem_neighborFinset u2 w).mp (Finset.mem_inter.mp hw).1
                  have hwK : w ∈ ({a, u1, u2, u3, u4} : Finset V) := hK_eq_a ▸ (Finset.mem_inter.mp hw).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                  rcases hwK with rfl | rfl | rfl | rfl | rfl
                  · simp
                  · simp
                  · exact absurd h2w (G.loopless.irrefl _)
                  · exact absurd h2w.symm h32
                  · exact absurd h2w.symm h42
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hu1a.symm)
              have d3 : (G.neighborFinset u3 ∩ K₁).card ≤ 2 := by
                have hsub : G.neighborFinset u3 ∩ K₁ ⊆ {a, u1} := fun w hw => by
                  have h3w := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
                  have hwK : w ∈ ({a, u1, u2, u3, u4} : Finset V) := hK_eq_a ▸ (Finset.mem_inter.mp hw).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                  rcases hwK with rfl | rfl | rfl | rfl | rfl
                  · simp
                  · simp
                  · exact absurd h3w h32
                  · exact absurd h3w (G.loopless.irrefl _)
                  · exact absurd h3w hu34_adj
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hu1a.symm)
              have d4 : (G.neighborFinset u4 ∩ K₁).card ≤ 2 := by
                have hsub : G.neighborFinset u4 ∩ K₁ ⊆ {a, u1} := fun w hw => by
                  have h4w := (G.mem_neighborFinset u4 w).mp (Finset.mem_inter.mp hw).1
                  have hwK : w ∈ ({a, u1, u2, u3, u4} : Finset V) := hK_eq_a ▸ (Finset.mem_inter.mp hw).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                  rcases hwK with rfl | rfl | rfl | rfl | rfl
                  · simp
                  · simp
                  · exact absurd h4w h42
                  · exact absurd h4w.symm hu34_adj
                  · exact absurd h4w (G.loopless.irrefl _)
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hu1a.symm)
              exact hk23 a u1 u2 u3 u4 haK hu1K hu2K hu3K hu4K hu1a.symm hu2a.symm hu3a.symm hu4a.symm
                hu12.ne hu13 hu14 hu23 hu24 hu34 d2 d3 d4 hau2.symm hau3.symm hau4.symm hu12.symm h31 h41
        · exact hcyc_AB a u3 u1 u2 u4 haK hu3K hu1K hu2K hu4K hu3a.symm hu1a.symm hu2a.symm hu4a.symm
            hu13.symm hu23.symm hu34 hu1_ne_u2 hu14 hu24 hau3 h31 hu12 h42.symm hau4.symm
        · exact hcyc_AB a u4 u1 u2 u3 haK hu4K hu1K hu2K hu3K hu4a.symm hu1a.symm hu2a.symm hu3a.symm
            hu14.symm hu24.symm hu34.symm hu1_ne_u2 hu13 hu23 hau4 h41 hu12 h32.symm hau3.symm
        · by_cases h31 : G.Adj u3 u1
          · exact hcyc_AB a u4 u2 u1 u3 haK hu4K hu2K hu1K hu3K hu4a.symm hu2a.symm hu1a.symm hu3a.symm
              hu24.symm hu14.symm hu34.symm hu1_ne_u2.symm hu23 hu13 hau4 h42 hu12.symm h31.symm hau3.symm
          · by_cases h41 : G.Adj u4 u1
            · exact hcyc_AB a u3 u2 u1 u4 haK hu3K hu2K hu1K hu4K hu3a.symm hu2a.symm hu1a.symm hu4a.symm
                hu23.symm hu13.symm hu34 hu1_ne_u2.symm hu24 hu14 hau3 h32 hu12.symm h41.symm hau4.symm
            · have d1 : (G.neighborFinset u1 ∩ K₁).card ≤ 2 := by
                have hsub : G.neighborFinset u1 ∩ K₁ ⊆ {a, u2} := fun w hw => by
                  have h1w := (G.mem_neighborFinset u1 w).mp (Finset.mem_inter.mp hw).1
                  have hwK : w ∈ ({a, u1, u2, u3, u4} : Finset V) := hK_eq_a ▸ (Finset.mem_inter.mp hw).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                  rcases hwK with rfl | rfl | rfl | rfl | rfl
                  · simp
                  · exact absurd h1w (G.loopless.irrefl _)
                  · simp
                  · exact absurd h1w.symm h31
                  · exact absurd h1w.symm h41
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hu2a.symm)
              have d3 : (G.neighborFinset u3 ∩ K₁).card ≤ 2 := by
                have hsub : G.neighborFinset u3 ∩ K₁ ⊆ {a, u2} := fun w hw => by
                  have h3w := (G.mem_neighborFinset u3 w).mp (Finset.mem_inter.mp hw).1
                  have hwK : w ∈ ({a, u1, u2, u3, u4} : Finset V) := hK_eq_a ▸ (Finset.mem_inter.mp hw).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                  rcases hwK with rfl | rfl | rfl | rfl | rfl
                  · simp
                  · exact absurd h3w h31
                  · simp
                  · exact absurd h3w (G.loopless.irrefl _)
                  · exact absurd h3w hu34_adj
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hu2a.symm)
              have d4 : (G.neighborFinset u4 ∩ K₁).card ≤ 2 := by
                have hsub : G.neighborFinset u4 ∩ K₁ ⊆ {a, u2} := fun w hw => by
                  have h4w := (G.mem_neighborFinset u4 w).mp (Finset.mem_inter.mp hw).1
                  have hwK : w ∈ ({a, u1, u2, u3, u4} : Finset V) := hK_eq_a ▸ (Finset.mem_inter.mp hw).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                  rcases hwK with rfl | rfl | rfl | rfl | rfl
                  · simp
                  · exact absurd h4w h41
                  · simp
                  · exact absurd h4w.symm hu34_adj
                  · exact absurd h4w (G.loopless.irrefl _)
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hu2a.symm)
              exact hk23 a u2 u1 u3 u4 haK hu2K hu1K hu3K hu4K hu2a.symm hu1a.symm hu3a.symm hu4a.symm
                hu1_ne_u2.symm hu23 hu24 hu13 hu14 hu34 d1 d3 d4 hau1.symm hau3.symm hau4.symm hu12 h32 h42
    · push Not at hdeg4
      have hle3 : ∀ v ∈ K₁, (G.neighborFinset v ∩ K₁).card ≤ 3 := fun v hv => by
        have hlt := hdeg4 v hv
        have hsub : G.neighborFinset v ∩ K₁ ⊆ K₁.erase v := fun w hw =>
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm,
            (Finset.mem_inter.mp hw).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv, hK5] at hc; omega
      have hdeg2 : ∃ x ∈ K₁, (G.neighborFinset x ∩ K₁).card = 2 := by
        by_contra hno2; push Not at hno2
        have h3all : ∀ v ∈ K₁, (G.neighborFinset v ∩ K₁).card = 3 := fun v hv => by
          have := hmin2 v hv; have := hle3 v hv; have := hno2 v hv; omega
        have hsum : ∑ v ∈ K₁, (G.neighborFinset v ∩ K₁).card = 15 := by
          rw [Finset.sum_congr rfl fun v hv => h3all v hv, Finset.sum_const, hK5]; norm_num
        have heven : Even (∑ v ∈ K₁, (G.neighborFinset v ∩ K₁).card) := by
          have h := SimpleGraph.sum_degrees_eq_twice_card_edges (G.induce (K₁ : Set V))
          have hsum_eq : ∑ v ∈ K₁, (G.neighborFinset v ∩ K₁).card =
              ∑ v : (K₁ : Set V), (G.induce (K₁ : Set V)).degree v := by
            rw [← Finset.sum_coe_sort K₁]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← (G.induce (K₁ : Set V)).card_neighborFinset_eq_degree]
            have heq : ((G.induce (K₁ : Set V)).neighborFinset v).image Subtype.val =
                G.neighborFinset v.1 ∩ K₁ := by
              ext w; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_inter,
                SimpleGraph.induce_adj]
              exact ⟨fun ⟨a, hadj, ha⟩ => ⟨ha ▸ hadj, ha ▸ a.2⟩, fun ⟨hadj, hw⟩ => ⟨⟨w, hw⟩, hadj, rfl⟩⟩
            rw [← heq, Finset.card_image_of_injective _ Subtype.val_injective]
          rw [hsum_eq, h]; exact ⟨_, two_mul _⟩
        rw [hsum] at heven; exact (by decide : ¬ Even 15) heven
      obtain ⟨x, hxK, hx2⟩ := hdeg2
      obtain ⟨u, v, huv, hNx_eq⟩ := Finset.card_eq_two.mp hx2
      have huK : u ∈ K₁ := (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_self u _)).2
      have hvK : v ∈ K₁ := (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
      have hxu : G.Adj x u := (G.mem_neighborFinset x u).mp (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_self u _)).1
      have hxv : G.Adj x v := (G.mem_neighborFinset x v).mp (Finset.mem_inter.mp (hNx_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
      have hux_ne : u ≠ x := hxu.ne.symm; have hvx_ne : v ≠ x := hxv.ne.symm
      have hrem2 : (((K₁.erase x).erase u).erase v).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_erase.mpr ⟨hvx_ne, hvK⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hux_ne, huK⟩),
            Finset.card_erase_of_mem hxK, hK5]
      obtain ⟨y, w, hyw, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      have hy_rem : y ∈ ((K₁.erase x).erase u).erase v := by rw [hrem_eq]; simp
      have hw_rem : w ∈ ((K₁.erase x).erase u).erase v := by rw [hrem_eq]; simp
      have hy_mem := Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy_rem).2).2
      have hw_mem := Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).2
      have hyK : y ∈ K₁ := hy_mem.2; have hyx : y ≠ x := hy_mem.1
      have hwK : w ∈ K₁ := hw_mem.2; have hwx : w ≠ x := hw_mem.1
      have hyu : y ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hy_rem).2).1
      have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_rem).2).1
      have hyv : y ≠ v := (Finset.mem_erase.mp hy_rem).1
      have hwv : w ≠ v := (Finset.mem_erase.mp hw_rem).1
      have hK_eq : K₁ = {x, u, v, y, w} :=
        card5_of_distinct hK5 hxK huK hvK hyK hwK hux_ne.symm hvx_ne.symm hyx.symm hwx.symm huv hyu.symm hwu.symm hyv.symm hwv.symm hyw
      have hnyx : ¬ G.Adj x y := fun h => by
        have hy_in : y ∈ G.neighborFinset x ∩ K₁ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr h, hyK⟩
        rw [hNx_eq] at hy_in; rcases Finset.mem_insert.mp hy_in with rfl | h'
        · exact hyu rfl
        · exact hyv (Finset.mem_singleton.mp h')
      have hnwx : ¬ G.Adj x w := fun h => by
        have hw_in : w ∈ G.neighborFinset x ∩ K₁ := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr h, hwK⟩
        rw [hNx_eq] at hw_in; rcases Finset.mem_insert.mp hw_in with rfl | h'
        · exact hwu rfl
        · exact hwv (Finset.mem_singleton.mp h')
      have hy_sub : G.neighborFinset y ∩ K₁ ⊆ {u, v, w} := fun z hz => by
        obtain ⟨hyz, hzK⟩ := Finset.mem_inter.mp hz
        have hadj := (G.mem_neighborFinset y z).mp hyz
        rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
        rcases hzK with rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj.symm hnyx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inr (Or.inr rfl)
      have hw_sub : G.neighborFinset w ∩ K₁ ⊆ {u, v, y} := fun z hz => by
        obtain ⟨hwz, hzK⟩ := Finset.mem_inter.mp hz
        have hadj := (G.mem_neighborFinset w z).mp hwz
        rw [hK_eq] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK ⊢
        rcases hzK with rfl | rfl | rfl | rfl | rfl
        · exact absurd hadj.symm hnwx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hadj (G.loopless.irrefl _)
      by_cases hyw_adj : G.Adj y w
      · by_cases hyu_adj : G.Adj y u
        · by_cases hwv_adj : G.Adj w v
          · exact hcyc_AB x u y w v hxK huK hyK hwK hvK hux_ne.symm hyx.symm hwx.symm hvx_ne.symm
              hyu.symm hwu.symm huv hyw hyv hwv hxu hyu_adj.symm hyw_adj hwv_adj hxv.symm
          · by_cases hyv_adj : G.Adj y v
            · by_cases hwu_adj : G.Adj w u
              · exact hcyc_AB x v y w u hxK hvK hyK hwK huK hvx_ne.symm hyx.symm hwx.symm hux_ne.symm
                  hyv.symm hwv.symm huv.symm hyw hyu hwu hxv hyv_adj.symm hyw_adj hwu_adj hxu.symm
              · exfalso
                have hs : G.neighborFinset w ∩ K₁ ⊆ {y} := fun t ht => by
                  rcases Finset.mem_insert.mp (hw_sub ht) with h | ht'
                  · exact absurd (h ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwu_adj
                  · rcases Finset.mem_insert.mp ht' with h | ht''
                    · exact absurd (h ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                    · exact ht''
                have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton y)
                have := hmin2 w hwK; omega
            · exfalso
              -- `y ≁ v` and `w ≁ v` ⇒ `N_K(v) ⊆ {x, u}`! Also `y ~ u` and `w` must hit `u` (`deg_K w ≥ 2`) ⇒ `u ~ {x, y, w}` (`deg_K u ≥ 3`);
              -- wait if `u ≁ v` then `deg_K v = 1` (< 2!), contradiction! So `u ~ v`, giving `deg_K u = 4` > 3, contradiction!
              have hv_sub : G.neighborFinset v ∩ K₁ ⊆ {x, u} := fun z hz => by
                have hvz := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1
                have hzK : z ∈ ({x, u, v, y, w} : Finset V) := hK_eq ▸ (Finset.mem_inter.mp hz).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
                rcases hzK with rfl | rfl | rfl | rfl | rfl
                · simp
                · simp
                · exact absurd hvz (G.loopless.irrefl _)
                · exact absurd hvz.symm hyv_adj
                · exact absurd hvz.symm hwv_adj
              have hv2 := hmin2 v hvK
              have hv_eq : G.neighborFinset v ∩ K₁ = {x, u} :=
                Finset.eq_of_subset_of_card_le hv_sub (by rw [Finset.card_pair hux_ne.symm]; omega)
              have hvu_adj : G.Adj v u :=
                (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp (hv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))).1
              have hwu_adj : G.Adj w u := by
                by_contra hno_wu
                have hs : G.neighborFinset w ∩ K₁ ⊆ {y} := fun t ht => by
                  rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                  · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hno_wu
                  · rcases Finset.mem_insert.mp ht' with h1 | ht''
                    · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwv_adj
                    · exact ht''
                have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton y)
                have := hmin2 w hwK; omega
              have hu_sup : {x, v, y, w} ⊆ G.neighborFinset u ∩ K₁ := fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with h1 | h1 | h1 | h1
                · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hxu.symm, hxK⟩
                · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr hvu_adj.symm, hvK⟩
                · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr hyu_adj.symm, hyK⟩
                · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr hwu_adj.symm, hwK⟩
              have h4 : ({x, v, y, w} : Finset V).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hvx_ne.symm, hyx.symm, hwx.symm]),
                    Finset.card_insert_of_notMem (by simp [hyv.symm, hwv.symm]), Finset.card_pair hyw]
              have := Finset.card_le_card hu_sup; have := hle3 u huK; omega
        · by_cases hyv_adj : G.Adj y v
          · by_cases hwu_adj : G.Adj w u
            · exact hcyc_AB x v y w u hxK hvK hyK hwK huK hvx_ne.symm hyx.symm hwx.symm hux_ne.symm
                hyv.symm hwv.symm huv.symm hyw hyu hwu hxv hyv_adj.symm hyw_adj hwu_adj hxu.symm
            · exfalso
              have hw_sub2 : G.neighborFinset w ∩ K₁ ⊆ {v, y} := fun t ht => by
                rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
                · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hwu_adj
                · exact ht'
              have hwv_adj : G.Adj w v := by
                by_contra hno
                have hs : G.neighborFinset w ∩ K₁ ⊆ {y} := fun t ht => by
                  rcases Finset.mem_insert.mp (hw_sub2 ht) with h1 | ht'
                  · exact absurd (h1 ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) hno
                  · exact ht'
                have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton y)
                have := hmin2 w hwK; omega
              have hu_sub : G.neighborFinset u ∩ K₁ ⊆ {x, v} := fun z hz => by
                have huz := (G.mem_neighborFinset u z).mp (Finset.mem_inter.mp hz).1
                have hzK : z ∈ ({x, u, v, y, w} : Finset V) := hK_eq ▸ (Finset.mem_inter.mp hz).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
                rcases hzK with rfl | rfl | rfl | rfl | rfl
                · simp
                · exact absurd huz (G.loopless.irrefl _)
                · simp
                · exact absurd huz.symm hyu_adj
                · exact absurd huz.symm hwu_adj
              have hu2 := hmin2 u huK
              have hu_eq : G.neighborFinset u ∩ K₁ = {x, v} :=
                Finset.eq_of_subset_of_card_le hu_sub (by rw [Finset.card_pair hvx_ne.symm]; omega)
              have huv_adj : G.Adj u v :=
                (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp (hu_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
              have hv_sup : {x, u, y, w} ⊆ G.neighborFinset v ∩ K₁ := fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with h1 | h1 | h1 | h1
                · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr hxv.symm, hxK⟩
                · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv_adj.symm, huK⟩
                · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v y).mpr hyv_adj.symm, hyK⟩
                · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hwv_adj.symm, hwK⟩
              have h4 : ({x, u, y, w} : Finset V).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hux_ne.symm, hyx.symm, hwx.symm]),
                    Finset.card_insert_of_notMem (by simp [hyu.symm, hwu.symm]), Finset.card_pair hyw]
              have := Finset.card_le_card hv_sup; have := hle3 v hvK; omega
          · exfalso
            have hs : G.neighborFinset y ∩ K₁ ⊆ {w} := fun t ht => by
              rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
              · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyu_adj
              · rcases Finset.mem_insert.mp ht' with h1 | ht''
                · exact absurd (h1 ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyv_adj
                · exact ht''
            have hc := (Finset.card_le_card hs).trans_eq (Finset.card_singleton w)
            have := hmin2 y hyK; omega
      · -- `¬ G.Adj y w`: `N_K(y) = {u, v}`, `N_K(w) = {u, v}`, `{x, y, w}` all deg 2 ⇒ `{x, y, w} ⊆ A ∪ {b}`!
        have hy_sub2 : G.neighborFinset y ∩ K₁ ⊆ {u, v} := fun t ht => by
          rcases Finset.mem_insert.mp (hy_sub ht) with h1 | ht'
          · simp [h1]
          · rcases Finset.mem_insert.mp ht' with h1 | ht''
            · simp [h1]
            · exact absurd ((Finset.mem_singleton.mp ht'') ▸ (G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht).1) hyw_adj
        have hw_sub2 : G.neighborFinset w ∩ K₁ ⊆ {u, v} := fun t ht => by
          rcases Finset.mem_insert.mp (hw_sub ht) with h1 | ht'
          · simp [h1]
          · rcases Finset.mem_insert.mp ht' with h1 | ht''
            · simp [h1]
            · exact absurd ((Finset.mem_singleton.mp ht'') ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1) (fun h => hyw_adj h.symm)
        have hy2 := hmin2 y hyK; have hw2 := hmin2 w hwK
        have hy_eq : G.neighborFinset y ∩ K₁ = {u, v} := Finset.eq_of_subset_of_card_le hy_sub2 (by rw [Finset.card_pair huv]; omega)
        have hw_eq : G.neighborFinset w ∩ K₁ = {u, v} := Finset.eq_of_subset_of_card_le hw_sub2 (by rw [Finset.card_pair huv]; omega)
        have hyu_adj : G.Adj y u := (G.mem_neighborFinset y u).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_self u _)).1
        have hyv_adj : G.Adj y v := (G.mem_neighborFinset y v).mp (Finset.mem_inter.mp (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
        have hwu_adj : G.Adj w u := (G.mem_neighborFinset w u).mp (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_self u _)).1
        have hwv_adj : G.Adj w v := (G.mem_neighborFinset w v).mp (Finset.mem_inter.mp (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
        have h3_sub : ({x, y, w} : Finset V) ⊆ insert b A := fun z hz => by
          have hzK : z ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
          have hdz : (G.neighborFinset z ∩ K₁).card ≤ 2 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · rw [hx2]
            · rw [hy_eq, Finset.card_pair huv]
            · rw [hw_eq, Finset.card_pair huv]
          have hd := hdeg z hzK
          by_cases hzb : z = b
          · exact hzb ▸ Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_contra hzA; rw [if_neg hzA, if_neg hzb] at hd; omega
        have h3c : ({x, y, w} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hyx.symm, hwx.symm]), Finset.card_pair hyw]
        have hc_ins := (Finset.card_le_card h3_sub).trans (Finset.card_insert_le b A)
        have hb_in3 : b ∈ ({x, y, w} : Finset V) := by
          by_contra hb_not
          have hsubA : ({x, y, w} : Finset V) ⊆ A := fun z hz =>
            (Finset.mem_insert.mp (h3_sub hz)).resolve_left (fun h => hb_not (h ▸ hz))
          have := Finset.card_le_card hsubA; omega
        have hA_eq3 : insert b A = {x, y, w} :=
          (Finset.eq_of_subset_of_card_le h3_sub ((Finset.card_insert_le b A).trans (by omega))).symm
        have hbA_not : b ∉ A := fun h => by
          have hc := Finset.card_le_card h3_sub
          rw [Finset.insert_eq_of_mem h, h3c, hA2] at hc; omega
        have hpairA : A = ({x, y, w} : Finset V).erase b := by
          ext z; rw [Finset.mem_erase, ← hA_eq3, Finset.mem_insert]
          exact ⟨fun hz => ⟨fun h => hbA_not (h ▸ hz), Or.inr hz⟩, fun ⟨h1, h2⟩ => h2.resolve_left h1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in3
        rcases hb_in3 with rfl | rfl | rfl
        · have hyA : y ∈ A := by rw [hpairA]; exact Finset.mem_erase.mpr ⟨hyx, by simp⟩
          exact chain5_AB hyK huK hwK hvK hxK hyu hyw hyv hyx hwu.symm huv hux_ne hwv hwx hvx_ne
            hyu_adj hwu_adj.symm hwv_adj hxv.symm hyA rfl
        · have hxA : x ∈ A := by rw [hpairA]; exact Finset.mem_erase.mpr ⟨hyx.symm, by simp⟩
          exact chain5_AB hxK huK hwK hvK hyK hux_ne.symm hwx.symm hvx_ne.symm hyx.symm hwu.symm huv hyu.symm hwv hyw.symm hyv.symm
            hxu hwu_adj.symm hwv_adj hyv_adj.symm hxA rfl
        · have hxA : x ∈ A := by rw [hpairA]; exact Finset.mem_erase.mpr ⟨hwx.symm, by simp⟩
          exact chain5_AB hxK huK hyK hvK hwK hux_ne.symm hyx.symm hvx_ne.symm hwx.symm hyu.symm huv hwu.symm hyv hyw hwv.symm
            hxu hyu_adj.symm hyv_adj hwv_adj.symm hxA rfl

private lemma chain6_to_path6 {G : SimpleGraph V} {K₁ B : Finset V}
    {v0 v1 v2 v3 v4 v5 : V}
    (h0 : v0 ∈ K₁) (h1 : v1 ∈ K₁) (h2 : v2 ∈ K₁) (h3 : v3 ∈ K₁) (h4 : v4 ∈ K₁) (h5 : v5 ∈ K₁)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (hv0B : v0 ∈ B) :
    ∃ p : Fin 6 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 5, G.Adj (p i.castSucc) (p i.succ) := by
  let p : Fin 6 → V := ![v0, v1, v2, v3, v4, v5]
  refine ⟨p, fun a b hab => ?_, fun i => by fin_cases i <;> assumption, hv0B,
    fun i => by fin_cases i <;> simpa [p]⟩
  fin_cases a <;> fin_cases b <;> dsimp [p] at hab
  all_goals first | rfl | exact absurd hab ‹_› | exact absurd hab.symm ‹_›

lemma comp6_ham_from_B {G : SimpleGraph V} [DecidableRel G.Adj]
    (K₁ B : Finset V) (hK6 : K₁.card = 6)
    (hKconn : (G.induce (K₁ : Set V)).Connected)
    (hBsub : B ⊆ K₁) (hBne : B.Nonempty) (hB3 : B.card ≤ 3)
    (hdeg : ∀ v ∈ K₁, (if v ∈ B then 2 else 3) ≤ (G.neighborFinset v ∩ K₁).card) :
    ∃ p : Fin 6 → V, Function.Injective p ∧ (∀ i, p i ∈ K₁) ∧ p 0 ∈ B ∧
      ∀ i : Fin 5, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  by_contra hno
  have hmin2 : ∀ v ∈ K₁, 2 ≤ (G.neighborFinset v ∩ K₁).card := fun v hv => by
    have hd := hdeg v hv; split_ifs at hd <;> omega
  have h5_no : ∀ (a b c d e : V),
      a ∈ K₁ → b ∈ K₁ → c ∈ K₁ → d ∈ K₁ → e ∈ K₁ →
      a ≠ b → a ≠ c → a ≠ d → a ≠ e →
      b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → a ∈ B → False := by
    intro a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde eab ebc ecd ede haB
    have hrem1 : (((((K₁.erase a).erase b).erase c).erase d).erase e).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hde.symm, Finset.mem_erase.mpr ⟨hce.symm,
          Finset.mem_erase.mpr ⟨hbe.symm, Finset.mem_erase.mpr ⟨hae.symm, he⟩⟩⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm,
          Finset.mem_erase.mpr ⟨had.symm, hd⟩⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha, hK6]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hrem1
    have hx_mem : x ∈ ((((K₁.erase a).erase b).erase c).erase d).erase e := hx_eq ▸ Finset.mem_singleton_self x
    have hxe : x ≠ e := (Finset.mem_erase.mp hx_mem).1
    have hxd : x ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
    have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2).1
    have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2).2).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2).2).2).1
    have hxK : x ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2).2).2).2
    have hKeq : K₁ = {a, b, c, d, e, x} := by
      refine (Finset.eq_of_subset_of_card_le (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) ?_).symm
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae, hxa.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe, hxb.symm]),
          Finset.card_insert_of_notMem (by simp [hcd, hce, hxc.symm]),
          Finset.card_insert_of_notMem (by simp [hde, hxd.symm]),
          Finset.card_pair hxe.symm, hK6]
    have hex_no : ¬ G.Adj e x := fun hex =>
      hno (chain6_to_path6 ha hb hc hd he hxK hab hac had hae hxa.symm hbc hbd hbe hxb.symm
        hcd hce hxc.symm hde hxd.symm hxe.symm eab ebc ecd ede hex haB)
    by_cases hea : G.Adj e a
    · have hbx_no : ¬ G.Adj b x := fun hbx =>
        hno (chain6_to_path6 ha he hd hc hb hxK hae had hac hab hxa.symm hde.symm hce.symm hbe.symm hxe.symm
          hcd.symm hbd.symm hxd.symm hbc.symm hxc.symm hxb.symm hea.symm ede.symm ecd.symm ebc.symm hbx haB)
      by_cases hxB : x ∈ B
      · by_cases hxa_adj : G.Adj x a
        · exact hno (chain6_to_path6 hxK ha hb hc hd he hxa hxb hxc hxd hxe hab hac had hae
            hbc hbd hbe hcd hce hde hxa_adj eab ebc ecd ede hxB)
        · have hx_hit : G.Adj x c ∨ G.Adj x d := by
            have := hmin2 x hxK
            by_contra hno'; push Not at hno'
            have hsub : G.neighborFinset x ∩ K₁ ⊆ ∅ := fun w hw => by
              have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
              · exact False.elim (hxa_adj hxw)
              · exact False.elim (hbx_no hxw.symm)
              · exact False.elim (hno'.1 hxw)
              · exact False.elim (hno'.2 hxw)
              · exact False.elim (hex_no hxw.symm)
              · exact False.elim ((G.loopless.irrefl _) hxw)
            have hc0 := Finset.card_le_card hsub; rw [Finset.card_empty] at hc0; omega
          rcases hx_hit with hxc_adj | hxd_adj
          · exact hno (chain6_to_path6 hxK hc hb ha he hd hxc hxb hxa hxe hxd hbc.symm hac.symm hce hcd
              hab.symm hbe hbd hae had hde.symm hxc_adj ebc.symm eab.symm hea.symm ede.symm hxB)
          · exact hno (chain6_to_path6 hxK hd he ha hb hc hxd hxe hxa hxb hxc hde had.symm hbd.symm hcd.symm
              hae.symm hbe.symm hce.symm hab hac hbc hxd_adj ede hea eab ebc hxB)
      · have hxd3 := hdeg x hxK; rw [if_neg hxB] at hxd3
        have hx_all : G.Adj x a ∧ G.Adj x c ∧ G.Adj x d := by
          have hsub : G.neighborFinset x ∩ K₁ ⊆ {a, c, d} := fun w hw => by
            have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
            have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd hxw.symm hbx_no
            · simp
            · simp
            · exact absurd hxw.symm hex_no
            · exact absurd hxw (G.loopless.irrefl _)
          have h3c : ({a, c, d} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]
          have heq : G.neighborFinset x ∩ K₁ = {a, c, d} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [h3c]; omega)
          exact ⟨(G.mem_neighborFinset x a).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self a _)).1,
            (G.mem_neighborFinset x c).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self c _))).1,
            (G.mem_neighborFinset x d).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self d)))).1⟩
        exact hno (chain6_to_path6 ha hb hc hxK hd he hab hac hxa.symm had hae hbc hxb.symm hbd hbe
          hxc.symm hcd hce hxd hxe hde eab ebc hx_all.2.1.symm hx_all.2.2 ede haB)
    · by_cases hxB : x ∈ B
      · by_cases hxa_adj : G.Adj x a
        · exact hno (chain6_to_path6 hxK ha hb hc hd he hxa hxb hxc hxd hxe hab hac had hae
            hbc hbd hbe hcd hce hde hxa_adj eab ebc ecd ede hxB)
        · by_cases hxb_adj : G.Adj x b <;> by_cases hxc_adj : G.Adj x c <;> by_cases hxd_adj : G.Adj x d
          · exact hno (chain6_to_path6 ha hb hxK hc hd he hab hxa.symm hac had hae hxb.symm hbc hbd hbe
              hxc hxd hxe hcd hce hde eab hxb_adj.symm hxc_adj ecd ede haB)
          · exact hno (chain6_to_path6 ha hb hxK hc hd he hab hxa.symm hac had hae hxb.symm hbc hbd hbe
              hxc hxd hxe hcd hce hde eab hxb_adj.symm hxc_adj ecd ede haB)
          · by_cases hec : G.Adj e c
            · exact hno (chain6_to_path6 ha hb hxK hd hc he hab hxa.symm had hac hae hxb.symm hbd hbc hbe
                hxd hxc hxe hcd.symm hde hce eab hxb_adj.symm hxd_adj ecd.symm hec.symm haB)
            · have hebd : G.Adj e b ∧ G.Adj e d := by
                have := hmin2 e he
                have hsub : G.neighborFinset e ∩ K₁ ⊆ {b, d} := fun w hw => by
                  have hew := (G.mem_neighborFinset e w).mp (Finset.mem_inter.mp hw).1
                  have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                  rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact absurd hew hea
                  · simp
                  · exact absurd hew hec
                  · simp
                  · exact absurd hew (G.loopless.irrefl _)
                  · exact absurd hew hex_no
                have heq : G.neighborFinset e ∩ K₁ = {b, d} :=
                  Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hbd]; omega)
                exact ⟨(G.mem_neighborFinset e b).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self b _)).1,
                  (G.mem_neighborFinset e d).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))).1⟩
              by_cases hca : G.Adj c a
              · exact hno (chain6_to_path6 hxK hd he hb hc ha hxd hxe hxb hxc hxa hde hbd.symm hcd.symm had.symm
                  hbe.symm hce.symm hae.symm hbc hab.symm hac.symm hxd_adj ede hebd.1 ebc hca hxB)
              · have he_deg2 : (G.neighborFinset e ∩ K₁).card ≤ 2 := by
                  have hsub : G.neighborFinset e ∩ K₁ ⊆ {b, d} := fun w hw => by
                    have hew := (G.mem_neighborFinset e w).mp (Finset.mem_inter.mp hw).1
                    have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd hew hea
                    · simp
                    · exact absurd hew hec
                    · simp
                    · exact absurd hew (G.loopless.irrefl _)
                    · exact absurd hew hex_no
                  exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hbd)
                have hc_deg2 : (G.neighborFinset c ∩ K₁).card ≤ 2 := by
                  have hsub : G.neighborFinset c ∩ K₁ ⊆ {b, d} := fun w hw => by
                    have hcw := (G.mem_neighborFinset c w).mp (Finset.mem_inter.mp hw).1
                    have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd hcw hca
                    · simp
                    · exact absurd hcw (G.loopless.irrefl _)
                    · simp
                    · exact absurd hcw.symm hec
                    · exact absurd hcw.symm hxc_adj
                  exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hbd)
                have ha_deg2 : (G.neighborFinset a ∩ K₁).card ≤ 2 := by
                  have hsub : G.neighborFinset a ∩ K₁ ⊆ {b, d} := fun w hw => by
                    have haw := (G.mem_neighborFinset a w).mp (Finset.mem_inter.mp hw).1
                    have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
                    rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd haw (G.loopless.irrefl _)
                    · simp
                    · exact absurd haw.symm hca
                    · simp
                    · exact absurd haw.symm hea
                    · exact absurd haw.symm hxa_adj
                  exact (Finset.card_le_card hsub).trans_eq (Finset.card_pair hbd)
                have heB : e ∈ B := by by_contra h; have := hdeg e he; rw [if_neg h] at this; omega
                have hcB : c ∈ B := by by_contra h; have := hdeg c hc; rw [if_neg h] at this; omega
                have haB2 : a ∈ B := by by_contra h; have := hdeg a ha; rw [if_neg h] at this; omega
                have h4sub : ({a, c, e, x} : Finset V) ⊆ B := fun z hz => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl | rfl <;> assumption
                have h4c : ({a, c, e, x} : Finset V).card = 4 := by
                  rw [Finset.card_insert_of_notMem (by simp [hac, hae, hxa.symm]),
                      Finset.card_insert_of_notMem (by simp [hce, hxc.symm]), Finset.card_pair hxe.symm]
                have := Finset.card_le_card h4sub; omega
          · exfalso
            have hsub : G.neighborFinset x ∩ K₁ ⊆ {b} := fun w hw => by
              have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hxw hxa_adj
              · simp
              · exact absurd hxw hxc_adj
              · exact absurd hxw hxd_adj
              · exact absurd hxw.symm hex_no
              · exact absurd hxw (G.loopless.irrefl _)
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton b)
            have := hmin2 x hxK; omega
          · exact hno (chain6_to_path6 ha hb hc hxK hd he hab hac hxa.symm had hae hbc hxb.symm hbd hbe
              hxc.symm hcd hce hxd hxe hde eab ebc hxc_adj.symm hxd_adj ede haB)
          · exfalso
            have hsub : G.neighborFinset x ∩ K₁ ⊆ {c} := fun w hw => by
              have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hxw hxa_adj
              · exact absurd hxw hxb_adj
              · simp
              · exact absurd hxw hxd_adj
              · exact absurd hxw.symm hex_no
              · exact absurd hxw (G.loopless.irrefl _)
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton c)
            have := hmin2 x hxK; omega
          · exfalso
            have hsub : G.neighborFinset x ∩ K₁ ⊆ {d} := fun w hw => by
              have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hxw hxa_adj
              · exact absurd hxw hxb_adj
              · exact absurd hxw hxc_adj
              · simp
              · exact absurd hxw.symm hex_no
              · exact absurd hxw (G.loopless.irrefl _)
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton d)
            have := hmin2 x hxK; omega
          · exfalso
            have hsub : G.neighborFinset x ∩ K₁ ⊆ ∅ := fun w hw => by
              have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
              · exact False.elim (hxa_adj hxw)
              · exact False.elim (hxb_adj hxw)
              · exact False.elim (hxc_adj hxw)
              · exact False.elim (hxd_adj hxw)
              · exact False.elim (hex_no hxw.symm)
              · exact False.elim ((G.loopless.irrefl _) hxw)
            have hc0 := Finset.card_le_card hsub; rw [Finset.card_empty] at hc0; have := hmin2 x hxK; omega
      · have hxd3 := hdeg x hxK; rw [if_neg hxB] at hxd3
        by_cases h1 : G.Adj x a ∧ G.Adj x b
        · exact hno (chain6_to_path6 ha hxK hb hc hd he hxa.symm hab hac had hae hxb hxc hxd hxe
            hbc hbd hbe hcd hce hde h1.1.symm h1.2 ebc ecd ede haB)
        by_cases h2 : G.Adj x b ∧ G.Adj x c
        · exact hno (chain6_to_path6 ha hb hxK hc hd he hab hxa.symm hac had hae hxb.symm hbc hbd hbe
            hxc hxd hxe hcd hce hde eab h2.1.symm h2.2 ecd ede haB)
        by_cases h3 : G.Adj x c ∧ G.Adj x d
        · exact hno (chain6_to_path6 ha hb hc hxK hd he hab hac hxa.symm had hae hbc hxb.symm hbd hbe
            hxc.symm hcd hce hxd hxe hde eab ebc h3.1.symm h3.2 ede haB)
        by_cases hxa_adj : G.Adj x a
        · have hxb_no : ¬ G.Adj x b := fun hxb_adj => h1 ⟨hxa_adj, hxb_adj⟩
          by_cases hxc_adj : G.Adj x c
          · have hxd_no : ¬ G.Adj x d := fun hxd_adj => h3 ⟨hxc_adj, hxd_adj⟩
            have hsub : G.neighborFinset x ∩ K₁ ⊆ {a, c} := fun w hw => by
              have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · exact absurd hxw hxb_no
              · simp
              · exact absurd hxw hxd_no
              · exact absurd hxw.symm hex_no
              · exact absurd hxw (G.loopless.irrefl _)
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hac); omega
          · have hsub : G.neighborFinset x ∩ K₁ ⊆ {a, d} := fun w hw => by
              have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · exact absurd hxw hxb_no
              · exact absurd hxw hxc_adj
              · simp
              · exact absurd hxw.symm hex_no
              · exact absurd hxw (G.loopless.irrefl _)
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair had); omega
        · by_cases hxb_adj : G.Adj x b
          · have hxc_no : ¬ G.Adj x c := fun hxc_adj => h2 ⟨hxb_adj, hxc_adj⟩
            have hsub : G.neighborFinset x ∩ K₁ ⊆ {b, d} := fun w hw => by
              have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hxw hxa_adj
              · simp
              · exact absurd hxw hxc_no
              · simp
              · exact absurd hxw.symm hex_no
              · exact absurd hxw (G.loopless.irrefl _)
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hbd); omega
          · have hsub : G.neighborFinset x ∩ K₁ ⊆ {c, d} := fun w hw => by
              have hxw := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
              have hwK : w ∈ ({a, b, c, d, e, x} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
              rcases hwK with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hxw hxa_adj
              · exact absurd hxw hxb_adj
              · simp
              · simp
              · exact absurd hxw.symm hex_no
              · exact absurd hxw (G.loopless.irrefl _)
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hcd); omega
  have h4_cyc_no : ∀ (a b c d : V),
      a ∈ K₁ → b ∈ K₁ → c ∈ K₁ → d ∈ K₁ →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ∈ B → False := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd eda haB
    have hrem2 : ((((K₁.erase a).erase b).erase c).erase d).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, hd⟩⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha, hK6]
    obtain ⟨w0, w1, hw01, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hw0m : w0 ∈ (((K₁.erase a).erase b).erase c).erase d := by rw [hrem_eq]; simp
    have hw1m : w1 ∈ (((K₁.erase a).erase b).erase c).erase d := by rw [hrem_eq]; simp
    have hw0d : w0 ≠ d := (Finset.mem_erase.mp hw0m).1
    have hw1d : w1 ≠ d := (Finset.mem_erase.mp hw1m).1
    have hw0c : w0 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).1
    have hw1c : w1 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).1
    have hw0b : w0 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).2).1
    have hw1b : w1 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2).1
    have hw0a : w0 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).2).2).1
    have hw1a : w1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2).2).1
    have hw0K : w0 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).2).2).2
    have hw1K : w1 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2).2).2
    have hKeq : K₁ = {a, b, c, d, w0, w1} := by
      refine (Finset.eq_of_subset_of_card_le (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) ?_).symm
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hw0a.symm, hw1a.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd, hw0b.symm, hw1b.symm]),
          Finset.card_insert_of_notMem (by simp [hcd, hw0c.symm, hw1c.symm]),
          Finset.card_insert_of_notMem (by simp [hw0d.symm, hw1d.symm]),
          Finset.card_pair hw01, hK6]
    have hbw : ∀ w ∈ ({w0, w1} : Finset V), ¬ G.Adj b w := fun w hw hbw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h1 | h1
      · rw [h1] at hbw; exact h5_no a d c b w0 ha hd hc hb hw0K had hac hab hw0a.symm hcd.symm hbd.symm hw0d.symm hbc.symm hw0c.symm hw0b.symm
          eda.symm ecd.symm ebc.symm hbw haB
      · rw [h1] at hbw; exact h5_no a d c b w1 ha hd hc hb hw1K had hac hab hw1a.symm hcd.symm hbd.symm hw1d.symm hbc.symm hw1c.symm hw1b.symm
          eda.symm ecd.symm ebc.symm hbw haB
    have hdw : ∀ w ∈ ({w0, w1} : Finset V), ¬ G.Adj d w := fun w hw hdw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h1 | h1
      · rw [h1] at hdw; exact h5_no a b c d w0 ha hb hc hd hw0K hab hac had hw0a.symm hbc hbd hw0b.symm hcd hw0c.symm hw0d.symm
          eab ebc ecd hdw haB
      · rw [h1] at hdw; exact h5_no a b c d w1 ha hb hc hd hw1K hab hac had hw1a.symm hbc hbd hw1b.symm hcd hw1c.symm hw1d.symm
          eab ebc ecd hdw haB
    have hcw : ∀ w ∈ ({w0, w1} : Finset V), ¬ G.Adj c w := fun w hw hcw => by
      have hwK : w ∈ K₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
      have hwa : w ≠ a := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
      have hwb : w ≠ b := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
      have hwc : w ≠ c := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
      have hwd : w ≠ d := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
      by_cases hdB : d ∈ B
      · exact h5_no d a b c w hd ha hb hc hwK had.symm hbd.symm hcd.symm hwd.symm hab hac hwa.symm hbc hwb.symm hwc.symm
          eda eab ebc hcw hdB
      · have hd3 := hdeg d hd; rw [if_neg hdB] at hd3
        have hdb : G.Adj d b := by
          by_contra hno'
          have hsub : G.neighborFinset d ∩ K₁ ⊆ {a, c} := fun z hz => by
            have hdz := (G.mem_neighborFinset d z).mp (Finset.mem_inter.mp hz).1
            have hzK : z ∈ ({a, b, c, d, w0, w1} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
            rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd hdz hno'
            · simp
            · exact absurd hdz (G.loopless.irrefl _)
            · exact absurd hdz (hdw _ (Finset.mem_insert_self _ _))
            · exact absurd hdz (hdw _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hac); omega
        exact h5_no a b d c w ha hb hd hc hwK hab had hac hwa.symm hbd hbc hwb.symm hcd.symm hwd.symm hwc.symm
          eab hdb.symm ecd.symm hcw haB
    have hw0_eq : G.neighborFinset w0 ∩ K₁ = {a, w1} := by
      have hsub : G.neighborFinset w0 ∩ K₁ ⊆ {a, w1} := fun z hz => by
        have h0z := (G.mem_neighborFinset w0 z).mp (Finset.mem_inter.mp hz).1
        have hzK : z ∈ ({a, b, c, d, w0, w1} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
        rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact absurd h0z.symm (hbw w0 (by simp))
        · exact absurd h0z.symm (hcw w0 (by simp))
        · exact absurd h0z.symm (hdw w0 (by simp))
        · exact absurd h0z (G.loopless.irrefl _)
        · simp
      have h2 := hmin2 w0 hw0K
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hw1a.symm]; omega)
    have hw1_eq : G.neighborFinset w1 ∩ K₁ = {a, w0} := by
      have hsub : G.neighborFinset w1 ∩ K₁ ⊆ {a, w0} := fun z hz => by
        have h1z := (G.mem_neighborFinset w1 z).mp (Finset.mem_inter.mp hz).1
        have hzK : z ∈ ({a, b, c, d, w0, w1} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
        rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact absurd h1z.symm (hbw w1 (by simp))
        · exact absurd h1z.symm (hcw w1 (by simp))
        · exact absurd h1z.symm (hdw w1 (by simp))
        · simp
        · exact absurd h1z (G.loopless.irrefl _)
      have h2 := hmin2 w1 hw1K
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hw0a.symm]; omega)
    have hw0B : w0 ∈ B := by
      by_contra h; have := hdeg w0 hw0K; rw [if_neg h, hw0_eq, Finset.card_pair hw1a.symm] at this; omega
    have hw01_adj : G.Adj w0 w1 :=
      (G.mem_neighborFinset w0 w1).mp (Finset.mem_inter.mp (hw0_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w1))).1
    have hw1a_adj : G.Adj w1 a :=
      (G.mem_neighborFinset w1 a).mp (Finset.mem_inter.mp (hw1_eq ▸ Finset.mem_insert_self a _)).1
    exact hno (chain6_to_path6 hw0K hw1K ha hb hc hd hw01 hw0a hw0b hw0c hw0d hw1a hw1b hw1c hw1d
      hab hac had hbc hbd hcd hw01_adj hw1a_adj eab ebc ecd hw0B)
  have h4_no : ∀ (a b c d : V),
      a ∈ K₁ → b ∈ K₁ → c ∈ K₁ → d ∈ K₁ →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d → a ∈ B → False := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd haB
    by_cases eda : G.Adj d a
    · exact h4_cyc_no a b c d ha hb hc hd hab hac had hbc hbd hcd eab ebc ecd eda haB
    · have hrem2 : ((((K₁.erase a).erase b).erase c).erase d).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, hd⟩⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
            Finset.card_erase_of_mem ha, hK6]
      obtain ⟨w0, w1, hw01, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      have hw0m : w0 ∈ (((K₁.erase a).erase b).erase c).erase d := by rw [hrem_eq]; simp
      have hw1m : w1 ∈ (((K₁.erase a).erase b).erase c).erase d := by rw [hrem_eq]; simp
      have hw0d : w0 ≠ d := (Finset.mem_erase.mp hw0m).1
      have hw1d : w1 ≠ d := (Finset.mem_erase.mp hw1m).1
      have hw0c : w0 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).1
      have hw1c : w1 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).1
      have hw0b : w0 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).2).1
      have hw1b : w1 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2).1
      have hw0a : w0 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).2).2).1
      have hw1a : w1 ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2).2).1
      have hw0K : w0 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).2).2).2
      have hw1K : w1 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2).2).2
      have hKeq : K₁ = {a, b, c, d, w0, w1} := by
        refine (Finset.eq_of_subset_of_card_le (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) ?_).symm
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hw0a.symm, hw1a.symm]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd, hw0b.symm, hw1b.symm]),
            Finset.card_insert_of_notMem (by simp [hcd, hw0c.symm, hw1c.symm]),
            Finset.card_insert_of_notMem (by simp [hw0d.symm, hw1d.symm]),
            Finset.card_pair hw01, hK6]
      have hdw0 : ¬ G.Adj d w0 := fun h => h5_no a b c d w0 ha hb hc hd hw0K hab hac had hw0a.symm hbc hbd hw0b.symm hcd hw0c.symm hw0d.symm eab ebc ecd h haB
      have hdw1 : ¬ G.Adj d w1 := fun h => h5_no a b c d w1 ha hb hc hd hw1K hab hac had hw1a.symm hbc hbd hw1b.symm hcd hw1c.symm hw1d.symm eab ebc ecd h haB
      have hd_eq : G.neighborFinset d ∩ K₁ = {b, c} := by
        have hsub : G.neighborFinset d ∩ K₁ ⊆ {b, c} := fun z hz => by
          have hdz := (G.mem_neighborFinset d z).mp (Finset.mem_inter.mp hz).1
          have hzK : z ∈ ({a, b, c, d, w0, w1} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
          rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hdz eda
          · simp
          · simp
          · exact absurd hdz (G.loopless.irrefl _)
          · exact absurd hdz hdw0
          · exact absurd hdz hdw1
        have := hmin2 d hd
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hbc]; omega)
      have edb : G.Adj d b := (G.mem_neighborFinset d b).mp (Finset.mem_inter.mp (hd_eq ▸ Finset.mem_insert_self b _)).1
      have hca_no : ¬ G.Adj c a := fun hca => h4_cyc_no a b d c ha hb hd hc hab had hac hbd hbc hcd.symm eab edb.symm ecd.symm hca haB
      have hcw0 : ¬ G.Adj c w0 := fun h => h5_no a b d c w0 ha hb hd hc hw0K hab had hac hw0a.symm hbd hbc hw0b.symm hcd.symm hw0d.symm hw0c.symm eab edb.symm ecd.symm h haB
      have hcw1 : ¬ G.Adj c w1 := fun h => h5_no a b d c w1 ha hb hd hc hw1K hab had hac hw1a.symm hbd hbc hw1b.symm hcd.symm hw1d.symm hw1c.symm eab edb.symm ecd.symm h haB
      have hc_eq : G.neighborFinset c ∩ K₁ = {b, d} := by
        have hsub : G.neighborFinset c ∩ K₁ ⊆ {b, d} := fun z hz => by
          have hcz := (G.mem_neighborFinset c z).mp (Finset.mem_inter.mp hz).1
          have hzK : z ∈ ({a, b, c, d, w0, w1} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
          rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hcz hca_no
          · simp
          · exact absurd hcz (G.loopless.irrefl _)
          · simp
          · exact absurd hcz hcw0
          · exact absurd hcz hcw1
        have := hmin2 c hc
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hbd]; omega)
      have hdB : d ∈ B := by by_contra h; have := hdeg d hd; rw [if_neg h, hd_eq, Finset.card_pair hbc] at this; omega
      have hcB : c ∈ B := by by_contra h; have := hdeg c hc; rw [if_neg h, hc_eq, Finset.card_pair hbd] at this; omega
      have hB_eq3 : B = {a, c, d} := by
        refine (Finset.eq_of_subset_of_card_le (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption) ?_).symm
        rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]; exact hB3
      have hw0nB : w0 ∉ B := fun h => by rw [hB_eq3] at h; simp [hw0a, hw0c, hw0d] at h
      have hw1nB : w1 ∉ B := fun h => by rw [hB_eq3] at h; simp [hw1a, hw1c, hw1d] at h
      have hw0_all : G.Adj w0 b ∧ G.Adj w0 w1 := by
        have h3 := hdeg w0 hw0K; rw [if_neg hw0nB] at h3
        have hsub : G.neighborFinset w0 ∩ K₁ ⊆ {a, b, w1} := fun z hz => by
          have h0z := (G.mem_neighborFinset w0 z).mp (Finset.mem_inter.mp hz).1
          have hzK : z ∈ ({a, b, c, d, w0, w1} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
          rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd h0z.symm hcw0
          · exact absurd h0z.symm hdw0
          · exact absurd h0z (G.loopless.irrefl _)
          · simp
        have h3c : ({a, b, w1} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hw1a.symm]), Finset.card_pair hw1b.symm]
        have heq : G.neighborFinset w0 ∩ K₁ = {a, b, w1} := Finset.eq_of_subset_of_card_le hsub (by rw [h3c]; omega)
        exact ⟨(G.mem_neighborFinset w0 b).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))).1,
          (G.mem_neighborFinset w0 w1).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w1)))).1⟩
      have hw1a_adj : G.Adj w1 a := by
        have h3 := hdeg w1 hw1K; rw [if_neg hw1nB] at h3
        have hsub : G.neighborFinset w1 ∩ K₁ ⊆ {a, b, w0} := fun z hz => by
          have h1z := (G.mem_neighborFinset w1 z).mp (Finset.mem_inter.mp hz).1
          have hzK : z ∈ ({a, b, c, d, w0, w1} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
          rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd h1z.symm hcw1
          · exact absurd h1z.symm hdw1
          · simp
          · exact absurd h1z (G.loopless.irrefl _)
        have h3c : ({a, b, w0} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hw0a.symm]), Finset.card_pair hw0b.symm]
        have heq : G.neighborFinset w1 ∩ K₁ = {a, b, w0} := Finset.eq_of_subset_of_card_le hsub (by rw [h3c]; omega)
        exact (G.mem_neighborFinset w1 a).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self a _)).1
      exact hno (chain6_to_path6 hd hc hb hw0K hw1K ha hcd.symm hbd.symm hw0d.symm hw1d.symm had.symm
        hbc.symm hw0c.symm hw1c.symm hac.symm hw0b.symm hw1b.symm hab.symm hw01 hw0a hw1a
        ecd.symm ebc.symm hw0_all.1.symm hw0_all.2 hw1a_adj hdB)
  obtain ⟨b0, hb0B⟩ := hBne
  have hb0K : b0 ∈ K₁ := hBsub hb0B
  have hb0_2 := hmin2 b0 hb0K
  obtain ⟨q1, hq1_in⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset b0 ∩ K₁).card)
  have eb01 : G.Adj b0 q1 := (G.mem_neighborFinset b0 q1).mp (Finset.mem_inter.mp hq1_in).1
  have hq1K : q1 ∈ K₁ := (Finset.mem_inter.mp hq1_in).2
  have hb01 : b0 ≠ q1 := eb01.ne
  have hq1_2 := hmin2 q1 hq1K
  have hq1_er : 1 ≤ ((G.neighborFinset q1 ∩ K₁).erase b0).card := by
    have := Finset.pred_card_le_card_erase (s := G.neighborFinset q1 ∩ K₁) (a := b0); omega
  obtain ⟨q2, hq2_in⟩ := Finset.card_pos.mp hq1_er
  have hq2b0 : q2 ≠ b0 := (Finset.mem_erase.mp hq2_in).1
  have eq12 : G.Adj q1 q2 := (G.mem_neighborFinset q1 q2).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hq2_in).2).1
  have hq2K : q2 ∈ K₁ := (Finset.mem_inter.mp (Finset.mem_erase.mp hq2_in).2).2
  have hq12 : q1 ≠ q2 := eq12.ne
  have hrem3 : (((K₁.erase b0).erase q1).erase q2).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq12.symm, Finset.mem_erase.mpr ⟨hq2b0, hq2K⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb01.symm, hq1K⟩),
        Finset.card_erase_of_mem hb0K, hK6]
  obtain ⟨w0, w1, w2, hw01, hw02, hw12, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
  have hw0m : w0 ∈ ((K₁.erase b0).erase q1).erase q2 := by rw [hrem_eq]; simp
  have hw1m : w1 ∈ ((K₁.erase b0).erase q1).erase q2 := by rw [hrem_eq]; simp
  have hw2m : w2 ∈ ((K₁.erase b0).erase q1).erase q2 := by rw [hrem_eq]; simp
  have hw0q2 : w0 ≠ q2 := (Finset.mem_erase.mp hw0m).1
  have hw1q2 : w1 ≠ q2 := (Finset.mem_erase.mp hw1m).1
  have hw2q2 : w2 ≠ q2 := (Finset.mem_erase.mp hw2m).1
  have hw0q1 : w0 ≠ q1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).1
  have hw1q1 : w1 ≠ q1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).1
  have hw2q1 : w2 ≠ q1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2m).2).1
  have hw0b0 : w0 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).2).1
  have hw1b0 : w1 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2).1
  have hw2b0 : w2 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw2m).2).2).1
  have hw0K : w0 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw0m).2).2).2
  have hw1K : w1 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1m).2).2).2
  have hw2K : w2 ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw2m).2).2).2
  have hKeq : K₁ = {b0, q1, q2, w0, w1, w2} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hb01, hq2b0.symm, hw0b0.symm, hw1b0.symm, hw2b0.symm]),
        Finset.card_insert_of_notMem (by simp [hq12, hw0q1.symm, hw1q1.symm, hw2q1.symm]),
        Finset.card_insert_of_notMem (by simp [hw0q2.symm, hw1q2.symm, hw2q2.symm]),
        Finset.card_insert_of_notMem (by simp [hw01, hw02]), Finset.card_pair hw12, hK6]
  have hq2w0 : ¬ G.Adj q2 w0 := fun h => h4_no b0 q1 q2 w0 hb0K hq1K hq2K hw0K hb01 hq2b0.symm hw0b0.symm hq12 hw0q1.symm hw0q2.symm eb01 eq12 h hb0B
  have hq2w1 : ¬ G.Adj q2 w1 := fun h => h4_no b0 q1 q2 w1 hb0K hq1K hq2K hw1K hb01 hq2b0.symm hw1b0.symm hq12 hw1q1.symm hw1q2.symm eb01 eq12 h hb0B
  have hq2w2 : ¬ G.Adj q2 w2 := fun h => h4_no b0 q1 q2 w2 hb0K hq1K hq2K hw2K hb01 hq2b0.symm hw2b0.symm hq12 hw2q1.symm hw2q2.symm eb01 eq12 h hb0B
  have hq2_eq : G.neighborFinset q2 ∩ K₁ = {b0, q1} := by
    have hsub : G.neighborFinset q2 ∩ K₁ ⊆ {b0, q1} := fun z hz => by
      have h2z := (G.mem_neighborFinset q2 z).mp (Finset.mem_inter.mp hz).1
      have hzK : z ∈ ({b0, q1, q2, w0, w1, w2} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
      rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd h2z (G.loopless.irrefl _)
      · exact absurd h2z hq2w0
      · exact absurd h2z hq2w1
      · exact absurd h2z hq2w2
    have := hmin2 q2 hq2K
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hb01]; omega)
  have eb02 : G.Adj b0 q2 := ((G.mem_neighborFinset q2 b0).mp (Finset.mem_inter.mp (hq2_eq ▸ Finset.mem_insert_self b0 _)).1).symm
  have hq1w0 : ¬ G.Adj q1 w0 := fun h => h4_no b0 q2 q1 w0 hb0K hq2K hq1K hw0K hq2b0.symm hb01 hw0b0.symm hq12.symm hw0q2.symm hw0q1.symm eb02 eq12.symm h hb0B
  have hq1w1 : ¬ G.Adj q1 w1 := fun h => h4_no b0 q2 q1 w1 hb0K hq2K hq1K hw1K hq2b0.symm hb01 hw1b0.symm hq12.symm hw1q2.symm hw1q1.symm eb02 eq12.symm h hb0B
  have hq1w2 : ¬ G.Adj q1 w2 := fun h => h4_no b0 q2 q1 w2 hb0K hq2K hq1K hw2K hq2b0.symm hb01 hw2b0.symm hq12.symm hw2q2.symm hw2q1.symm eb02 eq12.symm h hb0B
  have hq1_eq : G.neighborFinset q1 ∩ K₁ = {b0, q2} := by
    have hsub : G.neighborFinset q1 ∩ K₁ ⊆ {b0, q2} := fun z hz => by
      have h1z := (G.mem_neighborFinset q1 z).mp (Finset.mem_inter.mp hz).1
      have hzK : z ∈ ({b0, q1, q2, w0, w1, w2} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
      rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd h1z (G.loopless.irrefl _)
      · simp
      · exact absurd h1z hq1w0
      · exact absurd h1z hq1w1
      · exact absurd h1z hq1w2
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hq2b0.symm]; omega)
  have hq1B : q1 ∈ B := by by_contra h; have := hdeg q1 hq1K; rw [if_neg h, hq1_eq, Finset.card_pair hq2b0.symm] at this; omega
  have hq2B : q2 ∈ B := by by_contra h; have := hdeg q2 hq2K; rw [if_neg h, hq2_eq, Finset.card_pair hb01] at this; omega
  have hB_eq3 : B = {b0, q1, q2} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hb01, hq2b0.symm]), Finset.card_pair hq12]; exact hB3
  have hw0nB : w0 ∉ B := fun h => by rw [hB_eq3] at h; simp [hw0b0, hw0q1, hw0q2] at h
  have hw1nB : w1 ∉ B := fun h => by rw [hB_eq3] at h; simp [hw1b0, hw1q1, hw1q2] at h
  have hw0_all : G.Adj b0 w0 ∧ G.Adj w0 w1 := by
    have h3 := hdeg w0 hw0K; rw [if_neg hw0nB] at h3
    have hsub : G.neighborFinset w0 ∩ K₁ ⊆ {b0, w1, w2} := fun z hz => by
      have h0z := (G.mem_neighborFinset w0 z).mp (Finset.mem_inter.mp hz).1
      have hzK : z ∈ ({b0, q1, q2, w0, w1, w2} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
      rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd h0z.symm hq1w0
      · exact absurd h0z.symm hq2w0
      · exact absurd h0z (G.loopless.irrefl _)
      · simp
      · simp
    have h3c : ({b0, w1, w2} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hw1b0.symm, hw2b0.symm]), Finset.card_pair hw12]
    have heq : G.neighborFinset w0 ∩ K₁ = {b0, w1, w2} := Finset.eq_of_subset_of_card_le hsub (by rw [h3c]; omega)
    exact ⟨((G.mem_neighborFinset w0 b0).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self b0 _)).1).symm,
      (G.mem_neighborFinset w0 w1).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w1 _))).1⟩
  have hw12_adj : G.Adj w1 w2 := by
    have h3 := hdeg w1 hw1K; rw [if_neg hw1nB] at h3
    have hsub : G.neighborFinset w1 ∩ K₁ ⊆ {b0, w0, w2} := fun z hz => by
      have h1z := (G.mem_neighborFinset w1 z).mp (Finset.mem_inter.mp hz).1
      have hzK : z ∈ ({b0, q1, q2, w0, w1, w2} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
      rcases hzK with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · exact absurd h1z.symm hq1w1
      · exact absurd h1z.symm hq2w1
      · simp
      · exact absurd h1z (G.loopless.irrefl _)
      · simp
    have h3c : ({b0, w0, w2} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hw0b0.symm, hw2b0.symm]), Finset.card_pair hw02]
    have heq : G.neighborFinset w1 ∩ K₁ = {b0, w0, w2} := Finset.eq_of_subset_of_card_le hsub (by rw [h3c]; omega)
    exact (G.mem_neighborFinset w1 w2).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)))).1
  exact hno (chain6_to_path6 hq1K hq2K hb0K hw0K hw1K hw2K hq12 hb01.symm hw0q1.symm hw1q1.symm hw2q1.symm
    hq2b0 hw0q2.symm hw1q2.symm hw2q2.symm hw0b0.symm hw1b0.symm hw2b0.symm hw01 hw02 hw12
    eq12 eb02.symm hw0_all.1 hw0_all.2 hw12_adj hq1B)

/- ## Section 2: Cut-Component Decomposition & `k = 4` Closure (`h11k_k4`) -/

lemma sum_inter_adj_eq {G : SimpleGraph V} [DecidableRel G.Adj] (S T : Finset V) :
    ∑ s ∈ S, (G.neighborFinset s ∩ T).card = ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
  have h1 : ∀ s ∈ S, (G.neighborFinset s ∩ T).card = ∑ v ∈ T, if G.Adj s v then 1 else 0 := fun s _ => by
    rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]
  have h2 : ∀ v ∈ T, (G.neighborFinset v ∩ S).card = ∑ s ∈ S, if G.Adj v s then 1 else 0 := fun v _ => by
    rw [← Finset.card_filter]; congr 1; ext s; simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ => by simp [adj_comm]

lemma cut_comps_props {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hSne : S.Nonempty)
    (f : {v : V // v ∈ C1 \ S} → Fin (S.card + 1)) (hf : Function.Surjective f)
    (hno : ∀ a b : {v : V // v ∈ C1 \ S}, G.Adj a.1 b.1 → f a = f b) :
    ∃ comps : Finset (Finset V),
      (∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
        (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
        (∃ s ∈ S, ∃ y ∈ K, G.Adj s y)) ∧
      (∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2) ∧
      comps.biUnion id = C1 \ S ∧
      ∑ K ∈ comps, K.card = 9 - S.card ∧
      S.card + 1 ≤ comps.card := by
  classical
  let CS := C1 \ S
  let H := G.induce (CS : Set V)
  let compOf : V → Finset V := fun v =>
    CS.filter (fun w => ∃ (hv : v ∈ CS) (hw : w ∈ CS), H.Reachable ⟨v, hv⟩ ⟨w, hw⟩)
  let comps : Finset (Finset V) := CS.image compOf
  have hmem_compOf : ∀ {v w : V} (hv : v ∈ CS), (w ∈ compOf v ↔ ∃ hw : w ∈ CS, H.Reachable ⟨v, hv⟩ ⟨w, hw⟩) := by
    intro v w hv; simp only [compOf, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hw', hr⟩ => ⟨hw', hr⟩, fun ⟨hw, hr⟩ => ⟨hw, hv, hw, hr⟩⟩
  have hself : ∀ {v : V} (hv : v ∈ CS), v ∈ compOf v := fun hv =>
    (hmem_compOf hv).mpr ⟨hv, SimpleGraph.Reachable.refl _⟩
  have heq_of_mem : ∀ {v w : V} (hv : v ∈ CS) (hw : w ∈ compOf v), compOf w = compOf v := by
    intro v w hv hw
    obtain ⟨hwCS, hr⟩ := (hmem_compOf hv).mp hw
    ext x; rw [hmem_compOf hwCS, hmem_compOf hv]
    exact ⟨fun ⟨hx, hr2⟩ => ⟨hx, hr.trans hr2⟩, fun ⟨hx, hr2⟩ => ⟨hx, hr.symm.trans hr2⟩⟩
  have hf_const : ∀ {a b : {v : V // v ∈ CS}}, H.Reachable a b → f a = f b := by
    intro a b ⟨p⟩
    induction p with
    | nil => rfl
    | @cons x y z hadj rest ih => exact (hno x y hadj).trans ih
  have hS_lt_comps : S.card + 1 ≤ comps.card := by
    let g : Fin (S.card + 1) → Finset V := fun i =>
      compOf (Classical.choose (hf i)).1
    have hg_mem : ∀ i, g i ∈ comps := fun i =>
      Finset.mem_image_of_mem compOf (Classical.choose (hf i)).2
    have hg_inj : Function.Injective g := fun i j hij => by
      let vi := Classical.choose (hf i)
      let vj := Classical.choose (hf j)
      have hvi_eq : f vi = i := Classical.choose_spec (hf i)
      have hvj_eq : f vj = j := Classical.choose_spec (hf j)
      have hvj_in : vj.1 ∈ compOf vi.1 := by
        change compOf (Classical.choose (hf i)).1 = compOf (Classical.choose (hf j)).1 at hij
        change (Classical.choose (hf j)).1 ∈ compOf (Classical.choose (hf i)).1
        rw [hij]; exact hself vj.2
      obtain ⟨_, hr⟩ := (hmem_compOf vi.2).mp hvj_in
      rw [← hvi_eq, ← hvj_eq]; exact hf_const hr
    have hsub : Finset.univ.image g ⊆ comps := Finset.image_subset_iff.mpr fun i _ => hg_mem i
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hcomp_props : ∀ K ∈ comps, K ⊆ CS ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ CS, G.Adj v w → w ∈ K) := by
    intro K hK
    obtain ⟨v0, hv0CS, rfl⟩ := Finset.mem_image.mp hK
    have hsub : compOf v0 ⊆ CS := Finset.filter_subset _ _
    have hne : (compOf v0).Nonempty := ⟨v0, hself hv0CS⟩
    have hcl : ∀ v ∈ compOf v0, ∀ w ∈ CS, G.Adj v w → w ∈ compOf v0 := fun v hv w hw hvw => by
      obtain ⟨hvCS, hr⟩ := (hmem_compOf hv0CS).mp hv
      exact (hmem_compOf hv0CS).mpr ⟨hw, hr.trans (SimpleGraph.Adj.reachable hvw)⟩
    have hconn : (G.induce (compOf v0 : Set V)).Connected := by
      haveI : Nonempty (compOf v0 : Set V) := ⟨⟨v0, hself hv0CS⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨hxCS, hrx⟩ := (hmem_compOf hv0CS).mp x.2
      obtain ⟨hyCS, hry⟩ := (hmem_compOf hv0CS).mp y.2
      obtain ⟨p⟩ := hrx.symm.trans hry
      have hwalk : ∀ {a b : (CS : Set V)} (w : H.Walk a b)
          (ha : a.1 ∈ compOf v0) (hb : b.1 ∈ compOf v0),
          (G.induce (compOf v0 : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b w ha hb
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q r hadj _ ih =>
          have hqK : q.1 ∈ compOf v0 := hcl p.1 ha q.1 q.2 hadj
          exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (by exact hadj)) (ih hqK hb)
      exact hwalk p x.2 y.2
    exact ⟨hsub, hne, hconn, hcl⟩
  have hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2 := by
    intro K1 hK1 K2 hK2 hne
    obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hK1
    obtain ⟨v2, hv2, rfl⟩ := Finset.mem_image.mp hK2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((heq_of_mem hv1 hx1).symm.trans (heq_of_mem hv2 hx2))
  have hbiU : comps.biUnion id = CS := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, comps, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hx⟩ => Finset.filter_subset _ _ hx,
      fun hx => ⟨compOf x, ⟨x, hx, rfl⟩, hself hx⟩⟩
  have hsum : ∑ K ∈ comps, K.card = 9 - S.card := by
    have hc : (comps.biUnion id).card = ∑ K ∈ comps, K.card :=
      Finset.card_biUnion (fun K1 h1 K2 h2 hne => hdisj K1 h1 K2 h2 hne)
    rw [← hc, hbiU, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1]
  have hhitS : ∀ K ∈ comps, ∃ s ∈ S, ∃ y ∈ K, G.Adj s y := by
    intro K hK
    obtain ⟨hKsub, hKne, _, hKcl⟩ := hcomp_props K hK
    have hK_lt_comps : 1 < comps.card := by
      have := Finset.card_pos.mpr hSne; omega
    obtain ⟨K2, hK2, hne⟩ := Finset.exists_mem_ne hK_lt_comps K
    obtain ⟨y2, hy2⟩ := (hcomp_props K2 hK2).2.1
    have hy2CS : y2 ∈ CS := (hcomp_props K2 hK2).1 hy2
    have hy2nK : y2 ∉ K := fun h => Finset.disjoint_left.mp (hdisj K hK K2 hK2 hne.symm) h hy2
    exact isConnectedSet_sub_closed hres.2.2.1 hSsub hKsub hKne hKcl ⟨y2, Finset.mem_sdiff.mpr ⟨hy2CS, hy2nK⟩⟩
  refine ⟨comps, fun K hK => ?_, hdisj, hbiU, hsum, hS_lt_comps⟩
  obtain ⟨h1, h2, h3, h4⟩ := hcomp_props K hK
  exact ⟨h1, h2, h3, h4, hhitS K hK⟩

lemma h11k_k4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS4 : S.card = 4)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hbiU : comps.biUnion id = C1 \ S)
    (hsum : ∑ K ∈ comps, K.card = 9 - S.card)
    (hge : S.card + 1 ≤ comps.card) :
    RuleB_loc G u C1 ∨ RuleC_loc G u C1 := by
  classical
  by_contra hno; rw [not_or] at hno; obtain ⟨hRB, hRC⟩ := hno
  let A := G.neighborFinset u ∩ C1
  let F := C1 \ S
  have hF5 : F.card = 5 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS4]
  have hF_disj_S : Disjoint F S := Finset.sdiff_disjoint
  have hFS_eq : F ∪ S = C1 := Finset.sdiff_union_of_subset hSsub
  have hA_subC : A ⊆ C1 := Finset.inter_subset_right
  have hK1 : ∀ K ∈ comps, K.card = 1 := by
    have hge1 : ∀ K ∈ comps, 1 ≤ K.card := fun K hK => Finset.card_pos.mpr (hcomps K hK).2.1
    by_contra hno'; push Not at hno'
    obtain ⟨K0, hK0, hne1⟩ := hno'
    have hge2 : 2 ≤ K0.card := by have := hge1 K0 hK0; omega
    have hsum_er : ∑ K ∈ comps.erase K0, 1 ≤ ∑ K ∈ comps.erase K0, K.card :=
      Finset.sum_le_sum fun K hK => hge1 K (Finset.mem_erase.mp hK).2
    have hsplit : ∑ K ∈ comps, K.card = K0.card + ∑ K ∈ comps.erase K0, K.card :=
      (Finset.add_sum_erase comps Finset.card hK0).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem hK0, smul_eq_mul, mul_one] at hsum_er
    omega
  have hFindep : ∀ v ∈ F, ∀ w ∈ F, ¬ G.Adj v w := fun v hv w hw hvw => by
    have hv_bi : v ∈ comps.biUnion id := hbiU ▸ hv
    obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv_bi
    have hwK : w ∈ K := (hcomps K hK).2.2.2.1 v hvK w hw hvw
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hK1 K hK)
    rw [hx] at hvK hwK; rw [Finset.mem_singleton.mp hvK, Finset.mem_singleton.mp hwK] at hvw
    exact (G.loopless.irrefl _) hvw
  have hN_subS : ∀ v ∈ F, G.neighborFinset v ∩ C1 ⊆ S := fun v hv w hw => by
    obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
    by_contra hwS
    exact hFindep v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) ((G.mem_neighborFinset v w).mp hvw)
  have hdeg_eqS : ∀ v ∈ F, (G.neighborFinset v ∩ S).card = degC G C1 v := fun v hv => by
    congr 1; ext w; simp only [Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hSsub h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hN_subS v hv (Finset.mem_inter.mpr ⟨h1, h2⟩)⟩⟩
  have hsum_edges : ∑ s ∈ S, (G.neighborFinset s ∩ F).card = ∑ v ∈ F, (G.neighborFinset v ∩ S).card :=
    sum_inter_adj_eq S F
  have hsum_ge13 : 13 ≤ ∑ s ∈ S, (G.neighborFinset s ∩ F).card := by
    rw [hsum_edges]
    have hge_v : ∀ v ∈ F, 3 - (if v ∈ A then 1 else 0) ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
      rw [hdeg_eqS v hv]; dsimp [degC]
      have hbd := resid_degC_bounds hres (Finset.mem_sdiff.mp hv).1
      dsimp [degC] at hbd
      by_cases hvA : v ∈ A
      · rw [if_pos hvA]; have := hbd.1; omega
      · rw [if_neg hvA]; have := hbd.2.2.1 hvA; omega
    have hsum1 := Finset.sum_le_sum hge_v
    have hFA : (F ∩ A).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hA2
    have hsum2 : ∑ v ∈ F, (3 - if v ∈ A then 1 else 0) + ∑ v ∈ F, (if v ∈ A then 1 else 0) = 15 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ F, ((3 - if v ∈ A then 1 else 0) + if v ∈ A then 1 else 0)
          = ∑ _v ∈ F, 3 := Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
        _ = 15 := by rw [Finset.sum_const, smul_eq_mul, hF5]
    have hsumA : ∑ v ∈ F, (if v ∈ A then 1 else 0) = (F ∩ A).card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    omega
  have hex_s0 : ∃ s0 ∈ S, 4 ≤ (G.neighborFinset s0 ∩ F).card := by
    by_contra hno'; push Not at hno'
    have hle := Finset.sum_le_sum fun s hs => Nat.le_of_lt_succ (hno' s hs)
    rw [Finset.sum_const, smul_eq_mul, hS4] at hle; omega
  obtain ⟨s0, hs0S, hs0_4⟩ := hex_s0
  let N0 := G.neighborFinset s0 ∩ F
  have hN0_ge4 : 4 ≤ N0.card := hs0_4
  have hN0_le5 : N0.card ≤ 5 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hF5
  have hs0C : s0 ∈ C1 := hSsub hs0S
  have hN0_subF : N0 ⊆ F := Finset.inter_subset_right
  have hN0_subC : N0 ⊆ G.neighborFinset s0 ∩ C1 := fun v hv =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, (Finset.mem_sdiff.mp (hN0_subF hv)).1⟩
  have hs0_notA : s0 ∉ A := by
    intro hs0A
    have hs0_le4 := (resid_degC_bounds hres hs0C).2.2.2 hs0A
    dsimp [degC] at hs0_le4
    have hN0_le : N0.card ≤ (G.neighborFinset s0 ∩ C1).card := Finset.card_le_card hN0_subC
    have hN0_eq4 : N0.card = 4 := by omega
    obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hs0A, hA2] : (A.erase s0).card = 1)
    have ha1A : a1 ∈ A := (Finset.mem_erase.mp (ha1_eq ▸ Finset.mem_singleton_self a1)).2
    have ha1s0 : a1 ≠ s0 := (Finset.mem_erase.mp (ha1_eq ▸ Finset.mem_singleton_self a1)).1
    have hus0 : G.Adj u s0 := (G.mem_neighborFinset u s0).mp (Finset.mem_inter.mp hs0A).1
    have hA_eq2 : A = {s0, a1} := (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair ha1s0.symm, hA2])).symm
    obtain ⟨x, hxN0, hxa1⟩ : ∃ x ∈ N0, x ≠ a1 := by
      have hpos : 0 < (N0.erase a1).card := by
        have := Finset.pred_card_le_card_erase (s := N0) (a := a1); omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩
    have hxF : x ∈ F := hN0_subF hxN0
    have hxC : x ∈ C1 := (Finset.mem_sdiff.mp hxF).1
    have hxs0 : G.Adj s0 x := (G.mem_neighborFinset s0 x).mp (Finset.mem_inter.mp hxN0).1
    have hx_notA : x ∉ A := fun hxA => by
      rw [hA_eq2] at hxA; simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl
      · exact (Finset.mem_sdiff.mp hxF).2 hs0S
      · exact hxa1 rfl
    have hxS3 : 3 ≤ (G.neighborFinset x ∩ S).card := by
      rw [hdeg_eqS x hxF]; have h := (resid_degC_bounds hres hxC).2.2.1 hx_notA; dsimp [degC] at h; exact h
    have hdisj1 : Disjoint N0 (G.neighborFinset x ∩ S) :=
      Disjoint.mono hN0_subF Finset.inter_subset_right hF_disj_S
    have hsubR : N0 ∪ (G.neighborFinset x ∩ S) ⊆
        A ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset x ∩ C1) := fun v hv => by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hN0_subC hv))
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩)
    exact hRC (ruleC_loc_of_sub7 hs0C hxC hus0 hxs0 _ hsubR
      (by rw [Finset.card_union_of_disjoint hdisj1]; omega))
  by_cases hAS : ∃ s1 ∈ S, s1 ∈ A
  · obtain ⟨s1, hs1S, hs1A⟩ := hAS
    have hs10 : s1 ≠ s0 := fun h => hs0_notA (h ▸ hs1A)
    have hs1C : s1 ∈ C1 := hSsub hs1S
    have hus1 : G.Adj u s1 := (G.mem_neighborFinset u s1).mp (Finset.mem_inter.mp hs1A).1
    obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hs1A, hA2] : (A.erase s1).card = 1)
    have ha1A : a1 ∈ A := (Finset.mem_erase.mp (ha1_eq ▸ Finset.mem_singleton_self a1)).2
    have ha1s1 : a1 ≠ s1 := (Finset.mem_erase.mp (ha1_eq ▸ Finset.mem_singleton_self a1)).1
    have ha1C : a1 ∈ C1 := (Finset.mem_inter.mp ha1A).2
    have hua1 : G.Adj u a1 := (G.mem_neighborFinset u a1).mp (Finset.mem_inter.mp ha1A).1
    have hA_eq2 : A = {s1, a1} := (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair ha1s1.symm, hA2])).symm
    have hnotA_S3 : ∀ v ∈ F, v ∉ A → 3 ≤ (G.neighborFinset v ∩ S).card := fun v hv hvA => by
      rw [hdeg_eqS v hv]; have h := (resid_degC_bounds hres (Finset.mem_sdiff.mp hv).1).2.2.1 hvA; dsimp [degC] at h; exact h
    by_cases ha1S : a1 ∈ S
    · have ha10 : a1 ≠ s0 := fun h => hs0_notA (h ▸ ha1A)
      have hF_notA : ∀ v ∈ F, v ∉ A := fun v hv hvA => by
        rw [hA_eq2] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
        rcases hvA with rfl | rfl; exact (Finset.mem_sdiff.mp hv).2 hs1S; exact (Finset.mem_sdiff.mp hv).2 ha1S
      obtain ⟨w, hwN0⟩ := Finset.card_pos.mp (by omega : 0 < N0.card)
      have hwF : w ∈ F := hN0_subF hwN0
      have hwC : w ∈ C1 := (Finset.mem_sdiff.mp hwF).1
      have hws0 : G.Adj w s0 := ((G.mem_neighborFinset s0 w).mp (Finset.mem_inter.mp hwN0).1).symm
      have hwS3 := hnotA_S3 w hwF (hF_notA w hwF)
      have hhit_sa : ∃ t ∈ ({s1, a1} : Finset V), G.Adj w t := by
        by_contra hno'; push Not at hno'
        have hsub : G.neighborFinset w ∩ S ⊆ (S.erase s1).erase a1 := fun z hz => by
          obtain ⟨hwz, hzS⟩ := Finset.mem_inter.mp hz
          have hadj := (G.mem_neighborFinset w z).mp hwz
          exact Finset.mem_erase.mpr ⟨fun h => hno' a1 (by simp) (h ▸ hadj),
            Finset.mem_erase.mpr ⟨fun h => hno' s1 (by simp) (h ▸ hadj), hzS⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha1s1, ha1S⟩),
            Finset.card_erase_of_mem hs1S, hS4] at hc; omega
      obtain ⟨t, ht_in, hwt⟩ := hhit_sa
      have htA : t ∈ A := by rw [hA_eq2]; exact ht_in
      have htS : t ∈ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
        rcases ht_in with rfl | rfl <;> assumption
      have ht0 : t ≠ s0 := fun h => hs0_notA (h ▸ htA)
      have htC : t ∈ C1 := hSsub htS
      have hut : G.Adj u t := (G.mem_neighborFinset u t).mp (Finset.mem_inter.mp htA).1
      by_cases hN0_5 : N0.card = 5
      · have hdisj : Disjoint N0 (G.neighborFinset w ∩ S) :=
          Disjoint.mono hN0_subF Finset.inter_subset_right hF_disj_S
        have hsub : N0 ∪ (G.neighborFinset w ∩ S) ⊆
            (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w ∩ C1) ∪ (G.neighborFinset t ∩ C1) := fun v hv => by
          rcases Finset.mem_union.mp hv with hv | hv
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hN0_subC hv))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
        exact hRB (ruleB_loc_of_sub hs0C hwC htC hws0.symm hwt ht0.symm _ hsub
          (by rw [if_pos (Or.inr (Or.inr hut)), Finset.card_union_of_disjoint hdisj]; omega))
      · have hN0_4 : N0.card = 4 := by omega
        have hdiff1 : (F \ N0).card = 1 := by rw [Finset.card_sdiff_of_subset hN0_subF, hF5, hN0_4]
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
        have hxFN : x ∈ F \ N0 := hx_eq ▸ Finset.mem_singleton_self x
        have hxF : x ∈ F := (Finset.mem_sdiff.mp hxFN).1
        have hx_notN0 : x ∉ N0 := (Finset.mem_sdiff.mp hxFN).2
        have hxs0_no : ¬ G.Adj s0 x := fun h => hx_notN0 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 x).mpr h, hxF⟩)
        have hxS3 := hnotA_S3 x hxF (hF_notA x hxF)
        have hx_eqS : G.neighborFinset x ∩ S = S.erase s0 := by
          refine Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr
            ⟨fun h => hxs0_no ((h ▸ (G.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz).1).symm),
              (Finset.mem_inter.mp hz).2⟩) (by rw [Finset.card_erase_of_mem hs0S, hS4]; exact hxS3)
        have hxt : G.Adj t x := ((G.mem_neighborFinset x t).mp (Finset.mem_inter.mp
          (hx_eqS ▸ Finset.mem_erase.mpr ⟨ht0, htS⟩)).1).symm
        have hdisj1 : Disjoint (insert x N0) (G.neighborFinset w ∩ S) :=
          Disjoint.mono (Finset.insert_subset_iff.mpr ⟨hxF, hN0_subF⟩) Finset.inter_subset_right hF_disj_S
        have hsub : insert x N0 ∪ (G.neighborFinset w ∩ S) ⊆
            (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w ∩ C1) ∪ (G.neighborFinset t ∩ C1) := fun v hv => by
          rcases Finset.mem_union.mp hv with hv | hv
          · rcases Finset.mem_insert.mp hv with rfl | hvN
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset t v).mpr hxt, (Finset.mem_sdiff.mp hxF).1⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hN0_subC hvN))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
        exact hRB (ruleB_loc_of_sub hs0C hwC htC hws0.symm hwt ht0.symm _ hsub
          (by rw [if_pos (Or.inr (Or.inr hut)), Finset.card_union_of_disjoint hdisj1,
                Finset.card_insert_of_notMem hx_notN0]; omega))
    · have ha1F : a1 ∈ F := Finset.mem_sdiff.mpr ⟨ha1C, ha1S⟩
      have ha1S2 : 2 ≤ (G.neighborFinset a1 ∩ S).card := by
        rw [hdeg_eqS a1 ha1F]; have h := (resid_degC_bounds hres ha1C).1; dsimp [degC] at h; exact h
      have hM_notA : ∀ v ∈ F, v ≠ a1 → v ∉ A := fun v hv hva1 hvA => by
        rw [hA_eq2] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
        rcases hvA with rfl | rfl; exact (Finset.mem_sdiff.mp hv).2 hs1S; exact hva1 rfl
      by_cases hhit : ∃ w ∈ N0.erase a1, G.Adj w s1
      · obtain ⟨w, hw_er, hws1⟩ := hhit
        have hwa1 : w ≠ a1 := (Finset.mem_erase.mp hw_er).1
        have hwN0 : w ∈ N0 := (Finset.mem_erase.mp hw_er).2
        have hwF : w ∈ F := hN0_subF hwN0
        have hwC : w ∈ C1 := (Finset.mem_sdiff.mp hwF).1
        have hws0 : G.Adj w s0 := ((G.mem_neighborFinset s0 w).mp (Finset.mem_inter.mp hwN0).1).symm
        have hwS3 := hnotA_S3 w hwF (hM_notA w hwF hwa1)
        by_cases hN0_5 : N0.card = 5
        · have hdisj : Disjoint N0 (G.neighborFinset w ∩ S) :=
            Disjoint.mono hN0_subF Finset.inter_subset_right hF_disj_S
          have hsub : N0 ∪ (G.neighborFinset w ∩ S) ⊆
              (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
            rcases Finset.mem_union.mp hv with hv | hv
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hN0_subC hv))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
          exact hRB (ruleB_loc_of_sub hs0C hwC hs1C hws0.symm hws1 hs10.symm _ hsub
            (by rw [if_pos (Or.inr (Or.inr hus1)), Finset.card_union_of_disjoint hdisj]; omega))
        · have hN0_4 : N0.card = 4 := by omega
          have hdiff1 : (F \ N0).card = 1 := by rw [Finset.card_sdiff_of_subset hN0_subF, hF5, hN0_4]
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
          have hxFN : x ∈ F \ N0 := hx_eq ▸ Finset.mem_singleton_self x
          have hxF : x ∈ F := (Finset.mem_sdiff.mp hxFN).1
          have hx_notN0 : x ∉ N0 := (Finset.mem_sdiff.mp hxFN).2
          have hxs0_no : ¬ G.Adj s0 x := fun h => hx_notN0 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 x).mpr h, hxF⟩)
          by_cases hxa1 : x = a1
          · rw [hxa1] at hxF hx_notN0 hxs0_no
            by_cases hs1a1 : G.Adj s1 a1
            · have hdisj : Disjoint (insert a1 N0) (G.neighborFinset w ∩ S) :=
                Disjoint.mono (Finset.insert_subset_iff.mpr ⟨ha1F, hN0_subF⟩) Finset.inter_subset_right hF_disj_S
              have hsub : insert a1 N0 ∪ (G.neighborFinset w ∩ S) ⊆
                  (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
                rcases Finset.mem_union.mp hv with hv | hv
                · rcases Finset.mem_insert.mp hv with rfl | hvN
                  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr hs1a1, ha1C⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hN0_subC hvN))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
              exact hRB (ruleB_loc_of_sub hs0C hwC hs1C hws0.symm hws1 hs10.symm _ hsub
                (by rw [if_pos (Or.inr (Or.inr hus1)), Finset.card_union_of_disjoint hdisj,
                      Finset.card_insert_of_notMem hx_notN0]; omega))
            · have ha1_sub : G.neighborFinset a1 ∩ S ⊆ (S.erase s0).erase s1 := fun z hz => by
                obtain ⟨haz, hzS⟩ := Finset.mem_inter.mp hz
                have hadj := (G.mem_neighborFinset a1 z).mp haz
                exact Finset.mem_erase.mpr ⟨fun h => hs1a1 (h ▸ hadj.symm),
                  Finset.mem_erase.mpr ⟨fun h => hxs0_no (h ▸ hadj.symm), hzS⟩⟩
              have ha1_eqS : G.neighborFinset a1 ∩ S = (S.erase s0).erase s1 :=
                Finset.eq_of_subset_of_card_le ha1_sub (by
                  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs10, hs1S⟩),
                      Finset.card_erase_of_mem hs0S, hS4]; exact ha1S2)
              have hS2_card : ((S.erase s0).erase s1).card = 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs10, hs1S⟩),
                    Finset.card_erase_of_mem hs0S, hS4]
              obtain ⟨s2, s3, hs23, hS2_eq⟩ := Finset.card_eq_two.mp hS2_card
              have hs2_er : s2 ∈ (S.erase s0).erase s1 := by rw [hS2_eq]; simp
              have hs3_er : s3 ∈ (S.erase s0).erase s1 := by rw [hS2_eq]; simp
              have hs21 : s2 ≠ s1 := (Finset.mem_erase.mp hs2_er).1
              have hs31 : s3 ≠ s1 := (Finset.mem_erase.mp hs3_er).1
              have hs20 : s2 ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs2_er).2).1
              have hs30 : s3 ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs3_er).2).1
              have hs2S : s2 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs2_er).2).2
              have hs3S : s3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs3_er).2).2
              have hs2C : s2 ∈ C1 := hSsub hs2S
              have hs3C : s3 ∈ C1 := hSsub hs3S
              have ha1s2 : G.Adj a1 s2 := (G.mem_neighborFinset a1 s2).mp
                (Finset.mem_inter.mp (ha1_eqS ▸ hs2_er)).1
              have ha1s3 : G.Adj a1 s3 := (G.mem_neighborFinset a1 s3).mp
                (Finset.mem_inter.mp (ha1_eqS ▸ hs3_er)).1
              by_cases hs2_3 : 3 ≤ (G.neighborFinset s2 ∩ N0).card
              · have hdisj : Disjoint (G.neighborFinset s2 ∩ N0) {s1, a1, s2, s3} := by
                  rw [Finset.disjoint_right]
                  intro v hv1 hv2
                  have hvF := hN0_subF (Finset.mem_inter.mp hv2).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                  rcases hv1 with rfl | rfl | rfl | rfl
                  · exact (Finset.mem_sdiff.mp hvF).2 hs1S
                  · exact hx_notN0 (Finset.mem_inter.mp hv2).2
                  · exact (Finset.mem_sdiff.mp hvF).2 hs2S
                  · exact (Finset.mem_sdiff.mp hvF).2 hs3S
                have h4c : ({s1, a1, s2, s3} : Finset V).card = 4 :=
                  Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨ha1s1.symm, hs21.symm, hs31.symm⟩) |>.trans
                    (by rw [Finset.card_insert_of_notMem (by
                          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                          exact ⟨fun h => (Finset.mem_sdiff.mp ha1F).2 (h ▸ hs2S),
                                 fun h => (Finset.mem_sdiff.mp ha1F).2 (h ▸ hs3S)⟩),
                        Finset.card_pair hs23])
                have hsub : (G.neighborFinset s2 ∩ N0) ∪ {s1, a1, s2, s3} ⊆
                    A ∪ (G.neighborFinset a1 ∩ C1) ∪ (G.neighborFinset s2 ∩ C1) := fun v hv => by
                  rcases Finset.mem_union.mp hv with hv | hv
                  · exact Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, (Finset.mem_sdiff.mp (hN0_subF (Finset.mem_inter.mp hv).2)).1⟩)
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl | rfl | rfl
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs1A)
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha1A)
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 v).mpr ha1s2, hs2C⟩))
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 v).mpr ha1s3, hs3C⟩))
                exact hRC (ruleC_loc_of_sub7 ha1C hs2C hua1 ha1s2 _ hsub
                  (by rw [Finset.card_union_of_disjoint hdisj, h4c]; omega))
              · by_cases hs3_3 : 3 ≤ (G.neighborFinset s3 ∩ N0).card
                · have hdisj : Disjoint (G.neighborFinset s3 ∩ N0) {s1, a1, s2, s3} := by
                    rw [Finset.disjoint_right]
                    intro v hv1 hv2
                    have hvF := hN0_subF (Finset.mem_inter.mp hv2).2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                    rcases hv1 with rfl | rfl | rfl | rfl
                    · exact (Finset.mem_sdiff.mp hvF).2 hs1S
                    · exact hx_notN0 (Finset.mem_inter.mp hv2).2
                    · exact (Finset.mem_sdiff.mp hvF).2 hs2S
                    · exact (Finset.mem_sdiff.mp hvF).2 hs3S
                  have h4c : ({s1, a1, s2, s3} : Finset V).card = 4 :=
                    Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨ha1s1.symm, hs21.symm, hs31.symm⟩) |>.trans
                      (by rw [Finset.card_insert_of_notMem (by
                            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                            exact ⟨fun h => (Finset.mem_sdiff.mp ha1F).2 (h ▸ hs2S),
                                   fun h => (Finset.mem_sdiff.mp ha1F).2 (h ▸ hs3S)⟩),
                          Finset.card_pair hs23])
                  have hsub : (G.neighborFinset s3 ∩ N0) ∪ {s1, a1, s2, s3} ⊆
                      A ∪ (G.neighborFinset a1 ∩ C1) ∪ (G.neighborFinset s3 ∩ C1) := fun v hv => by
                    rcases Finset.mem_union.mp hv with hv | hv
                    · exact Finset.mem_union_right _
                        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, (Finset.mem_sdiff.mp (hN0_subF (Finset.mem_inter.mp hv).2)).1⟩)
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                      rcases hv with rfl | rfl | rfl | rfl
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hs1A)
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha1A)
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 v).mpr ha1s2, hs2C⟩))
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 v).mpr ha1s3, hs3C⟩))
                  exact hRC (ruleC_loc_of_sub7 ha1C hs3C hua1 ha1s3 _ hsub
                    (by rw [Finset.card_union_of_disjoint hdisj, h4c]; omega))
                · have hsum_N0 : ∑ s ∈ S, (G.neighborFinset s ∩ N0).card =
                      ∑ v ∈ N0, (G.neighborFinset v ∩ S).card :=
                    sum_inter_adj_eq S N0
                  have hge12 : 12 ≤ ∑ v ∈ N0, (G.neighborFinset v ∩ S).card := by
                    have h3 := Finset.sum_le_sum fun v hv => hnotA_S3 v (hN0_subF hv) (fun hvA => by
                      rw [hA_eq2] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
                      rcases hvA with rfl | rfl
                      · exact (Finset.mem_sdiff.mp (hN0_subF hv)).2 hs1S
                      · exact hx_notN0 hv)
                    rw [Finset.sum_const, smul_eq_mul, hN0_4] at h3; exact h3
                  have hS_eq4 : S = {s0, s1, s2, s3} := card4_of_distinct hS4 hs0S hs1S hs2S hs3S
                    hs10.symm hs20.symm hs30.symm hs21.symm hs31.symm hs23
                  have hsum_split : ∑ s ∈ S, (G.neighborFinset s ∩ N0).card =
                      (G.neighborFinset s0 ∩ N0).card + (G.neighborFinset s1 ∩ N0).card +
                      (G.neighborFinset s2 ∩ N0).card + (G.neighborFinset s3 ∩ N0).card := by
                    rw [hS_eq4, Finset.sum_insert (by simp [hs10.symm, hs20.symm, hs30.symm]),
                        Finset.sum_insert (by simp [hs21.symm, hs31.symm]),
                        Finset.sum_pair hs23]; ring
                  have hle_s0 : (G.neighborFinset s0 ∩ N0).card ≤ 4 :=
                    (Finset.card_le_card Finset.inter_subset_right).trans_eq hN0_4
                  have hle_s1 : (G.neighborFinset s1 ∩ N0).card ≤ 4 :=
                    (Finset.card_le_card Finset.inter_subset_right).trans_eq hN0_4
                  have hs1_N0 : (G.neighborFinset s1 ∩ N0).card = 4 := by omega
                  have hs2_N0 : 1 ≤ (G.neighborFinset s2 ∩ N0).card := by omega
                  have hs1_eqN0 : G.neighborFinset s1 ∩ N0 = N0 :=
                    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
                  obtain ⟨w', hw'_in⟩ := Finset.card_pos.mp hs2_N0
                  have hw'N0 : w' ∈ N0 := (Finset.mem_inter.mp hw'_in).2
                  have hw'F : w' ∈ F := hN0_subF hw'N0
                  have hw'C : w' ∈ C1 := (Finset.mem_sdiff.mp hw'F).1
                  have hw's2 : G.Adj w' s2 := ((G.mem_neighborFinset s2 w').mp (Finset.mem_inter.mp hw'_in).1).symm
                  have hs1w' : G.Adj s1 w' := (G.mem_neighborFinset s1 w').mp
                    (Finset.mem_inter.mp (hs1_eqN0 ▸ hw'N0)).1
                  have hw'S3 := hnotA_S3 w' hw'F (fun hvA => by
                    rw [hA_eq2] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
                    rcases hvA with rfl | rfl
                    · exact (Finset.mem_sdiff.mp hw'F).2 hs1S
                    · exact hx_notN0 hw'N0)
                  have hdisj : Disjoint (insert a1 N0) (G.neighborFinset w' ∩ S) :=
                    Disjoint.mono (Finset.insert_subset_iff.mpr ⟨ha1F, hN0_subF⟩) Finset.inter_subset_right hF_disj_S
                  have hsub : insert a1 N0 ∪ (G.neighborFinset w' ∩ S) ⊆
                      (G.neighborFinset s1 ∩ C1) ∪ (G.neighborFinset w' ∩ C1) ∪ (G.neighborFinset s2 ∩ C1) := fun v hv => by
                    rcases Finset.mem_union.mp hv with hv | hv
                    · rcases Finset.mem_insert.mp hv with h1 | hvN
                      · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s2 a1).mpr ha1s2.symm, ha1C⟩)
                      · exact Finset.mem_union_left _ (Finset.mem_union_left _
                          (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hs1_eqN0 ▸ hvN)).1, (Finset.mem_sdiff.mp (hN0_subF hvN)).1⟩))
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
                  exact hRB (ruleB_loc_of_sub hs1C hw'C hs2C hs1w' hw's2 hs21.symm _ hsub
                    (by rw [if_pos (Or.inl hus1), Finset.card_union_of_disjoint hdisj,
                          Finset.card_insert_of_notMem hx_notN0]; omega))
          · have hx_notA : x ∉ A := hM_notA x hxF hxa1
            have hxS3 := hnotA_S3 x hxF hx_notA
            have hx_eqS : G.neighborFinset x ∩ S = S.erase s0 :=
              Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr
                ⟨fun h => hxs0_no (h ▸ (G.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz).1).symm,
                  (Finset.mem_inter.mp hz).2⟩) (by rw [Finset.card_erase_of_mem hs0S, hS4]; exact hxS3)
            have hs1x : G.Adj s1 x := ((G.mem_neighborFinset x s1).mp
              (Finset.mem_inter.mp (hx_eqS ▸ Finset.mem_erase.mpr ⟨hs10, hs1S⟩)).1).symm
            have hdisj : Disjoint (insert x N0) (G.neighborFinset w ∩ S) :=
              Disjoint.mono (Finset.insert_subset_iff.mpr ⟨hxF, hN0_subF⟩) Finset.inter_subset_right hF_disj_S
            have hsub : insert x N0 ∪ (G.neighborFinset w ∩ S) ⊆
                (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
              rcases Finset.mem_union.mp hv with hv | hv
              · rcases Finset.mem_insert.mp hv with h1 | hvN
                · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 x).mpr hs1x, (Finset.mem_sdiff.mp hxF).1⟩)
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hN0_subC hvN))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
            exact hRB (ruleB_loc_of_sub hs0C hwC hs1C hws0.symm hws1 hs10.symm _ hsub
              (by rw [if_pos (Or.inr (Or.inr hus1)), Finset.card_union_of_disjoint hdisj,
                    Finset.card_insert_of_notMem hx_notN0]; omega))
      · push Not at hhit
        let M := N0.erase a1
        have hM_le_N0 : M.card ≤ N0.card := Finset.card_erase_le
        have hM_pred : N0.card - 1 ≤ M.card := Finset.pred_card_le_card_erase (s := N0) (a := a1)
        have hM3 : 3 ≤ M.card := by omega
        obtain ⟨w0, hw0M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
        have hw0a1 : w0 ≠ a1 := (Finset.mem_erase.mp hw0M).1
        have hw0N0 : w0 ∈ N0 := (Finset.mem_erase.mp hw0M).2
        have hw0F : w0 ∈ F := hN0_subF hw0N0
        have hw0C : w0 ∈ C1 := (Finset.mem_sdiff.mp hw0F).1
        have hw0_S3 : G.neighborFinset w0 ∩ S = S.erase s1 :=
          Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr
            ⟨fun h => hhit w0 hw0M (h ▸ (G.mem_neighborFinset w0 z).mp (Finset.mem_inter.mp hz).1),
              (Finset.mem_inter.mp hz).2⟩)
            (by rw [Finset.card_erase_of_mem hs1S, hS4]; exact hnotA_S3 w0 hw0F (hM_notA w0 hw0F hw0a1))
        have hS2_card : ((S.erase s0).erase s1).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs10, hs1S⟩), Finset.card_erase_of_mem hs0S, hS4]
        obtain ⟨s2, s3, hs23, hS2_eq⟩ := Finset.card_eq_two.mp hS2_card
        have hs2_er : s2 ∈ (S.erase s0).erase s1 := by rw [hS2_eq]; simp
        have hs3_er : s3 ∈ (S.erase s0).erase s1 := by rw [hS2_eq]; simp
        have hs21 : s2 ≠ s1 := (Finset.mem_erase.mp hs2_er).1
        have hs31 : s3 ≠ s1 := (Finset.mem_erase.mp hs3_er).1
        have hs20 : s2 ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs2_er).2).1
        have hs30 : s3 ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs3_er).2).1
        have hs2S : s2 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs2_er).2).2
        have hs3S : s3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs3_er).2).2
        have hs2C : s2 ∈ C1 := hSsub hs2S
        have hs3C : s3 ∈ C1 := hSsub hs3S
        have hM_hit : ∀ t ∈ ({s2, s3} : Finset V), ∀ w ∈ M, G.Adj t w := fun t ht w hw => by
          have hwN : w ∈ N0 := (Finset.mem_erase.mp hw).2
          have hwa : w ≠ a1 := (Finset.mem_erase.mp hw).1
          have hwF := hN0_subF hwN
          have heq : G.neighborFinset w ∩ S = S.erase s1 :=
            Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr
              ⟨fun h => hhit w hw (h ▸ (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1),
                (Finset.mem_inter.mp hz).2⟩)
              (by rw [Finset.card_erase_of_mem hs1S, hS4]; exact hnotA_S3 w hwF (hM_notA w hwF hwa))
          have htS1 : t ∈ S.erase s1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨hs21, hs2S⟩
            · exact Finset.mem_erase.mpr ⟨hs31, hs3S⟩
          exact ((G.mem_neighborFinset w t).mp (Finset.mem_inter.mp (heq ▸ htS1)).1).symm
        by_cases hs1s0 : G.Adj s1 s0
        · have hs0w0 : G.Adj s0 w0 := (G.mem_neighborFinset s0 w0).mp (Finset.mem_inter.mp hw0N0).1
          have hdisj : Disjoint N0 (insert s1 (S.erase s1)) :=
            Disjoint.mono hN0_subF (Finset.insert_subset_iff.mpr ⟨hs1S, Finset.erase_subset _ _⟩) hF_disj_S
          have hsub : N0 ∪ insert s1 (S.erase s1) ⊆
              (G.neighborFinset s1 ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w0 ∩ C1) := fun v hv => by
            rcases Finset.mem_union.mp hv with hv | hv
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hN0_subC hv))
            · rcases Finset.mem_insert.mp hv with h1 | hvS
              · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 s1).mpr hs1s0.symm, hs1C⟩))
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hw0_S3 ▸ hvS)).1, hSsub (Finset.mem_erase.mp hvS).2⟩)
          have hcard_S : (insert s1 (S.erase s1)).card = 4 := by
            rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), Finset.card_erase_of_mem hs1S, hS4]
          exact hRB (ruleB_loc_of_sub hs1C hs0C hw0C hs1s0 hs0w0 (fun h => (Finset.mem_sdiff.mp hw0F).2 (h ▸ hs1S)) _ hsub
            (by rw [if_pos (Or.inl hus1), Finset.card_union_of_disjoint hdisj, hcard_S]; omega))
        · by_cases hs123 : G.Adj s1 s2 ∨ G.Adj s1 s3
          · have hwin : ∀ (t : V), t ∈ ({s2, s3} : Finset V) → G.Adj s1 t → RuleC_loc G u C1 := fun t ht hs1t => by
              have htS : t ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
              have hts1 : t ≠ s1 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl; exact hs21; exact hs31
              have hta1 : t ≠ a1 := fun h => (Finset.mem_sdiff.mp ha1F).2 (h ▸ htS)
              have htC : t ∈ C1 := hSsub htS
              have h3c : ({s1, a1, t} : Finset V).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [ha1s1.symm, hts1.symm]), Finset.card_pair hta1.symm]
              by_cases hM4 : 4 ≤ M.card
              · have hdisj : Disjoint M {s1, a1, t} := by
                  rw [Finset.disjoint_right]
                  intro v hv1 hv2
                  have hvF := hN0_subF (Finset.mem_erase.mp hv2).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                  rcases hv1 with rfl | rfl | rfl
                  · exact (Finset.mem_sdiff.mp hvF).2 hs1S
                  · exact (Finset.mem_erase.mp hv2).1 rfl
                  · exact (Finset.mem_sdiff.mp hvF).2 htS
                have hsub : M ∪ {s1, a1, t} ⊆
                    A ∪ (G.neighborFinset s1 ∩ C1) ∪ (G.neighborFinset t ∩ C1) := fun v hv => by
                  rcases Finset.mem_union.mp hv with hv | hv
                  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                      ⟨(G.mem_neighborFinset t v).mpr (hM_hit t ht v hv),
                        (Finset.mem_sdiff.mp (hN0_subF (Finset.mem_erase.mp hv).2)).1⟩)
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with h1 | h1 | h1
                    · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hs1A)
                    · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha1A)
                    · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 t).mpr hs1t, htC⟩))
                exact ruleC_loc_of_sub7 hs1C htC hus1 hs1t _ hsub
                  (by rw [Finset.card_union_of_disjoint hdisj, h3c]; omega)
              · have hN0_4 : N0.card = 4 := by omega
                have ha1_in_N0 : a1 ∈ N0 := by
                  by_contra hno'
                  have : M.card = 4 := by change (N0.erase a1).card = 4; rw [Finset.erase_eq_of_notMem hno', hN0_4]
                  omega
                have hM_eq3 : M.card = 3 := by rw [Finset.card_erase_of_mem ha1_in_N0, hN0_4]
                have hdiff1 : (F \ N0).card = 1 := by rw [Finset.card_sdiff_of_subset hN0_subF, hF5, hN0_4]
                obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
                have hxFN : x ∈ F \ N0 := hx_eq ▸ Finset.mem_singleton_self x
                have hxF : x ∈ F := (Finset.mem_sdiff.mp hxFN).1
                have hx_notN0 : x ∉ N0 := (Finset.mem_sdiff.mp hxFN).2
                have hx_notM : x ∉ M := fun h => hx_notN0 (Finset.mem_erase.mp h).2
                have hxa1 : x ≠ a1 := fun h => hx_notN0 (h ▸ ha1_in_N0)
                have hxs0_no : ¬ G.Adj s0 x := fun h => hx_notN0 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 x).mpr h, hxF⟩)
                have hxS3 := hnotA_S3 x hxF (hM_notA x hxF hxa1)
                have hx_eqS : G.neighborFinset x ∩ S = S.erase s0 :=
                  Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr
                    ⟨fun h => hxs0_no (h ▸ (G.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz).1).symm,
                      (Finset.mem_inter.mp hz).2⟩) (by rw [Finset.card_erase_of_mem hs0S, hS4]; exact hxS3)
                have ht0 : t ≠ s0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl; exact hs20; exact hs30
                have htx : G.Adj t x := ((G.mem_neighborFinset x t).mp
                  (Finset.mem_inter.mp (hx_eqS ▸ Finset.mem_erase.mpr ⟨ht0, htS⟩)).1).symm
                have hdisj : Disjoint (insert x M) {s1, a1, t} := by
                  rw [Finset.disjoint_right]
                  intro v hv1 hv2
                  have hvF : v ∈ F := by
                    rcases Finset.mem_insert.mp hv2 with rfl | hvM
                    · exact hxF
                    · exact hN0_subF (Finset.mem_erase.mp hvM).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
                  rcases hv1 with rfl | rfl | rfl
                  · exact (Finset.mem_sdiff.mp hvF).2 hs1S
                  · rcases Finset.mem_insert.mp hv2 with h | hvM
                    · exact hxa1 h.symm
                    · exact (Finset.mem_erase.mp hvM).1 rfl
                  · exact (Finset.mem_sdiff.mp hvF).2 htS
                have hsub : insert x M ∪ {s1, a1, t} ⊆
                    A ∪ (G.neighborFinset s1 ∩ C1) ∪ (G.neighborFinset t ∩ C1) := fun v hv => by
                  rcases Finset.mem_union.mp hv with hv | hv
                  · rcases Finset.mem_insert.mp hv with h1 | hvM
                    · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t x).mpr htx, (Finset.mem_sdiff.mp hxF).1⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                        ⟨(G.mem_neighborFinset t v).mpr (hM_hit t ht v hvM),
                          (Finset.mem_sdiff.mp (hN0_subF (Finset.mem_erase.mp hvM).2)).1⟩)
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with h1 | h1 | h1
                    · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hs1A)
                    · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha1A)
                    · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 t).mpr hs1t, htC⟩))
                exact ruleC_loc_of_sub7 hs1C htC hus1 hs1t _ hsub
                  (by rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hx_notM, h3c]; omega)
            rcases hs123 with h | h
            · exact hRC (hwin s2 (by simp) h)
            · exact hRC (hwin s3 (by simp) h)
          · push Not at hs123
            have hs1_deg2 := (resid_degC_bounds hres hs1C).1
            dsimp [degC] at hs1_deg2
            have hN0_4 : N0.card = 4 := by
              by_contra hne
              have hN0_5 : N0.card = 5 := by omega
              have hN0_eqF : N0 = F := Finset.eq_of_subset_of_card_le hN0_subF (by omega)
              have hsub : G.neighborFinset s1 ∩ C1 ⊆ {a1} := fun v hv => by
                have hv1 := (G.mem_neighborFinset s1 v).mp (Finset.mem_inter.mp hv).1
                have hvC := (Finset.mem_inter.mp hv).2
                by_cases hvS : v ∈ S
                · have hS_eq4 : S = {s0, s1, s2, s3} := card4_of_distinct hS4 hs0S hs1S hs2S hs3S
                    hs10.symm hs20.symm hs30.symm hs21.symm hs31.symm hs23
                  rw [hS_eq4] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
                  rcases hvS with rfl | rfl | rfl | rfl
                  · exact absurd hv1 hs1s0
                  · exact absurd hv1 (G.loopless.irrefl _)
                  · exact absurd hv1 hs123.1
                  · exact absurd hv1 hs123.2
                · have hvN0 : v ∈ N0 := hN0_eqF ▸ Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
                  by_contra hva1
                  exact hhit v (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hva1, hvN0⟩) hv1.symm
              have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a1); omega
            have hdiff1 : (F \ N0).card = 1 := by rw [Finset.card_sdiff_of_subset hN0_subF, hF5, hN0_4]
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
            have hxFN : x ∈ F \ N0 := hx_eq ▸ Finset.mem_singleton_self x
            have hxF : x ∈ F := (Finset.mem_sdiff.mp hxFN).1
            have hx_notN0 : x ∉ N0 := (Finset.mem_sdiff.mp hxFN).2
            have ha1N0 : a1 ∈ N0 := by
              by_contra ha1_notN0
              have ha1_eq_x : a1 = x := Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_sdiff.mpr ⟨ha1F, ha1_notN0⟩)
              have hsub : G.neighborFinset s1 ∩ C1 ⊆ {a1} := fun v hv => by
                have hv1 := (G.mem_neighborFinset s1 v).mp (Finset.mem_inter.mp hv).1
                have hvC := (Finset.mem_inter.mp hv).2
                by_cases hvS : v ∈ S
                · have hS_eq4 : S = {s0, s1, s2, s3} := card4_of_distinct hS4 hs0S hs1S hs2S hs3S
                    hs10.symm hs20.symm hs30.symm hs21.symm hs31.symm hs23
                  rw [hS_eq4] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
                  rcases hvS with rfl | rfl | rfl | rfl
                  · exact absurd hv1 hs1s0
                  · exact absurd hv1 (G.loopless.irrefl _)
                  · exact absurd hv1 hs123.1
                  · exact absurd hv1 hs123.2
                · have hvF := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
                  by_cases hvN0 : v ∈ N0
                  · by_contra hva1
                    exact hhit v (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hva1, hvN0⟩) hv1.symm
                  · have hvx : v = x := Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_sdiff.mpr ⟨hvF, hvN0⟩)
                    rw [hvx, ← ha1_eq_x]; simp
              have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton a1); omega
            have ha1s0 : G.Adj a1 s0 := ((G.mem_neighborFinset s0 a1).mp (Finset.mem_inter.mp ha1N0).1).symm
            have hxs1_no_false : G.Adj s1 a1 := by
              by_contra hno'
              have hsub : G.neighborFinset s1 ∩ C1 ⊆ {x} := fun v hv => by
                have hv1 := (G.mem_neighborFinset s1 v).mp (Finset.mem_inter.mp hv).1
                have hvC := (Finset.mem_inter.mp hv).2
                by_cases hvS : v ∈ S
                · have hS_eq4 : S = {s0, s1, s2, s3} := card4_of_distinct hS4 hs0S hs1S hs2S hs3S
                    hs10.symm hs20.symm hs30.symm hs21.symm hs31.symm hs23
                  rw [hS_eq4] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
                  rcases hvS with rfl | rfl | rfl | rfl
                  · exact absurd hv1 hs1s0
                  · exact absurd hv1 (G.loopless.irrefl _)
                  · exact absurd hv1 hs123.1
                  · exact absurd hv1 hs123.2
                · have hvF := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
                  by_cases hvN0 : v ∈ N0
                  · have hva1 : v ≠ a1 := fun h => hno' (h ▸ hv1)
                    exact absurd hv1.symm (hhit v (Finset.mem_erase.mpr ⟨hva1, hvN0⟩))
                  · exact hx_eq ▸ Finset.mem_sdiff.mpr ⟨hvF, hvN0⟩
              have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
            have hs0w0 : G.Adj s0 w0 := (G.mem_neighborFinset s0 w0).mp (Finset.mem_inter.mp hw0N0).1
            have hdisj : Disjoint N0 (insert s1 (S.erase s1)) :=
              Disjoint.mono hN0_subF (Finset.insert_subset_iff.mpr ⟨hs1S, Finset.erase_subset _ _⟩) hF_disj_S
            have hsub : N0 ∪ insert s1 (S.erase s1) ⊆
                (G.neighborFinset a1 ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w0 ∩ C1) := fun v hv => by
              rcases Finset.mem_union.mp hv with hv | hv
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hN0_subC hv))
              · rcases Finset.mem_insert.mp hv with h1 | hvS
                · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 s1).mpr hxs1_no_false.symm, hs1C⟩))
                · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hw0_S3 ▸ hvS)).1, hSsub (Finset.mem_erase.mp hvS).2⟩)
            have hcard_S : (insert s1 (S.erase s1)).card = 4 := by
              rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), Finset.card_erase_of_mem hs1S, hS4]
            exact hRB (ruleB_loc_of_sub ha1C hs0C hw0C ha1s0 hs0w0 hw0a1.symm _ hsub
              (by rw [if_pos (Or.inl hua1), Finset.card_union_of_disjoint hdisj, hcard_S]; omega))
  · push Not at hAS
    have hAF : A ⊆ F := fun v hv => Finset.mem_sdiff.mpr ⟨hA_subC hv, fun hvS => hAS v hvS hv⟩
    obtain ⟨a0, a1, ha01, hA_eq⟩ := Finset.card_eq_two.mp hA2
    have ha0A : a0 ∈ A := by change a0 ∈ G.neighborFinset u ∩ C1; rw [hA_eq]; simp
    have ha1A : a1 ∈ A := by change a1 ∈ G.neighborFinset u ∩ C1; rw [hA_eq]; simp
    have ha0F : a0 ∈ F := hAF ha0A
    have ha1F : a1 ∈ F := hAF ha1A
    have ha0C : a0 ∈ C1 := (Finset.mem_sdiff.mp ha0F).1
    have ha1C : a1 ∈ C1 := (Finset.mem_sdiff.mp ha1F).1
    have hua0 : G.Adj u a0 := (G.mem_neighborFinset u a0).mp (Finset.mem_inter.mp ha0A).1
    have hua1 : G.Adj u a1 := (G.mem_neighborFinset u a1).mp (Finset.mem_inter.mp ha1A).1
    have ha0_S2 : 2 ≤ (G.neighborFinset a0 ∩ S).card := by rw [hdeg_eqS a0 ha0F]; have h := (resid_degC_bounds hres ha0C).1; dsimp [degC] at h; exact h
    have ha1_S2 : 2 ≤ (G.neighborFinset a1 ∩ S).card := by rw [hdeg_eqS a1 ha1F]; have h := (resid_degC_bounds hres ha1C).1; dsimp [degC] at h; exact h
    have hA_sub_N0 : A ⊆ N0 := fun a ha => by
      by_contra ha_not
      have hN0_4 : N0.card = 4 := by
        have hsub : N0 ⊆ F.erase a := fun z hz => Finset.mem_erase.mpr ⟨fun h => ha_not (h ▸ hz), hN0_subF hz⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hAF ha), hF5] at hc; omega
      have hdiff1 : (F \ N0).card = 1 := by rw [Finset.card_sdiff_of_subset hN0_subF, hF5, hN0_4]
      obtain ⟨a', ha'A, ha'ne⟩ : ∃ a' ∈ A, a' ≠ a := by
        have hA2' : A.card = 2 := hA2
        have hpos : 0 < (A.erase a).card := by rw [Finset.card_erase_of_mem ha, hA2']; omega
        obtain ⟨a', ha'⟩ := Finset.card_pos.mp hpos
        exact ⟨a', (Finset.mem_erase.mp ha').2, (Finset.mem_erase.mp ha').1⟩
      have ha'N0 : a' ∈ N0 := by
        by_contra ha'_not
        have h1 : a = a' := by
          have ha_eq : F \ N0 = {a} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
            (Finset.mem_sdiff.mpr ⟨hAF ha, ha_not⟩)) (by rw [Finset.card_singleton, hdiff1])).symm
          exact (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨hAF ha'A, ha'_not⟩)).symm
        exact ha'ne h1.symm
      have ha'F := hAF ha'A
      have ha'C := (Finset.mem_sdiff.mp ha'F).1
      have hua' : G.Adj u a' := (G.mem_neighborFinset u a').mp (Finset.mem_inter.mp ha'A).1
      have ha's0 : G.Adj a' s0 := ((G.mem_neighborFinset s0 a').mp (Finset.mem_inter.mp ha'N0).1).symm
      have ha'_S2 : 2 ≤ (G.neighborFinset a' ∩ S).card := by
        rw [hdeg_eqS a' ha'F]; have h := (resid_degC_bounds hres ha'C).1; dsimp [degC] at h; exact h
      have hdisj : Disjoint (insert a N0) (G.neighborFinset a' ∩ S) :=
        Disjoint.mono (Finset.insert_subset_iff.mpr ⟨hAF ha, hN0_subF⟩) Finset.inter_subset_right hF_disj_S
      have hsub : insert a N0 ∪ (G.neighborFinset a' ∩ S) ⊆
          (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset a' ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases Finset.mem_insert.mp hv with rfl | hvN
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
          · exact Finset.mem_union_right _ (hN0_subC hvN)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
      exact hRC (ruleC_loc_of_sub7 ha'C hs0C hua' ha's0 _ hsub
        (by rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem ha_not]; omega))
    have ha0N0 : a0 ∈ N0 := hA_sub_N0 ha0A
    have ha1N0 : a1 ∈ N0 := hA_sub_N0 ha1A
    have ha0s0 : G.Adj a0 s0 := ((G.mem_neighborFinset s0 a0).mp (Finset.mem_inter.mp ha0N0).1).symm
    have ha1s0 : G.Adj a1 s0 := ((G.mem_neighborFinset s0 a1).mp (Finset.mem_inter.mp ha1N0).1).symm
    have hN0_4 : N0.card = 4 := by
      by_contra hne
      have hN0_5 : N0.card = 5 := by omega
      have hdisj : Disjoint N0 (G.neighborFinset a0 ∩ S) :=
        Disjoint.mono hN0_subF Finset.inter_subset_right hF_disj_S
      have hsub : N0 ∪ (G.neighborFinset a0 ∩ S) ⊆
          (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset a0 ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hv | hv
        · exact Finset.mem_union_right _ (hN0_subC hv)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
      exact hRC (ruleC_loc_of_sub7 ha0C hs0C hua0 ha0s0 _ hsub
        (by rw [Finset.card_union_of_disjoint hdisj]; omega))
    have ha_S_eq2 : ∀ a ∈ A, (G.neighborFinset a ∩ S).card = 2 := fun a ha => by
      have haF := hAF ha
      have haC := (Finset.mem_sdiff.mp haF).1
      have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
      have has0 : G.Adj a s0 := ((G.mem_neighborFinset s0 a).mp (Finset.mem_inter.mp (hA_sub_N0 ha)).1).symm
      have ha2 : 2 ≤ (G.neighborFinset a ∩ S).card := by rw [hdeg_eqS a haF]; have h := (resid_degC_bounds hres haC).1; dsimp [degC] at h; exact h
      by_contra hne
      have ha3 : 3 ≤ (G.neighborFinset a ∩ S).card := by omega
      have hdisj : Disjoint N0 (G.neighborFinset a ∩ S) :=
        Disjoint.mono hN0_subF Finset.inter_subset_right hF_disj_S
      have hsub : N0 ∪ (G.neighborFinset a ∩ S) ⊆
          (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset a ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hv | hv
        · exact Finset.mem_union_right _ (hN0_subC hv)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
      exact hRC (ruleC_loc_of_sub7 haC hs0C hua has0 _ hsub
        (by rw [Finset.card_union_of_disjoint hdisj]; omega))
    have ha0_eq2 := ha_S_eq2 a0 ha0A
    have ha1_eq2 := ha_S_eq2 a1 ha1A
    have hdiff1 : (F \ N0).card = 1 := by rw [Finset.card_sdiff_of_subset hN0_subF, hF5, hN0_4]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hxFN : x ∈ F \ N0 := hx_eq ▸ Finset.mem_singleton_self x
    have hxF : x ∈ F := (Finset.mem_sdiff.mp hxFN).1
    have hx_notN0 : x ∉ N0 := (Finset.mem_sdiff.mp hxFN).2
    have hxs0_no : ¬ G.Adj s0 x := fun h => hx_notN0 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 x).mpr h, hxF⟩)
    have hx_notA : x ∉ A := fun h => hx_notN0 (hA_sub_N0 h)
    have hxS3 : 3 ≤ (G.neighborFinset x ∩ S).card := by
      rw [hdeg_eqS x hxF]; exact (resid_degC_bounds hres (Finset.mem_sdiff.mp hxF).1).2.2.1 hx_notA
    have hx_eqS : G.neighborFinset x ∩ S = S.erase s0 :=
      Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr
        ⟨fun h => hxs0_no (h ▸ (G.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz).1).symm,
          (Finset.mem_inter.mp hz).2⟩) (by rw [Finset.card_erase_of_mem hs0S, hS4]; exact hxS3)
    have hN0_sdiffA : (N0 \ A).card = 2 := by rw [Finset.card_sdiff_of_subset hA_sub_N0, hN0_4, hA2]
    obtain ⟨w0, w1, hw01, hw_eq⟩ := Finset.card_eq_two.mp hN0_sdiffA
    have hw0_in : w0 ∈ N0 \ A := by rw [hw_eq]; simp
    have hw1_in : w1 ∈ N0 \ A := by rw [hw_eq]; simp
    have hw0N0 : w0 ∈ N0 := (Finset.mem_sdiff.mp hw0_in).1
    have hw1N0 : w1 ∈ N0 := (Finset.mem_sdiff.mp hw1_in).1
    have hw0_notA : w0 ∉ A := (Finset.mem_sdiff.mp hw0_in).2
    have hw1_notA : w1 ∉ A := (Finset.mem_sdiff.mp hw1_in).2
    have hw0F : w0 ∈ F := hN0_subF hw0N0
    have hw1F : w1 ∈ F := hN0_subF hw1N0
    have hw0C : w0 ∈ C1 := (Finset.mem_sdiff.mp hw0F).1
    have hw1C : w1 ∈ C1 := (Finset.mem_sdiff.mp hw1F).1
    have hs0w0 : G.Adj s0 w0 := (G.mem_neighborFinset s0 w0).mp (Finset.mem_inter.mp hw0N0).1
    have hs0w1 : G.Adj s0 w1 := (G.mem_neighborFinset s0 w1).mp (Finset.mem_inter.mp hw1N0).1
    have hw0_S3 : 3 ≤ (G.neighborFinset w0 ∩ S).card := by rw [hdeg_eqS w0 hw0F]; exact (resid_degC_bounds hres hw0C).2.2.1 hw0_notA
    have hw1_S3 : 3 ≤ (G.neighborFinset w1 ∩ S).card := by rw [hdeg_eqS w1 hw1F]; exact (resid_degC_bounds hres hw1C).2.2.1 hw1_notA
    have haw_miss : ∀ a ∈ A, ∀ w ∈ N0 \ A, ((G.neighborFinset a ∩ S) ∪ (G.neighborFinset w ∩ S)).card ≤ 3 := by
      intro a ha w hw
      by_contra h4
      have haF := hAF ha
      have haC := (Finset.mem_sdiff.mp haF).1
      have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
      have has0 : G.Adj a s0 := ((G.mem_neighborFinset s0 a).mp (Finset.mem_inter.mp (hA_sub_N0 ha)).1).symm
      have hwN0 : w ∈ N0 := (Finset.mem_sdiff.mp hw).1
      have hwF := hN0_subF hwN0
      have hwC := (Finset.mem_sdiff.mp hwF).1
      have hs0w : G.Adj s0 w := (G.mem_neighborFinset s0 w).mp (Finset.mem_inter.mp hwN0).1
      have haw_ne : a ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ ha)
      have hdisj : Disjoint N0 ((G.neighborFinset a ∩ S) ∪ (G.neighborFinset w ∩ S)) :=
        Disjoint.mono hN0_subF (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) hF_disj_S
      have hsub : N0 ∪ ((G.neighborFinset a ∩ S) ∪ (G.neighborFinset w ∩ S)) ⊆
          (G.neighborFinset a ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hv | hv
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hN0_subC hv))
        · rcases Finset.mem_union.mp hv with hv | hv
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hSsub (Finset.mem_inter.mp hv).2⟩)
      exact hRB (ruleB_loc_of_sub haC hs0C hwC has0 hs0w haw_ne _ hsub
        (by rw [if_pos (Or.inl hua), Finset.card_union_of_disjoint hdisj]; omega))
    have hw0_S_eq3 : (G.neighborFinset w0 ∩ S).card = 3 := by
      have := haw_miss a0 ha0A w0 hw0_in
      have := Finset.card_le_card (Finset.subset_union_right (s₁ := G.neighborFinset a0 ∩ S) (s₂ := G.neighborFinset w0 ∩ S))
      omega
    have hdiff_sbad : (S \ (G.neighborFinset w0 ∩ S)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hS4, hw0_S_eq3]
    obtain ⟨sbad, hsbad_eq⟩ := Finset.card_eq_one.mp hdiff_sbad
    have hsbad_in : sbad ∈ S \ (G.neighborFinset w0 ∩ S) := hsbad_eq ▸ Finset.mem_singleton_self sbad
    have hsbadS : sbad ∈ S := (Finset.mem_sdiff.mp hsbad_in).1
    have hsbadC : sbad ∈ C1 := hSsub hsbadS
    have hsbad_not_w0 : ¬ G.Adj w0 sbad := fun h =>
      (Finset.mem_sdiff.mp hsbad_in).2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 sbad).mpr h, hsbadS⟩)
    have hsbad0 : sbad ≠ s0 := fun h => hsbad_not_w0 (h ▸ hs0w0.symm)
    have hw0_eqS : G.neighborFinset w0 ∩ S = S.erase sbad :=
      Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr
        ⟨fun h => hsbad_not_w0 (h ▸ (G.mem_neighborFinset w0 z).mp (Finset.mem_inter.mp hz).1),
          (Finset.mem_inter.mp hz).2⟩) (by rw [Finset.card_erase_of_mem hsbadS, hS4, hw0_S_eq3])
    have ha_not_sbad : ∀ a ∈ A, ¬ G.Adj a sbad := fun a ha hadj => by
      have h4 : (G.neighborFinset a ∩ S ∪ G.neighborFinset w0 ∩ S).card = 4 := by
        have heq : G.neighborFinset a ∩ S ∪ G.neighborFinset w0 ∩ S = S :=
          Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) (by
            have hsub : insert sbad (S.erase sbad) ⊆ G.neighborFinset a ∩ S ∪ G.neighborFinset w0 ∩ S := fun z hz => by
              rcases Finset.mem_insert.mp hz with h1 | hz'
              · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a sbad).mpr hadj, hsbadS⟩)
              · exact Finset.mem_union_right _ (hw0_eqS ▸ hz')
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), Finset.card_erase_of_mem hsbadS, hS4] at hc
            rw [hS4]; exact hc)
        rw [heq, hS4]
      have := haw_miss a ha w0 hw0_in; omega
    have hsbad_x : G.Adj sbad x := ((G.mem_neighborFinset x sbad).mp
      (Finset.mem_inter.mp (hx_eqS ▸ Finset.mem_erase.mpr ⟨hsbad0, hsbadS⟩)).1).symm
    have hS2_card : ((S.erase s0).erase sbad).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsbad0, hsbadS⟩), Finset.card_erase_of_mem hs0S, hS4]
    obtain ⟨s1, s2, hs12, hS2_eq⟩ := Finset.card_eq_two.mp hS2_card
    have hs1_er : s1 ∈ (S.erase s0).erase sbad := by rw [hS2_eq]; simp
    have hs2_er : s2 ∈ (S.erase s0).erase sbad := by rw [hS2_eq]; simp
    have hs1_bad : s1 ≠ sbad := (Finset.mem_erase.mp hs1_er).1
    have hs2_bad : s2 ≠ sbad := (Finset.mem_erase.mp hs2_er).1
    have hs10 : s1 ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs1_er).2).1
    have hs20 : s2 ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs2_er).2).1
    have hs1S : s1 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs1_er).2).2
    have hs2S : s2 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs2_er).2).2
    have hs1C : s1 ∈ C1 := hSsub hs1S
    have hs2C : s2 ∈ C1 := hSsub hs2S
    have hw0_s1 : G.Adj w0 s1 := (G.mem_neighborFinset w0 s1).mp
      (Finset.mem_inter.mp (hw0_eqS ▸ Finset.mem_erase.mpr ⟨hs1_bad, hs1S⟩)).1
    have hw0_s2 : G.Adj w0 s2 := (G.mem_neighborFinset w0 s2).mp
      (Finset.mem_inter.mp (hw0_eqS ▸ Finset.mem_erase.mpr ⟨hs2_bad, hs2S⟩)).1
    have hx_s1 : G.Adj x s1 := (G.mem_neighborFinset x s1).mp
      (Finset.mem_inter.mp (hx_eqS ▸ Finset.mem_erase.mpr ⟨hs10, hs1S⟩)).1
    have hx_s2 : G.Adj x s2 := (G.mem_neighborFinset x s2).mp
      (Finset.mem_inter.mp (hx_eqS ▸ Finset.mem_erase.mpr ⟨hs20, hs2S⟩)).1
    have hS_eq4 : S = {s0, sbad, s1, s2} := card4_of_distinct hS4 hs0S hsbadS hs1S hs2S
      hsbad0.symm hs10.symm hs20.symm hs1_bad.symm hs2_bad.symm hs12
    by_cases hw1_bad : G.Adj w1 sbad
    · have hw1_S_eq3 : (G.neighborFinset w1 ∩ S).card = 3 := by
        have := haw_miss a0 ha0A w1 hw1_in
        have := Finset.card_le_card (Finset.subset_union_right (s₁ := G.neighborFinset a0 ∩ S) (s₂ := G.neighborFinset w1 ∩ S))
        omega
      have hw1_not12 : ¬ G.Adj w1 s1 ∨ ¬ G.Adj w1 s2 := by
        by_contra hno'; push Not at hno'
        have hw1_eqS : G.neighborFinset w1 ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by
          rw [hS_eq4]; refine Finset.card_le_card fun z hz => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h1 | h1 | h1 | h1
          · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 s0).mpr hs0w1.symm, by simp⟩
          · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 sbad).mpr hw1_bad, by simp⟩
          · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 s1).mpr hno'.1, by simp⟩
          · rw [h1]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 s2).mpr hno'.2, by simp⟩)
        rw [hw1_eqS, hS4] at hw1_S_eq3; omega
      have hwin_t : ∀ t₁ t₂ : V, t₁ ∈ ({s1, s2} : Finset V) → t₂ ∈ ({s1, s2} : Finset V) → t₁ ≠ t₂ →
          ¬ G.Adj w1 t₁ → RuleC_loc G u C1 := fun t₁ t₂ ht₁ ht₂ ht12 hw1_t1 => by
        have ht1S : t₁ ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl <;> assumption
        have ht2S : t₂ ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl <;> assumption
        have ht10 : t₁ ≠ s0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl; exact hs10; exact hs20
        have ht20 : t₂ ≠ s0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl; exact hs10; exact hs20
        have ht1_bad : t₁ ≠ sbad := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl; exact hs1_bad; exact hs2_bad
        have ht2_bad : t₂ ≠ sbad := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl; exact hs1_bad; exact hs2_bad
        have ht2C : t₂ ∈ C1 := hSsub ht2S
        have hw1_eqS : G.neighborFinset w1 ∩ S = S.erase t₁ := Finset.eq_of_subset_of_card_le (fun z hz =>
          Finset.mem_erase.mpr ⟨fun h => hw1_t1 (h ▸ (G.mem_neighborFinset w1 z).mp (Finset.mem_inter.mp hz).1),
            (Finset.mem_inter.mp hz).2⟩) (by rw [Finset.card_erase_of_mem ht1S, hS4, hw1_S_eq3])
        have ha_not_t1 : ∀ a ∈ A, ¬ G.Adj a t₁ := fun a ha hadj => by
          have h4 : (G.neighborFinset a ∩ S ∪ G.neighborFinset w1 ∩ S).card = 4 := by
            have heq : G.neighborFinset a ∩ S ∪ G.neighborFinset w1 ∩ S = S :=
              Finset.eq_of_subset_of_card_le (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) (by
                have hsub : insert t₁ (S.erase t₁) ⊆ G.neighborFinset a ∩ S ∪ G.neighborFinset w1 ∩ S := fun z hz => by
                  rcases Finset.mem_insert.mp hz with h1 | hz'
                  · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a t₁).mpr hadj, ht1S⟩)
                  · exact Finset.mem_union_right _ (hw1_eqS ▸ hz')
                have hc := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _), Finset.card_erase_of_mem ht1S, hS4] at hc
                rw [hS4]; exact hc)
            rw [heq, hS4]
          have := haw_miss a ha w1 hw1_in; omega
        have ha0_eq2' : G.neighborFinset a0 ∩ S = {s0, t₂} := by
          refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [Finset.card_pair ht20.symm, ha0_eq2])
          have haz := (G.mem_neighborFinset a0 z).mp (Finset.mem_inter.mp hz).1
          have hzS := (Finset.mem_inter.mp hz).2
          rw [hS_eq4] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with rfl | rfl | rfl | rfl
          · simp
          · exact absurd haz (ha_not_sbad a0 ha0A)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
            rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
            · exact absurd rfl ht12
            · exact absurd haz (ha_not_t1 a0 ha0A)
            · simp
            · exact absurd rfl ht12
          · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
            rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
            · exact absurd rfl ht12
            · simp
            · exact absurd haz (ha_not_t1 a0 ha0A)
            · exact absurd rfl ht12
        have ha0_t2 : G.Adj a0 t₂ := (G.mem_neighborFinset a0 t₂).mp
          (Finset.mem_inter.mp (ha0_eq2' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂))).1
        have ha1_t2 : G.Adj a1 t₂ := by
          have ha1_eq2' : G.neighborFinset a1 ∩ S = {s0, t₂} := by
            refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [Finset.card_pair ht20.symm, ha1_eq2])
            have haz := (G.mem_neighborFinset a1 z).mp (Finset.mem_inter.mp hz).1
            have hzS := (Finset.mem_inter.mp hz).2
            rw [hS_eq4] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
            rcases hzS with rfl | rfl | rfl | rfl
            · simp
            · exact absurd haz (ha_not_sbad a1 ha1A)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
              rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
              · exact absurd rfl ht12
              · exact absurd haz (ha_not_t1 a1 ha1A)
              · simp
              · exact absurd rfl ht12
            · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
              rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
              · exact absurd rfl ht12
              · simp
              · exact absurd haz (ha_not_t1 a1 ha1A)
              · exact absurd rfl ht12
          exact (G.mem_neighborFinset a1 t₂).mp
            (Finset.mem_inter.mp (ha1_eq2' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂))).1
        have hw0_t2 : G.Adj w0 t₂ := (G.mem_neighborFinset w0 t₂).mp
          (Finset.mem_inter.mp (hw0_eqS ▸ Finset.mem_erase.mpr ⟨ht2_bad, ht2S⟩)).1
        have hw1_t2 : G.Adj w1 t₂ := (G.mem_neighborFinset w1 t₂).mp
          (Finset.mem_inter.mp (hw1_eqS ▸ Finset.mem_erase.mpr ⟨ht12.symm, ht2S⟩)).1
        have hx_t2 : G.Adj x t₂ := (G.mem_neighborFinset x t₂).mp
          (Finset.mem_inter.mp (hx_eqS ▸ Finset.mem_erase.mpr ⟨ht20, ht2S⟩)).1
        have hdisj : Disjoint F {s0, t₂} :=
          Disjoint.mono Subset.rfl (Finset.insert_subset_iff.mpr ⟨hs0S, Finset.singleton_subset_iff.mpr ht2S⟩) hF_disj_S
        have hsub : F ∪ {s0, t₂} ⊆
            A ∪ (G.neighborFinset a0 ∩ C1) ∪ (G.neighborFinset t₂ ∩ C1) := fun v hv => by
          rcases Finset.mem_union.mp hv with hv | hv
          · have hv_split : v ∈ N0 ∨ v = x := by
              by_cases hvN : v ∈ N0; exact Or.inl hvN
              exact Or.inr (Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_sdiff.mpr ⟨hv, hvN⟩))
            rcases hv_split with hvN | h1
            · have hv_split2 : v ∈ A ∨ v ∈ N0 \ A := by
                by_cases hvA : v ∈ A; exact Or.inl hvA; exact Or.inr (Finset.mem_sdiff.mpr ⟨hvN, hvA⟩)
              rcases hv_split2 with hvA | hvW
              · change v ∈ G.neighborFinset u ∩ C1 at hvA
                rw [hA_eq] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
                rcases hvA with h1 | h1
                · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha0A)
                · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₂ a1).mpr ha1_t2.symm, ha1C⟩)
              · rw [hw_eq] at hvW; simp only [Finset.mem_insert, Finset.mem_singleton] at hvW
                rcases hvW with h1 | h1
                · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₂ w0).mpr hw0_t2.symm, hw0C⟩)
                · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₂ w1).mpr hw1_t2.symm, hw1C⟩)
            · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₂ x).mpr hx_t2.symm, (Finset.mem_sdiff.mp hxF).1⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with h1 | h1
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 s0).mpr ha0s0, hs0C⟩))
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 t₂).mpr ha0_t2, ht2C⟩))
        exact ruleC_loc_of_sub7 ha0C ht2C hua0 ha0_t2 _ hsub
          (by rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair ht20.symm, hF5])
      rcases hw1_not12 with h | h
      · exact hRC (hwin_t s1 s2 (by simp) (by simp) hs12 h)
      · exact hRC (hwin_t s2 s1 (by simp) (by simp) hs12.symm h)
    · have hsbad_sub : G.neighborFinset sbad ∩ C1 ⊆ {x, s0, s1, s2} := fun v hv => by
        have hbv := (G.mem_neighborFinset sbad v).mp (Finset.mem_inter.mp hv).1
        have hvC := (Finset.mem_inter.mp hv).2
        by_cases hvS : v ∈ S
        · rw [hS_eq4] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with rfl | rfl | rfl | rfl
          · simp
          · exact absurd hbv (G.loopless.irrefl _)
          · simp
          · simp
        · have hvF := Finset.mem_sdiff.mpr ⟨hvC, hvS⟩
          by_cases hvN0 : v ∈ N0
          · by_cases hvA : v ∈ A
            · exact absurd hbv.symm (ha_not_sbad v hvA)
            · have hvW : v ∈ N0 \ A := Finset.mem_sdiff.mpr ⟨hvN0, hvA⟩
              rw [hw_eq] at hvW; simp only [Finset.mem_insert, Finset.mem_singleton] at hvW
              rcases hvW with rfl | rfl
              · exact absurd hbv.symm hsbad_not_w0
              · exact absurd hbv.symm hw1_bad
          · have hvx : v = x := Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_sdiff.mpr ⟨hvF, hvN0⟩)
            simp [hvx]
      by_cases hsbad_s0 : G.Adj sbad s0
      · have hsbad_3 := (resid_degC_bounds hres hsbadC).2.2.1 (fun h => hAS sbad hsbadS h)
        dsimp [degC] at hsbad_3
        have hsbad_hit12 : G.Adj sbad s1 ∨ G.Adj sbad s2 := by
          by_contra hno'; push Not at hno'
          have hsub : G.neighborFinset sbad ∩ C1 ⊆ {x, s0} := fun v hv => by
            have h1 := hsbad_sub hv; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            have hbv := (G.mem_neighborFinset sbad v).mp (Finset.mem_inter.mp hv).1
            rcases h1 with rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact absurd hbv hno'.1
            · exact absurd hbv hno'.2
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair (fun h => (Finset.mem_sdiff.mp hxF).2 (h ▸ hs0S)))
          omega
        have hno_both : ∀ a ∈ A, ∀ t₁ t₂ : V, t₁ ∈ ({s1, s2} : Finset V) → t₂ ∈ ({s1, s2} : Finset V) → t₁ ≠ t₂ →
            G.Adj sbad t₁ → ¬ G.Adj a t₂ := fun a ha t₁ t₂ ht₁ ht₂ ht12 hsbad_t1 ha_t2 => by
          have haF := hAF ha; have haC := (Finset.mem_sdiff.mp haF).1
          have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp ha).1
          have has0 : G.Adj a s0 := ((G.mem_neighborFinset s0 a).mp (Finset.mem_inter.mp (hA_sub_N0 ha)).1).symm
          have ht1S : t₁ ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl <;> assumption
          have ht2S : t₂ ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl <;> assumption
          have ht10 : t₁ ≠ s0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl; exact hs10; exact hs20
          have ht20 : t₂ ≠ s0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl; exact hs10; exact hs20
          have hdisj : Disjoint F {s0, t₁, t₂} :=
            Disjoint.mono Subset.rfl (Finset.insert_subset_iff.mpr ⟨hs0S,
              Finset.insert_subset_iff.mpr ⟨ht1S, Finset.singleton_subset_iff.mpr ht2S⟩⟩) hF_disj_S
          have h3c : ({s0, t₁, t₂} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [ht10.symm, ht20.symm]), Finset.card_pair ht12]
          have hsub : F ∪ {s0, t₁, t₂} ⊆
              (G.neighborFinset a ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset sbad ∩ C1) := fun v hv => by
            rcases Finset.mem_union.mp hv with hv | hv
            · by_cases hvN0 : v ∈ N0
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hN0_subC hvN0))
              · have hvx : v = x := Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_sdiff.mpr ⟨hv, hvN0⟩)
                exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset sbad v).mpr (hvx ▸ hsbad_x), (Finset.mem_sdiff.mp hv).1⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a v).mpr has0, hs0C⟩))
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset sbad v).mpr hsbad_t1, hSsub ht1S⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a v).mpr ha_t2, hSsub ht2S⟩))
          exact hRB (ruleB_loc_of_sub haC hs0C hsbadC has0 hsbad_s0.symm (fun h => (Finset.mem_sdiff.mp haF).2 (h ▸ hsbadS)) _ hsub
            (by rw [if_pos (Or.inl hua), Finset.card_union_of_disjoint hdisj, hF5, h3c]))
        have hkill_deg6 : ∀ t₁ t₂ : V, t₁ ∈ ({s1, s2} : Finset V) → t₂ ∈ ({s1, s2} : Finset V) → t₁ ≠ t₂ →
            G.Adj sbad t₁ → False := fun t₁ t₂ ht₁ ht₂ ht12 hsbad_t1 => by
          have ht1S : t₁ ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl <;> assumption
          have ht2S : t₂ ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl <;> assumption
          have ht10 : t₁ ≠ s0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl; exact hs10; exact hs20
          have ht1_bad : t₁ ≠ sbad := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl; exact hs1_bad; exact hs2_bad
          have ht1C : t₁ ∈ C1 := hSsub ht1S
          have ha_t1 : ∀ a ∈ A, G.Adj a t₁ := fun a ha => by
            have haF := hAF ha; have haC := (Finset.mem_sdiff.mp haF).1
            have ha2 : 2 ≤ (G.neighborFinset a ∩ S).card := by rw [hdeg_eqS a haF]; have h := (resid_degC_bounds hres haC).1; dsimp [degC] at h; exact h
            have hna_t2 : ¬ G.Adj a t₂ := hno_both a ha t₁ t₂ ht₁ ht₂ ht12 hsbad_t1
            by_contra hno'
            have hsub : G.neighborFinset a ∩ S ⊆ {s0} := fun z hz => by
              have haz := (G.mem_neighborFinset a z).mp (Finset.mem_inter.mp hz).1
              have hzS := (Finset.mem_inter.mp hz).2
              have hz_cases : z = s0 ∨ z = sbad ∨ z = t₁ ∨ z = t₂ := by
                rw [hS_eq4] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
                rcases hzS with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · rcases ht₁ with h1 | h1 <;> rcases ht₂ with h2 | h2
                  · exact Or.inr (Or.inr (Or.inl h1.symm))
                  · exact Or.inr (Or.inr (Or.inl h1.symm))
                  · exact Or.inr (Or.inr (Or.inr h2.symm))
                  · exact absurd (h1.trans h2.symm) ht12
                · rcases ht₁ with h1 | h1 <;> rcases ht₂ with h2 | h2
                  · exact absurd (h1.trans h2.symm) ht12
                  · exact Or.inr (Or.inr (Or.inr h2.symm))
                  · exact Or.inr (Or.inr (Or.inl h1.symm))
                  · exact Or.inr (Or.inr (Or.inl h1.symm))
              rcases hz_cases with rfl | rfl | rfl | rfl
              · simp
              · exact absurd haz (ha_not_sbad a ha)
              · exact absurd haz hno'
              · exact absurd haz hna_t2
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s0); omega
          have hw0_t1 : G.Adj w0 t₁ := (G.mem_neighborFinset w0 t₁).mp
            (Finset.mem_inter.mp (hw0_eqS ▸ Finset.mem_erase.mpr ⟨ht1_bad, ht1S⟩)).1
          have hx_t1 : G.Adj x t₁ := (G.mem_neighborFinset x t₁).mp
            (Finset.mem_inter.mp (hx_eqS ▸ Finset.mem_erase.mpr ⟨ht10, ht1S⟩)).1
          have hw1_t1 : G.Adj w1 t₁ := by
            by_contra hno'
            have hsub : G.neighborFinset w1 ∩ S ⊆ {s0, t₂} := fun z hz => by
              have h1z := (G.mem_neighborFinset w1 z).mp (Finset.mem_inter.mp hz).1
              have hzS := (Finset.mem_inter.mp hz).2
              rw [hS_eq4] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
              rcases hzS with rfl | rfl | rfl | rfl
              · simp
              · exact absurd h1z hw1_bad
              · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
                rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
                · exact absurd rfl ht12
                · exact absurd h1z hno'
                · simp
                · exact absurd rfl ht12
              · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
                rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
                · exact absurd rfl ht12
                · simp
                · exact absurd h1z hno'
                · exact absurd rfl ht12
            have ht20 : t₂ ≠ s0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl; exact hs10; exact hs20
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair ht20.symm); omega
          have hsub6 : insert sbad F ⊆ G.neighborFinset t₁ ∩ C1 := fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hvF
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₁ v).mpr hsbad_t1.symm, hsbadC⟩
            · have hv_split : v ∈ N0 ∨ v = x := by
                by_cases hvN : v ∈ N0; exact Or.inl hvN
                exact Or.inr (Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_sdiff.mpr ⟨hvF, hvN⟩))
              rcases hv_split with hvN | rfl
              · have hv_split2 : v ∈ A ∨ v ∈ N0 \ A := by
                  by_cases hvA : v ∈ A; exact Or.inl hvA; exact Or.inr (Finset.mem_sdiff.mpr ⟨hvN, hvA⟩)
                rcases hv_split2 with hvA | hvW
                · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₁ v).mpr (ha_t1 v hvA).symm, (Finset.mem_sdiff.mp (hAF hvA)).1⟩
                · rw [hw_eq] at hvW; simp only [Finset.mem_insert, Finset.mem_singleton] at hvW
                  rcases hvW with rfl | rfl
                  · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₁ v).mpr hw0_t1.symm, hw0C⟩
                  · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₁ v).mpr hw1_t1.symm, hw1C⟩
              · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₁ v).mpr hx_t1.symm, (Finset.mem_sdiff.mp hxF).1⟩
          have hc := Finset.card_le_card hsub6
          rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 hsbadS), hF5] at hc
          have hle5 := (resid_degC_bounds hres ht1C).2.1
          dsimp [degC] at hle5; omega
        rcases hsbad_hit12 with h | h
        · exact hkill_deg6 s1 s2 (by simp) (by simp) hs12 h
        · exact hkill_deg6 s2 s1 (by simp) (by simp) hs12.symm h
      · have hsbad_3 := (resid_degC_bounds hres hsbadC).2.2.1 (fun h => hAS sbad hsbadS h)
        dsimp [degC] at hsbad_3
        have hsbad_eq3 : G.neighborFinset sbad ∩ C1 = {x, s1, s2} := by
          refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by
            rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => (Finset.mem_sdiff.mp hxF).2 (h ▸ hs1S), fun h => (Finset.mem_sdiff.mp hxF).2 (h ▸ hs2S)⟩),
                Finset.card_pair hs12]; exact hsbad_3)
          have h1 := hsbad_sub hv; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          have hbv := (G.mem_neighborFinset sbad v).mp (Finset.mem_inter.mp hv).1
          rcases h1 with rfl | rfl | rfl | rfl
          · simp
          · exact absurd hbv hsbad_s0
          · simp
          · simp
        have hsbad_s1 : G.Adj sbad s1 := (G.mem_neighborFinset sbad s1).mp
          (Finset.mem_inter.mp (hsbad_eq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self s1 _))).1
        have hsbad_s2 : G.Adj sbad s2 := (G.mem_neighborFinset sbad s2).mp
          (Finset.mem_inter.mp (hsbad_eq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self s2)))).1
        have ha0_hit12 : G.Adj a0 s1 ∨ G.Adj a0 s2 := by
          by_contra hno'; push Not at hno'
          have hsub : G.neighborFinset a0 ∩ S ⊆ {s0} := fun z hz => by
            have haz := (G.mem_neighborFinset a0 z).mp (Finset.mem_inter.mp hz).1
            have hzS := (Finset.mem_inter.mp hz).2
            rw [hS_eq4] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
            rcases hzS with rfl | rfl | rfl | rfl
            · simp
            · exact absurd haz (ha_not_sbad a0 ha0A)
            · exact absurd haz hno'.1
            · exact absurd haz hno'.2
          have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s0); omega
        have hwin_sbad : ∀ t₁ t₂ : V, t₁ ∈ ({s1, s2} : Finset V) → t₂ ∈ ({s1, s2} : Finset V) → t₁ ≠ t₂ →
            G.Adj a0 t₁ → RuleB_loc G u C1 := fun t₁ t₂ ht₁ ht₂ ht12 ha0_t1 => by
          have ht1S : t₁ ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl <;> assumption
          have ht2S : t₂ ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl <;> assumption
          have ht10 : t₁ ≠ s0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl; exact hs10; exact hs20
          have ht20 : t₂ ≠ s0 := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl; exact hs10; exact hs20
          have ht1_bad : t₁ ≠ sbad := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl; exact hs1_bad; exact hs2_bad
          have ht1C : t₁ ∈ C1 := hSsub ht1S
          have ht2C : t₂ ∈ C1 := hSsub ht2S
          have hsbad_t1 : G.Adj sbad t₁ := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁; rcases ht₁ with rfl | rfl; exact hsbad_s1; exact hsbad_s2
          have hsbad_t2 : G.Adj sbad t₂ := by simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂; rcases ht₂ with rfl | rfl; exact hsbad_s1; exact hsbad_s2
          have hw0_t1 : G.Adj w0 t₁ := (G.mem_neighborFinset w0 t₁).mp
            (Finset.mem_inter.mp (hw0_eqS ▸ Finset.mem_erase.mpr ⟨ht1_bad, ht1S⟩)).1
          have hx_t1 : G.Adj x t₁ := (G.mem_neighborFinset x t₁).mp
            (Finset.mem_inter.mp (hx_eqS ▸ Finset.mem_erase.mpr ⟨ht10, ht1S⟩)).1
          have hw1_t1 : G.Adj w1 t₁ := by
            by_contra hno'
            have hsub : G.neighborFinset w1 ∩ S ⊆ {s0, t₂} := fun z hz => by
              have h1z := (G.mem_neighborFinset w1 z).mp (Finset.mem_inter.mp hz).1
              have hzS := (Finset.mem_inter.mp hz).2
              rw [hS_eq4] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
              rcases hzS with rfl | rfl | rfl | rfl
              · simp
              · exact absurd h1z hw1_bad
              · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
                rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
                · exact absurd rfl ht12
                · exact absurd h1z hno'
                · simp
                · exact absurd rfl ht12
              · simp only [Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
                rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
                · exact absurd rfl ht12
                · simp
                · exact absurd h1z hno'
                · exact absurd rfl ht12
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_pair ht20.symm); omega
          have h8_card : ({s0, t₁, t₂, sbad, x, w0, w1, a0} : Finset V).card = 8 := by
            have ht2_bad : t₂ ≠ sbad := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂
              rcases ht₂ with rfl | rfl; exact hs1_bad; exact hs2_bad
            have hS4' : ({s0, t₁, t₂, sbad} : Finset V).card = 4 :=
              Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨ht10.symm, ht20.symm, hsbad0.symm⟩) |>.trans
                (by rw [Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨ht12, ht1_bad⟩),
                    Finset.card_pair ht2_bad])
            have hF4' : ({x, w0, w1, a0} : Finset V).card = 4 :=
              Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hx_notN0 (h ▸ hw0N0), fun h => hx_notN0 (h ▸ hw1N0), fun h => hx_notN0 (h ▸ ha0N0)⟩) |>.trans
                (by rw [Finset.card_insert_of_notMem (by
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                      exact ⟨hw01, fun h => (h ▸ hw0_notA) ha0A⟩),
                    Finset.card_pair (fun h => (h ▸ hw1_notA) ha0A)])
            have hdisj : Disjoint ({x, w0, w1, a0} : Finset V) ({s0, t₁, t₂, sbad} : Finset V) :=
              Disjoint.mono (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption)
                hF_disj_S
            have hc := Finset.card_union_of_disjoint hdisj
            rw [hF4', hS4'] at hc
            have hu : ({x, w0, w1, a0} : Finset V) ∪ {s0, t₁, t₂, sbad} = {s0, t₁, t₂, sbad, x, w0, w1, a0} := by
              ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) <;> simp
              · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
            rw [← hu]; exact hc
          have hsub : ({s0, t₁, t₂, sbad, x, w0, w1, a0} : Finset V) ⊆
              (G.neighborFinset a0 ∩ C1) ∪ (G.neighborFinset t₁ ∩ C1) ∪ (G.neighborFinset sbad ∩ C1) := fun v hv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 s0).mpr ha0s0, hs0C⟩))
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 t₁).mpr ha0_t1, ht1C⟩))
            · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset sbad t₂).mpr hsbad_t2, ht2C⟩)
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₁ sbad).mpr hsbad_t1.symm, hsbadC⟩))
            · rw [h1]; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset sbad x).mpr hsbad_x, (Finset.mem_sdiff.mp hxF).1⟩)
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₁ w0).mpr hw0_t1.symm, hw0C⟩))
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₁ w1).mpr hw1_t1.symm, hw1C⟩))
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t₁ a0).mpr ha0_t1.symm, ha0C⟩))
          exact ruleB_loc_of_sub ha0C ht1C hsbadC ha0_t1 hsbad_t1.symm (fun h => (Finset.mem_sdiff.mp ha0F).2 (h ▸ hsbadS)) _ hsub
            (by rw [if_pos (Or.inl hua0), h8_card])
        rcases ha0_hit12 with h | h
        · exact hRB (hwin_sbad s1 s2 (by simp) (by simp) hs12 h)
        · exact hRB (hwin_sbad s2 s1 (by simp) (by simp) hs12.symm h)

/- ## Section 3: `k = 3` Closure (`h11k_k3`) -/

lemma hamPath9_of_cover {G : SimpleGraph V} [DecidableRel G.Adj]
    {C1 : Finset V} {u : V} (hC1 : C1.card = 9)
    (g : Fin 9 → V) (hmem : ∀ i : Fin 9, g i ∈ C1)
    (hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v)
    (hu0 : G.Adj u (g 0))
    (hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ)) :
    HasHamPathFromNuCellA G C1 u := by
  have hsub : C1 ⊆ Finset.univ.image g := fun v hv => by
    obtain ⟨i, rfl⟩ := hcov v hv
    exact Finset.mem_image_of_mem g (Finset.mem_univ i)
  have hcard_eq : (Finset.univ.image g).card = (Finset.univ : Finset (Fin 9)).card := by
    have h1 : 9 ≤ (Finset.univ.image g).card := hC1.symm.trans_le (Finset.card_le_card hsub)
    have h2 : (Finset.univ.image g).card ≤ 9 := Finset.card_image_le.trans_eq (by simp)
    have h3 : (Finset.univ : Finset (Fin 9)).card = 9 := by simp
    omega
  have hinj : Function.Injective g := fun i j hij =>
    Finset.card_image_iff.mp hcard_eq (Finset.mem_univ i) (Finset.mem_univ j) hij
  exact hasHamPath_of_fin9 hC1 g hinj hmem hu0 hadj

lemma conn_ge2_exists_adj {G : SimpleGraph V} {K : Finset V}
    (hconn : (G.induce (K : Set V)).Connected) {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    ∃ z ∈ K, G.Adj x z := by
  obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact absurd rfl hxy
  | @cons _ z _ h _ => exact ⟨z.1, z.2, h⟩

lemma conn_card3_missing_adj {G : SimpleGraph V} {K : Finset V}
    (hconn : (G.induce (K : Set V)).Connected) {c0 c1 c2 : V}
    (hK : K = {c0, c1, c2}) (hc01 : c0 ≠ c1) (hc02 : c0 ≠ c2) (hc12 : c1 ≠ c2)
    (hno : ¬ G.Adj c0 c1) : G.Adj c0 c2 ∧ G.Adj c1 c2 := by
  have hc0 : c0 ∈ K := by rw [hK]; simp
  have hc1 : c1 ∈ K := by rw [hK]; simp
  have hc2 : c2 ∈ K := by rw [hK]; simp
  obtain ⟨z0, hz0K, hz0⟩ := conn_ge2_exists_adj hconn hc0 hc1 hc01
  rw [hK] at hz0K; simp only [Finset.mem_insert, Finset.mem_singleton] at hz0K
  have h02 : G.Adj c0 c2 := by
    rcases hz0K with rfl | rfl | rfl
    · exact absurd hz0 (G.loopless.irrefl _)
    · exact absurd hz0 hno
    · exact hz0
  obtain ⟨z1, hz1K, hz1⟩ := conn_ge2_exists_adj hconn hc1 hc0 hc01.symm
  rw [hK] at hz1K; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1K
  have h12 : G.Adj c1 c2 := by
    rcases hz1K with rfl | rfl | rfl
    · exact absurd hz1.symm hno
    · exact absurd hz1 (G.loopless.irrefl _)
    · exact hz1
  exact ⟨h02, h12⟩

private lemma h11k_k3_6singletons {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS3 : S.card = 3)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hbiU : comps.biUnion id = C1 \ S)
    (hsum : ∑ K ∈ comps, K.card = 9 - S.card)
    (hc6 : 6 ≤ comps.card) : False := by
  classical
  let A := G.neighborFinset u ∩ C1
  let F := C1 \ S
  have hF6 : F.card = 6 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS3]
  have hK1 : ∀ K ∈ comps, K.card = 1 := by
    have hge1 : ∀ K ∈ comps, 1 ≤ K.card := fun K hK => Finset.card_pos.mpr (hcomps K hK).2.1
    by_contra hno; push Not at hno
    obtain ⟨K0, hK0, hne1⟩ := hno
    have hge2 : 2 ≤ K0.card := by have := hge1 K0 hK0; omega
    have hsum_er : ∑ K ∈ comps.erase K0, 1 ≤ ∑ K ∈ comps.erase K0, K.card :=
      Finset.sum_le_sum fun K hK => hge1 K (Finset.mem_erase.mp hK).2
    have hsplit : ∑ K ∈ comps, K.card = K0.card + ∑ K ∈ comps.erase K0, K.card :=
      (Finset.add_sum_erase comps Finset.card hK0).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem hK0, smul_eq_mul, mul_one] at hsum_er
    omega
  have hFindep : ∀ v ∈ F, ∀ w ∈ F, ¬ G.Adj v w := fun v hv w hw hvw => by
    have hv' : v ∈ comps.biUnion id := by rw [hbiU]; exact hv
    obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv'
    have hwK : w ∈ K := (hcomps K hK).2.2.2.1 v hvK w hw hvw
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hK1 K hK)
    rw [hx] at hvK hwK; rw [Finset.mem_singleton.mp hvK, Finset.mem_singleton.mp hwK] at hvw
    exact (G.loopless.irrefl _) hvw
  have hN_subS : ∀ v ∈ F, G.neighborFinset v ∩ C1 ⊆ S := fun v hv w hw => by
    obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
    by_contra hwS
    exact hFindep v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) ((G.mem_neighborFinset v w).mp hvw)
  have hdeg_eqS : ∀ v ∈ F, (G.neighborFinset v ∩ S).card = degC G C1 v := fun v hv => by
    congr 1; ext w; simp only [Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hSsub h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hN_subS v hv (Finset.mem_inter.mpr ⟨h1, h2⟩)⟩⟩
  have hsum_ge16 : 16 ≤ ∑ s ∈ S, (G.neighborFinset s ∩ F).card := by
    rw [sum_inter_adj_eq S F]
    have hge_v : ∀ v ∈ F, 3 - (if v ∈ A then 1 else 0) ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
      rw [hdeg_eqS v hv]; dsimp [degC]
      have hbd := resid_degC_bounds hres (Finset.mem_sdiff.mp hv).1
      dsimp [degC] at hbd
      by_cases hvA : v ∈ A
      · rw [if_pos hvA]; have := hbd.1; omega
      · rw [if_neg hvA]; have := hbd.2.2.1 hvA; omega
    have hsum1 := Finset.sum_le_sum hge_v
    have hFA : (F ∩ A).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hA2
    have hsum2 : ∑ v ∈ F, (3 - if v ∈ A then 1 else 0) + ∑ v ∈ F, (if v ∈ A then 1 else 0) = 18 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ F, ((3 - if v ∈ A then 1 else 0) + if v ∈ A then 1 else 0)
          = ∑ _v ∈ F, 3 := Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
        _ = 18 := by rw [Finset.sum_const, smul_eq_mul, hF6]
    have hsumA : ∑ v ∈ F, (if v ∈ A then 1 else 0) = (F ∩ A).card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    omega
  have hex_s0 : ∃ s0 ∈ S, 6 ≤ (G.neighborFinset s0 ∩ F).card := by
    by_contra hno; push Not at hno
    have hle := Finset.sum_le_sum fun s hs => Nat.le_of_lt_succ (hno s hs)
    rw [Finset.sum_const, smul_eq_mul, hS3] at hle; omega
  obtain ⟨s0, hs0S, hs0_6⟩ := hex_s0
  have hle5 := (resid_degC_bounds hres (hSsub hs0S)).2.1
  dsimp [degC] at hle5
  have hle_c : (G.neighborFinset s0 ∩ F).card ≤ (G.neighborFinset s0 ∩ C1).card :=
    Finset.card_le_card (Finset.inter_subset_inter Subset.rfl Finset.sdiff_subset)
  omega

private lemma h11k_k3_11112 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS3 : S.card = 3)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hbiU : comps.biUnion id = C1 \ S)
    (hsum : ∑ K ∈ comps, K.card = 9 - S.card)
    (hc5 : comps.card = 5) : RuleB_loc G u C1 := by
  classical
  let A := G.neighborFinset u ∩ C1
  let F := C1 \ S
  have hF6 : F.card = 6 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS3]
  have hF_disj_S : Disjoint F S := Finset.sdiff_disjoint
  have hex2 : ∃ K2 ∈ comps, K2.card = 2 := by
    by_contra hno; push Not at hno
    have hle1 : ∀ K ∈ comps, K.card = 1 := fun K hK => by
      have hge1 := Finset.card_pos.mpr (hcomps K hK).2.1
      by_contra hne1
      have hge3 : 3 ≤ K.card := by have := hno K hK; omega
      have hsum_er : ∑ K' ∈ comps.erase K, 1 ≤ ∑ K' ∈ comps.erase K, K'.card :=
        Finset.sum_le_sum fun K' hK' => Finset.card_pos.mpr (hcomps K' (Finset.mem_erase.mp hK').2).2.1
      have hsplit : ∑ K' ∈ comps, K'.card = K.card + ∑ K' ∈ comps.erase K, K'.card :=
        (Finset.add_sum_erase comps Finset.card hK).symm
      rw [Finset.sum_const, Finset.card_erase_of_mem hK, smul_eq_mul, mul_one, hc5] at hsum_er
      omega
    have heq5 : ∑ K ∈ comps, K.card = 5 := by
      calc ∑ K ∈ comps, K.card = ∑ _K ∈ comps, 1 := Finset.sum_congr rfl hle1
        _ = 5 := by rw [Finset.sum_const, smul_eq_mul, hc5]
    omega
  obtain ⟨K2, hK2_in, hK2_card⟩ := hex2
  let I_comps := comps.erase K2
  have hI_card : I_comps.card = 4 := by rw [Finset.card_erase_of_mem hK2_in, hc5]
  have hI1 : ∀ K ∈ I_comps, K.card = 1 := fun K hK => by
    have hK_in := (Finset.mem_erase.mp hK).2
    have hge1 : ∀ K' ∈ I_comps, 1 ≤ K'.card := fun K' hK' =>
      Finset.card_pos.mpr (hcomps K' (Finset.mem_erase.mp hK').2).2.1
    by_contra hne1
    have hge2 : 2 ≤ K.card := by have := hge1 K hK; omega
    have hsum_er : ∑ K' ∈ I_comps.erase K, 1 ≤ ∑ K' ∈ I_comps.erase K, K'.card :=
      Finset.sum_le_sum fun K' hK' => hge1 K' (Finset.mem_erase.mp hK').2
    have hsplit1 : ∑ K' ∈ comps, K'.card = K2.card + ∑ K' ∈ I_comps, K'.card :=
      (Finset.add_sum_erase comps Finset.card hK2_in).symm
    have hsplit2 : ∑ K' ∈ I_comps, K'.card = K.card + ∑ K' ∈ I_comps.erase K, K'.card :=
      (Finset.add_sum_erase I_comps Finset.card hK).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem hK, smul_eq_mul, mul_one, hI_card] at hsum_er
    omega
  let I := I_comps.biUnion id
  have hI_card4 : I.card = 4 := by
    refine (Finset.card_biUnion (fun a ha b hb hab =>
      hdisj a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab)).trans ?_
    calc ∑ K ∈ I_comps, K.card = ∑ _K ∈ I_comps, 1 := Finset.sum_congr rfl fun K hK => hI1 K hK
      _ = 4 := by rw [Finset.sum_const, smul_eq_mul, hI_card, mul_one]
  have hI_subF : I ⊆ F := Finset.biUnion_subset.mpr fun K hK => (hcomps K (Finset.mem_erase.mp hK).2).1
  have hIK2_disj : Disjoint I K2 := (Finset.disjoint_biUnion_left _ _ _).mpr fun K hK =>
    hdisj K (Finset.mem_erase.mp hK).2 K2 hK2_in (Finset.mem_erase.mp hK).1
  have hK2_subF : K2 ⊆ F := (hcomps K2 hK2_in).1
  have hIK2_eqF : I ∪ K2 = F := by
    dsimp [I, I_comps, F]; rw [← hbiU]; ext v; simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_erase]
    constructor
    · rintro (⟨K, ⟨_, hK⟩, hv⟩ | hv)
      · exact ⟨K, hK, hv⟩
      · exact ⟨K2, hK2_in, hv⟩
    · rintro ⟨K, hK, hv⟩
      by_cases he : K = K2
      · exact Or.inr (he ▸ hv)
      · exact Or.inl ⟨K, ⟨he, hK⟩, hv⟩
  have hI_subS : ∀ v ∈ I, G.neighborFinset v ∩ C1 ⊆ S := fun v hv w hw => by
    obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
    have hadj := (G.mem_neighborFinset v w).mp hvw
    obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hI1 K hK)
    by_contra hwS
    have hwK : w ∈ K := (hcomps K (Finset.mem_erase.mp hK).2).2.2.2.1 v hvK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hadj
    rw [hx] at hvK hwK; rw [Finset.mem_singleton.mp hvK, Finset.mem_singleton.mp hwK] at hadj
    exact (G.loopless.irrefl _) hadj
  have hK2_sub : ∀ v ∈ K2, G.neighborFinset v ∩ C1 ⊆ K2 ∪ S := fun v hv w hw => by
    obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
    by_cases hwS : w ∈ S
    · exact Finset.mem_union_right _ hwS
    · exact Finset.mem_union_left _ ((hcomps K2 hK2_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩)
        ((G.mem_neighborFinset v w).mp hvw))
  have hI_eqS : ∀ v ∈ I, v ∉ A → G.neighborFinset v ∩ S = S := fun v hv hvA => by
    have hvC := (Finset.mem_sdiff.mp (hI_subF hv)).1
    have h3 := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at h3
    have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ S :=
      fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hI_subS v hv hz⟩
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS3]; exact h3.trans (Finset.card_le_card hsub))
  have hsum_ge14 : 14 ≤ ∑ s ∈ S, (G.neighborFinset s ∩ F).card := by
    rw [sum_inter_adj_eq S F]
    have hge_I : ∀ v ∈ I, 3 - (if v ∈ A then 1 else 0) ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
      have hvC := (Finset.mem_sdiff.mp (hI_subF hv)).1
      have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ S :=
        fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hI_subS v hv hz⟩
      have hle := Finset.card_le_card hsub
      have hbd := resid_degC_bounds hres hvC; dsimp [degC] at hbd
      by_cases hvA : v ∈ A
      · rw [if_pos hvA]; have := hbd.1; omega
      · rw [if_neg hvA]; have := hbd.2.2.1 hvA; omega
    have hge_K2 : ∀ v ∈ K2, 2 - (if v ∈ A then 1 else 0) ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
      have hvC := (Finset.mem_sdiff.mp (hK2_subF hv)).1
      have hsub : G.neighborFinset v ∩ C1 ⊆ (K2.erase v) ∪ (G.neighborFinset v ∩ S) := fun z hz => by
        have hzv := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1
        have h1 := hK2_sub v hv hz
        rcases Finset.mem_union.mp h1 with hzK | hzS
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hzv), hzK⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzS⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hKe : (K2.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hK2_card]
      have hbd := resid_degC_bounds hres hvC; dsimp [degC] at hbd
      by_cases hvA : v ∈ A
      · rw [if_pos hvA]; have := hbd.1; omega
      · rw [if_neg hvA]; have := hbd.2.2.1 hvA; omega
    have hs1 : ∑ v ∈ I, (3 - if v ∈ A then 1 else 0) ≤ ∑ v ∈ I, (G.neighborFinset v ∩ S).card :=
      Finset.sum_le_sum hge_I
    have hs2 : ∑ v ∈ K2, (2 - if v ∈ A then 1 else 0) ≤ ∑ v ∈ K2, (G.neighborFinset v ∩ S).card :=
      Finset.sum_le_sum hge_K2
    have hsplitF : ∑ v ∈ F, (G.neighborFinset v ∩ S).card =
        ∑ v ∈ I, (G.neighborFinset v ∩ S).card + ∑ v ∈ K2, (G.neighborFinset v ∩ S).card := by
      rw [← hIK2_eqF, Finset.sum_union hIK2_disj]
    have hsumI : ∑ v ∈ I, (3 - if v ∈ A then 1 else 0) + ∑ v ∈ I, (if v ∈ A then 1 else 0) = 12 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ I, ((3 - if v ∈ A then 1 else 0) + if v ∈ A then 1 else 0)
          = ∑ _v ∈ I, 3 := Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
        _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hI_card4]
    have hsumK2 : ∑ v ∈ K2, (2 - if v ∈ A then 1 else 0) + ∑ v ∈ K2, (if v ∈ A then 1 else 0) = 4 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ K2, ((2 - if v ∈ A then 1 else 0) + if v ∈ A then 1 else 0)
          = ∑ _v ∈ K2, 2 := Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
        _ = 4 := by rw [Finset.sum_const, smul_eq_mul, hK2_card]
    have hAI : ∑ v ∈ I, (if v ∈ A then 1 else 0) = (I ∩ A).card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    have hAK2 : ∑ v ∈ K2, (if v ∈ A then 1 else 0) = (K2 ∩ A).card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    have hIA_le : (I ∩ A).card + (K2 ∩ A).card ≤ 2 := by
      rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hIK2_disj)]
      exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans_eq hA2
    omega
  have hex_s0 : ∃ s0 ∈ S, 5 ≤ (G.neighborFinset s0 ∩ F).card := by
    by_contra hno; push Not at hno
    have hle := Finset.sum_le_sum fun s hs => Nat.le_of_lt_succ (hno s hs)
    rw [Finset.sum_const, smul_eq_mul, hS3] at hle; omega
  obtain ⟨s0, hs0S, hs0_5⟩ := hex_s0
  let N0 := G.neighborFinset s0 ∩ F
  have hN0_ge5 : 5 ≤ N0.card := hs0_5
  have hN0_subF : N0 ⊆ F := Finset.inter_subset_right
  have hN0_subC : N0 ⊆ G.neighborFinset s0 ∩ C1 :=
    Finset.inter_subset_inter Subset.rfl Finset.sdiff_subset
  have hs0C : s0 ∈ C1 := hSsub hs0S
  have hs0_notA : s0 ∉ A := fun hs0A => by
    have hle4 := (resid_degC_bounds hres hs0C).2.2.2 hs0A; dsimp [degC] at hle4
    have := Finset.card_le_card hN0_subC; omega
  have hex_w1 : ∃ w1 ∈ I \ A, True := by
    have hpos : 0 < (I \ A).card := by
      have := Finset.card_sdiff_add_card_inter I A
      have hle : (I ∩ A).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hA2
      omega
    obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hpos
    exact ⟨w1, hw1, trivial⟩
  obtain ⟨w1, hw1_in, _⟩ := hex_w1
  have hw1I : w1 ∈ I := (Finset.mem_sdiff.mp hw1_in).1
  have hw1_notA : w1 ∉ A := (Finset.mem_sdiff.mp hw1_in).2
  have hw1F : w1 ∈ F := hI_subF hw1I
  have hw1C : w1 ∈ C1 := (Finset.mem_sdiff.mp hw1F).1
  have hw1_eqS := hI_eqS w1 hw1I hw1_notA
  have hw1_hitS : ∀ s ∈ S, G.Adj w1 s := fun s hs =>
    (G.mem_neighborFinset w1 s).mp (Finset.mem_inter.mp (hw1_eqS ▸ hs)).1
  have hs0w1 : G.Adj s0 w1 := (hw1_hitS s0 hs0S).symm
  by_cases hAS : ∃ s1 ∈ S, s1 ∈ A
  · obtain ⟨s1, hs1S, hs1A⟩ := hAS
    have hs10 : s1 ≠ s0 := fun h => hs0_notA (h ▸ hs1A)
    have hs1C : s1 ∈ C1 := hSsub hs1S
    have hus1 : G.Adj u s1 := (G.mem_neighborFinset u s1).mp (Finset.mem_inter.mp hs1A).1
    have hw1s1 : G.Adj w1 s1 := hw1_hitS s1 hs1S
    have hdisj : Disjoint N0 S := Disjoint.mono hN0_subF Subset.rfl hF_disj_S
    have hsub : N0 ∪ S ⊆ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w1 ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hN0_subC hv))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v).mpr (hw1_hitS v hv), hSsub hv⟩))
    exact ruleB_loc_of_sub hs0C hw1C hs1C hs0w1 hw1s1 hs10.symm _ hsub
      (by rw [if_pos (Or.inr (Or.inr hus1)), Finset.card_union_of_disjoint hdisj, hS3]; omega)
  · push Not at hAS
    have hAF : A ⊆ F := fun v hv => Finset.mem_sdiff.mpr ⟨Finset.inter_subset_right hv, fun hvS => hAS v hvS hv⟩
    have hex_a : ∃ a ∈ A, a ∈ N0 := by
      by_contra hno; push Not at hno
      have hsub : A ⊆ F \ N0 := fun v hv => Finset.mem_sdiff.mpr ⟨hAF hv, hno v hv⟩
      have hc1 : (F \ N0).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hN0_subF, hF6]; omega
      have hc2 := Finset.card_le_card hsub
      change A.card ≤ (F \ N0).card at hc2
      have hA2' : A.card = 2 := hA2
      omega
    obtain ⟨a, haA, haN0⟩ := hex_a
    have haF : a ∈ F := hAF haA
    have haC : a ∈ C1 := (Finset.mem_sdiff.mp haF).1
    have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_inter.mp haA).1
    have has0 : G.Adj a s0 := ((G.mem_neighborFinset s0 a).mp (Finset.mem_inter.mp haN0).1).symm
    have haw1 : a ≠ w1 := fun h => hw1_notA (h ▸ haA)
    have hdisj : Disjoint N0 S := Disjoint.mono hN0_subF Subset.rfl hF_disj_S
    have hsub : N0 ∪ S ⊆ (G.neighborFinset a ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w1 ∩ C1) := fun v hv => by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hN0_subC hv))
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v).mpr (hw1_hitS v hv), hSsub hv⟩)
    exact ruleB_loc_of_sub haC hs0C hw1C has0 hs0w1 haw1 _ hsub
      (by rw [if_pos (Or.inl hua), Finset.card_union_of_disjoint hdisj, hS3]; omega)

private lemma h11k_k3_1122 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS3 : S.card = 3)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hbiU : comps.biUnion id = C1 \ S)
    (hsum : ∑ K ∈ comps, K.card = 9 - S.card)
    (hc4 : comps.card = 4) (hle2 : ∀ K ∈ comps, K.card ≤ 2) :
    RuleB_loc G u C1 := by
  classical
  let A := G.neighborFinset u ∩ C1
  let F := C1 \ S
  have hF6 : F.card = 6 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS3]
  have hF_disj_S : Disjoint F S := Finset.sdiff_disjoint
  let I_comps := comps.filter (fun K => K.card = 1)
  let P_comps := comps.filter (fun K => K.card = 2)
  have hIP_disj : Disjoint I_comps P_comps := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hIP_eq : I_comps ∪ P_comps = comps := by
    ext K; simp only [Finset.mem_union, Finset.mem_filter, I_comps, P_comps]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hK
      have h1 := Finset.card_pos.mpr (hcomps K hK).2.1
      have h2 := hle2 K hK
      have hcases : K.card = 1 ∨ K.card = 2 := by omega
      rcases hcases with h | h
      · exact Or.inl ⟨hK, h⟩
      · exact Or.inr ⟨hK, h⟩
  have hP_card : P_comps.card = 2 := by
    have hsum_split : ∑ K ∈ comps, K.card = ∑ K ∈ I_comps, K.card + ∑ K ∈ P_comps, K.card := by
      rw [← hIP_eq, Finset.sum_union hIP_disj]
    have hsumI : ∑ K ∈ I_comps, K.card = I_comps.card := by
      calc ∑ K ∈ I_comps, K.card = ∑ _K ∈ I_comps, 1 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
        _ = I_comps.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hsumP : ∑ K ∈ P_comps, K.card = 2 * P_comps.card := by
      calc ∑ K ∈ P_comps, K.card = ∑ _K ∈ P_comps, 2 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
        _ = 2 * P_comps.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcard_eq : I_comps.card + P_comps.card = 4 := by
      rw [← Finset.card_union_of_disjoint hIP_disj, hIP_eq, hc4]
    omega
  have hI_card : I_comps.card = 2 := by
    have hcard_eq : I_comps.card + P_comps.card = 4 := by
      rw [← Finset.card_union_of_disjoint hIP_disj, hIP_eq, hc4]
    omega
  let I := I_comps.biUnion id
  let P := P_comps.biUnion id
  have hI_subF : I ⊆ F := Finset.biUnion_subset.mpr fun K hK => (hcomps K (Finset.mem_filter.mp hK).1).1
  have hP_subF : P ⊆ F := Finset.biUnion_subset.mpr fun K hK => (hcomps K (Finset.mem_filter.mp hK).1).1
  have hIP_disjV : Disjoint I P := (Finset.disjoint_biUnion_left _ _ _).mpr fun K1 h1 =>
    (Finset.disjoint_biUnion_right _ _ _).mpr fun K2 h2 =>
      hdisj K1 (Finset.mem_filter.mp h1).1 K2 (Finset.mem_filter.mp h2).1
        (fun h => Finset.disjoint_left.mp hIP_disj h1 (h ▸ h2))
  have hIP_eqF : I ∪ P = F := by
    dsimp [I, P, F]; rw [← hbiU]; ext v; simp only [Finset.mem_union, Finset.mem_biUnion, id_eq]
    constructor
    · rintro (⟨K, hK, hv⟩ | ⟨K, hK, hv⟩)
      · exact ⟨K, (Finset.mem_filter.mp hK).1, hv⟩
      · exact ⟨K, (Finset.mem_filter.mp hK).1, hv⟩
    · rintro ⟨K, hK, hv⟩
      have hmem := hIP_eq ▸ hK
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Or.inl ⟨K, h1, hv⟩
      · exact Or.inr ⟨K, h2, hv⟩
  have hI_card2 : I.card = 2 := by
    refine (Finset.card_biUnion (fun a ha b hb hab =>
      hdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)).trans ?_
    calc ∑ K ∈ I_comps, K.card = ∑ _K ∈ I_comps, 1 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
      _ = 2 := by rw [Finset.sum_const, smul_eq_mul, hI_card, mul_one]
  have hP_card4 : P.card = 4 := by
    refine (Finset.card_biUnion (fun a ha b hb hab =>
      hdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)).trans ?_
    calc ∑ K ∈ P_comps, K.card = ∑ _K ∈ P_comps, 2 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
      _ = 4 := by rw [Finset.sum_const, smul_eq_mul, hP_card]
  have hI_subS : ∀ v ∈ I, G.neighborFinset v ∩ C1 ⊆ S := fun v hv w hw => by
    obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
    have hadj := (G.mem_neighborFinset v w).mp hvw
    obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hK).2
    by_contra hwS
    have hwK : w ∈ K := (hcomps K (Finset.mem_filter.mp hK).1).2.2.2.1 v hvK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hadj
    rw [hx] at hvK hwK; rw [Finset.mem_singleton.mp hvK, Finset.mem_singleton.mp hwK] at hadj
    exact (G.loopless.irrefl _) hadj
  have hI_deg2 : ∀ v ∈ I, 2 ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
    have hvC := (Finset.mem_sdiff.mp (hI_subF hv)).1
    have hbd := (resid_degC_bounds hres hvC).1; dsimp [degC] at hbd
    have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ S :=
      fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hI_subS v hv hz⟩
    exact hbd.trans (Finset.card_le_card hsub)
  have hI_eqS : ∀ v ∈ I, v ∉ A → G.neighborFinset v ∩ S = S := fun v hv hvA => by
    have hvC := (Finset.mem_sdiff.mp (hI_subF hv)).1
    have hbd := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at hbd
    have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ S :=
      fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hI_subS v hv hz⟩
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS3]; exact hbd.trans (Finset.card_le_card hsub))
  have hP_deg_ge1 : ∀ v ∈ P, 1 ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
    obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv
    have hK_in := (Finset.mem_filter.mp hK).1
    have hK2 := (Finset.mem_filter.mp hK).2
    have hvC := (Finset.mem_sdiff.mp (hP_subF hv)).1
    have hbd := (resid_degC_bounds hres hvC).1; dsimp [degC] at hbd
    have hsub : G.neighborFinset v ∩ C1 ⊆ (K.erase v) ∪ (G.neighborFinset v ∩ S) := fun z hz => by
      have hzv := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1
      have hzC := (Finset.mem_inter.mp hz).2
      by_cases hzS : z ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzS⟩)
      · have hzK := (hcomps K hK_in).2.2.2.1 v hvK z (Finset.mem_sdiff.mpr ⟨hzC, hzS⟩) hzv
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hzv), hzK⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKe : (K.erase v).card = 1 := by
      have h' : (id K).card = 2 := hK2
      exact (Finset.card_erase_of_mem hvK).trans (by rw [h'])
    omega
  have hP_deg_ge2 : ∀ v ∈ P, v ∉ A → 2 ≤ (G.neighborFinset v ∩ S).card := fun v hv hvA => by
    obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv
    have hK_in := (Finset.mem_filter.mp hK).1
    have hK2 := (Finset.mem_filter.mp hK).2
    have hvC := (Finset.mem_sdiff.mp (hP_subF hv)).1
    have hbd := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at hbd
    have hsub : G.neighborFinset v ∩ C1 ⊆ (K.erase v) ∪ (G.neighborFinset v ∩ S) := fun z hz => by
      have hzv := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1
      have hzC := (Finset.mem_inter.mp hz).2
      by_cases hzS : z ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzS⟩)
      · have hzK := (hcomps K hK_in).2.2.2.1 v hvK z (Finset.mem_sdiff.mpr ⟨hzC, hzS⟩) hzv
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hzv), hzK⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKe : (K.erase v).card = 1 := by
      have h' : (id K).card = 2 := hK2
      exact (Finset.card_erase_of_mem hvK).trans (by rw [h'])
    omega
  have hF_deg2_cover : ∀ (s0 s1 : V), s0 ∈ S → s1 ∈ S → s0 ≠ s1 →
      (∀ v ∈ F, 2 ≤ (G.neighborFinset v ∩ S).card) →
      ∀ v ∈ F, G.Adj s0 v ∨ G.Adj s1 v := fun s0 s1 hs0 hs1 h01 h2 v hv => by
    by_contra hno; push Not at hno
    have hsub : G.neighborFinset v ∩ S ⊆ (S.erase s0).erase s1 := fun z hz => by
      have hvz := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1
      exact Finset.mem_erase.mpr ⟨fun h => hno.2 ((h ▸ hvz).symm),
        Finset.mem_erase.mpr ⟨fun h => hno.1 ((h ▸ hvz).symm), (Finset.mem_inter.mp hz).2⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, hs1⟩),
        Finset.card_erase_of_mem hs0, hS3] at hc
    have := h2 v hv; omega
  by_cases hPA : ∃ a0 ∈ P, a0 ∈ A
  · obtain ⟨a0, ha0P, ha0A⟩ := hPA
    have hex_w1 : ∃ w1 ∈ I \ A, True := by
      have hpos : 0 < (I \ A).card := by
        have := Finset.card_sdiff_add_card_inter I A
        have h1 : 1 ≤ (P ∩ A).card := Finset.card_pos.mpr ⟨a0, Finset.mem_inter.mpr ⟨ha0P, ha0A⟩⟩
        have h2 : (I ∩ A).card + (P ∩ A).card ≤ 2 := by
          rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hIP_disjV)]
          exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)).trans_eq hA2
        omega
      obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hpos
      exact ⟨w1, hw1, trivial⟩
    obtain ⟨w1, hw1_in, _⟩ := hex_w1
    have hw1I : w1 ∈ I := (Finset.mem_sdiff.mp hw1_in).1
    have hw1_notA : w1 ∉ A := (Finset.mem_sdiff.mp hw1_in).2
    have hw1F : w1 ∈ F := hI_subF hw1I
    have hw1C : w1 ∈ C1 := (Finset.mem_sdiff.mp hw1F).1
    have hw1_eqS := hI_eqS w1 hw1I hw1_notA
    have hw1_hitS : ∀ s ∈ S, G.Adj w1 s := fun s hs =>
      (G.mem_neighborFinset w1 s).mp (Finset.mem_inter.mp (hw1_eqS ▸ hs)).1
    obtain ⟨s0, hs0_in⟩ := Finset.card_pos.mp (by have := hP_deg_ge1 a0 ha0P; omega : 0 < (G.neighborFinset a0 ∩ S).card)
    have ha0s0 : G.Adj a0 s0 := (G.mem_neighborFinset a0 s0).mp (Finset.mem_inter.mp hs0_in).1
    have hs0S : s0 ∈ S := (Finset.mem_inter.mp hs0_in).2
    have hs0C : s0 ∈ C1 := hSsub hs0S
    have hwin_s01 : ∀ s1 ∈ S, s1 ≠ s0 →
        (∀ v ∈ F, G.Adj s0 v ∨ G.Adj s1 v) → RuleB_loc G u C1 := fun s1 hs1S h10 hcovF => by
      have hs1C : s1 ∈ C1 := hSsub hs1S
      have hdisjFS : Disjoint F S := hF_disj_S
      have hsub : F ∪ S ⊆ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w1 ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases hcovF v hv with h0 | h1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr h0, (Finset.mem_sdiff.mp hv).1⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr h1, (Finset.mem_sdiff.mp hv).1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v).mpr (hw1_hitS v hv), hSsub hv⟩))
      exact ruleB_loc_of_sub hs0C hw1C hs1C (hw1_hitS s0 hs0S).symm (hw1_hitS s1 hs1S) h10.symm _ hsub
        (by rw [Finset.card_union_of_disjoint hdisjFS, hF6, hS3]; omega)
    have hS_er_pos : 0 < (S.erase s0).card := by rw [Finset.card_erase_of_mem hs0S, hS3]; omega
    obtain ⟨s_any, hs_any⟩ := Finset.card_pos.mp hS_er_pos
    have hs_any_ne : s_any ≠ s0 := (Finset.mem_erase.mp hs_any).1
    have hs_any_S : s_any ∈ S := (Finset.mem_erase.mp hs_any).2
    by_cases hotherP : ∃ a1 ∈ P, a1 ≠ a0 ∧ a1 ∈ A
    · obtain ⟨a1, ha1P, ha10, ha1A⟩ := hotherP
      have hP_only : ∀ v ∈ F, v ≠ a0 → v ≠ a1 → 2 ≤ (G.neighborFinset v ∩ S).card := fun v hv hva0 hva1 => by
        have hv_notA : v ∉ A := fun hvA => by
          have hsub : {a0, a1, v} ⊆ A := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have h3c : ({a0, a1, v} : Finset V).card = 3 :=
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha10.symm, hva0.symm⟩) |>.trans
              (by rw [Finset.card_pair hva1.symm])
          have hc := Finset.card_le_card hsub; change ({a0, a1, v} : Finset V).card ≤ A.card at hc
          have hA2' : A.card = 2 := hA2
          omega
        rcases Finset.mem_union.mp (hIP_eqF ▸ hv) with hvI | hvP
        · exact hI_deg2 v hvI
        · exact hP_deg_ge2 v hvP hv_notA
      by_cases ha1_otherS : ∃ s1 ∈ S, s1 ≠ s0 ∧ G.Adj a1 s1
      · obtain ⟨s1, hs1S, hs10, ha1s1⟩ := ha1_otherS
        refine hwin_s01 s1 hs1S hs10 fun v hv => ?_
        by_cases hva0 : v = a0
        · exact Or.inl (hva0 ▸ ha0s0.symm)
        · by_cases hva1 : v = a1
          · exact Or.inr (hva1 ▸ ha1s1.symm)
          · by_contra hno; push Not at hno
            have hsub : G.neighborFinset v ∩ S ⊆ (S.erase s0).erase s1 := fun z hz => by
              have hvz := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1
              exact Finset.mem_erase.mpr ⟨fun h => hno.2 (h ▸ hvz.symm),
                Finset.mem_erase.mpr ⟨fun h => hno.1 (h ▸ hvz.symm), (Finset.mem_inter.mp hz).2⟩⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs10, hs1S⟩), Finset.card_erase_of_mem hs0S, hS3] at hc
            have := hP_only v hv hva0 hva1; omega
      · push Not at ha1_otherS
        have ha1s0 : G.Adj a1 s0 := by
          obtain ⟨s', hs'⟩ := Finset.card_pos.mp (by have := hP_deg_ge1 a1 ha1P; omega : 0 < (G.neighborFinset a1 ∩ S).card)
          have hadj := (G.mem_neighborFinset a1 s').mp (Finset.mem_inter.mp hs').1
          have hs'S := (Finset.mem_inter.mp hs').2
          by_cases h0 : s' = s0
          · exact h0 ▸ hadj
          · exact absurd hadj (ha1_otherS s' hs'S h0)
        refine hwin_s01 s_any hs_any_S hs_any_ne fun v hv => ?_
        by_cases hva0 : v = a0
        · exact Or.inl (hva0 ▸ ha0s0.symm)
        · by_cases hva1 : v = a1
          · exact Or.inl (hva1 ▸ ha1s0.symm)
          · by_cases hvs0 : G.Adj s0 v
            · exact Or.inl hvs0
            · have h2 := hP_only v hv hva0 hva1
              have hsub : G.neighborFinset v ∩ S ⊆ S.erase s0 := fun z hz =>
                Finset.mem_erase.mpr ⟨fun h => hvs0 ((h ▸ (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1).symm),
                  (Finset.mem_inter.mp hz).2⟩
              have heq : G.neighborFinset v ∩ S = S.erase s0 :=
                Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hs0S, hS3]; exact h2)
              exact Or.inr ((G.mem_neighborFinset v s_any).mp
                (Finset.mem_inter.mp (heq ▸ hs_any)).1).symm
    · push Not at hotherP
      refine hwin_s01 s_any hs_any_S hs_any_ne fun v hv => ?_
      by_cases hva0 : v = a0
      · exact Or.inl (hva0 ▸ ha0s0.symm)
      · have h2 : 2 ≤ (G.neighborFinset v ∩ S).card := by
          rcases Finset.mem_union.mp (hIP_eqF ▸ hv) with hvI | hvP
          · exact hI_deg2 v hvI
          · exact hP_deg_ge2 v hvP (hotherP v hvP hva0)
        by_cases hvs0 : G.Adj s0 v
        · exact Or.inl hvs0
        · have hsub : G.neighborFinset v ∩ S ⊆ S.erase s0 := fun z hz =>
            Finset.mem_erase.mpr ⟨fun h => hvs0 ((h ▸ (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1).symm),
              (Finset.mem_inter.mp hz).2⟩
          have heq : G.neighborFinset v ∩ S = S.erase s0 :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hs0S, hS3]; exact h2)
          exact Or.inr ((G.mem_neighborFinset v s_any).mp (Finset.mem_inter.mp (heq ▸ hs_any)).1).symm
  · push Not at hPA
    have hF_all2 : ∀ v ∈ F, 2 ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
      rcases Finset.mem_union.mp (hIP_eqF ▸ hv) with hvI | hvP
      · exact hI_deg2 v hvI
      · exact hP_deg_ge2 v hvP (hPA v hvP)
    by_cases hI_notA : ∃ w1 ∈ I, w1 ∉ A
    · obtain ⟨w1, hw1I, hw1_notA⟩ := hI_notA
      have hw1C := (Finset.mem_sdiff.mp (hI_subF hw1I)).1
      have hw1_eqS := hI_eqS w1 hw1I hw1_notA
      have hw1_hitS : ∀ s ∈ S, G.Adj w1 s := fun s hs =>
        (G.mem_neighborFinset w1 s).mp (Finset.mem_inter.mp (hw1_eqS ▸ hs)).1
      obtain ⟨s0, s1, s2, hs01, hs02, hs12, hS_eq3⟩ := Finset.card_eq_three.mp hS3
      have hs0S : s0 ∈ S := by rw [hS_eq3]; simp
      have hs1S : s1 ∈ S := by rw [hS_eq3]; simp
      have hcovF := hF_deg2_cover s0 s1 hs0S hs1S hs01 hF_all2
      have hsub : F ∪ S ⊆ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w1 ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases hcovF v hv with h0 | h1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr h0, (Finset.mem_sdiff.mp hv).1⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr h1, (Finset.mem_sdiff.mp hv).1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v).mpr (hw1_hitS v hv), hSsub hv⟩))
      exact ruleB_loc_of_sub (hSsub hs0S) hw1C (hSsub hs1S) (hw1_hitS s0 hs0S).symm (hw1_hitS s1 hs1S) hs01 _ hsub
        (by rw [Finset.card_union_of_disjoint hF_disj_S, hF6, hS3]; omega)
    · push Not at hI_notA
      have hI_eqA : I = A := Finset.eq_of_subset_of_card_le hI_notA (by rw [hI_card2, hA2])
      obtain ⟨w1, w2, hw12, hI_eq2⟩ := Finset.card_eq_two.mp hI_card2
      have hw1I : w1 ∈ I := by rw [hI_eq2]; simp
      have hw1F : w1 ∈ F := hI_subF hw1I
      have hw1C : w1 ∈ C1 := (Finset.mem_sdiff.mp hw1F).1
      have hw1A : w1 ∈ A := hI_notA w1 hw1I
      have huw1 : G.Adj u w1 := (G.mem_neighborFinset u w1).mp (Finset.mem_inter.mp hw1A).1
      have hw1_S2 := hI_deg2 w1 hw1I
      obtain ⟨s0, hs0_in, s1, hs1_in, hs01⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w1 ∩ S).card)
      have hs0S : s0 ∈ S := (Finset.mem_inter.mp hs0_in).2
      have hs1S : s1 ∈ S := (Finset.mem_inter.mp hs1_in).2
      have hw1s0 : G.Adj w1 s0 := (G.mem_neighborFinset w1 s0).mp (Finset.mem_inter.mp hs0_in).1
      have hw1s1 : G.Adj w1 s1 := (G.mem_neighborFinset w1 s1).mp (Finset.mem_inter.mp hs1_in).1
      have hcovF := hF_deg2_cover s0 s1 hs0S hs1S hs01 hF_all2
      have hdisj : Disjoint F {s0, s1} := Disjoint.mono Subset.rfl
        (Finset.insert_subset_iff.mpr ⟨hs0S, Finset.singleton_subset_iff.mpr hs1S⟩) hF_disj_S
      have hsub : F ∪ {s0, s1} ⊆
          (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w1 ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases hcovF v hv with h0 | h1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr h0, (Finset.mem_sdiff.mp hv).1⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr h1, (Finset.mem_sdiff.mp hv).1⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v).mpr hw1s0, hSsub hs0S⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v).mpr hw1s1, hSsub hs1S⟩))
      exact ruleB_loc_of_sub (hSsub hs0S) hw1C (hSsub hs1S) hw1s0.symm hw1s1 hs01 _ hsub
        (by rw [if_pos (Or.inr (Or.inl huw1)), Finset.card_union_of_disjoint hdisj, Finset.card_pair hs01, hF6])

private lemma h11k_k3_1113 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS3 : S.card = 3)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (hnoHam : ¬ HasHamPathFromNuCellA G C1 u)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hbiU : comps.biUnion id = C1 \ S)
    (hsum : ∑ K ∈ comps, K.card = 9 - S.card)
    (hc4 : comps.card = 4) (K3 : Finset V) (hK3_in : K3 ∈ comps) (hK3_card : K3.card = 3) :
    RuleB_loc G u C1 ∨ RuleC_loc G u C1 := by
  classical
  by_contra hno; rw [not_or] at hno; obtain ⟨hRB, hRC⟩ := hno
  let A := G.neighborFinset u ∩ C1
  let F := C1 \ S
  have hF6 : F.card = 6 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS3]
  have hF_disj_S : Disjoint F S := Finset.sdiff_disjoint
  let I_comps := comps.erase K3
  have hI_card : I_comps.card = 3 := by rw [Finset.card_erase_of_mem hK3_in, hc4]
  have hI1 : ∀ K ∈ I_comps, K.card = 1 := fun K hK => by
    have hge1 : ∀ K' ∈ I_comps, 1 ≤ K'.card := fun K' hK' =>
      Finset.card_pos.mpr (hcomps K' (Finset.mem_erase.mp hK').2).2.1
    by_contra hne1
    have hge2 : 2 ≤ K.card := by have := hge1 K hK; omega
    have hsum_er : ∑ K' ∈ I_comps.erase K, 1 ≤ ∑ K' ∈ I_comps.erase K, K'.card :=
      Finset.sum_le_sum fun K' hK' => hge1 K' (Finset.mem_erase.mp hK').2
    have hsplit1 : ∑ K' ∈ comps, K'.card = K3.card + ∑ K' ∈ I_comps, K'.card :=
      (Finset.add_sum_erase comps Finset.card hK3_in).symm
    have hsplit2 : ∑ K' ∈ I_comps, K'.card = K.card + ∑ K' ∈ I_comps.erase K, K'.card :=
      (Finset.add_sum_erase I_comps Finset.card hK).symm
    rw [Finset.sum_const, Finset.card_erase_of_mem hK, smul_eq_mul, mul_one, hI_card] at hsum_er
    omega
  let I := I_comps.biUnion id
  have hI_card3 : I.card = 3 := by
    refine (Finset.card_biUnion (fun a ha b hb hab =>
      hdisj a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hab)).trans ?_
    calc ∑ K ∈ I_comps, K.card = ∑ _K ∈ I_comps, 1 := Finset.sum_congr rfl fun K hK => hI1 K hK
      _ = 3 := by rw [Finset.sum_const, smul_eq_mul, hI_card, mul_one]
  have hI_subF : I ⊆ F := Finset.biUnion_subset.mpr fun K hK => (hcomps K (Finset.mem_erase.mp hK).2).1
  have hK3_subF : K3 ⊆ F := (hcomps K3 hK3_in).1
  have hIK3_disj : Disjoint I K3 := (Finset.disjoint_biUnion_left _ _ _).mpr fun K hK =>
    hdisj K (Finset.mem_erase.mp hK).2 K3 hK3_in (Finset.mem_erase.mp hK).1
  have hIK3_eqF : I ∪ K3 = F := by
    dsimp [I, I_comps, F]; rw [← hbiU]; ext v; simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_erase]
    constructor
    · rintro (⟨K, ⟨_, hK⟩, hv⟩ | hv)
      · exact ⟨K, hK, hv⟩
      · exact ⟨K3, hK3_in, hv⟩
    · rintro ⟨K, hK, hv⟩
      by_cases he : K = K3
      · exact Or.inr (he ▸ hv)
      · exact Or.inl ⟨K, ⟨he, hK⟩, hv⟩
  have hI_subS : ∀ v ∈ I, G.neighborFinset v ∩ C1 ⊆ S := fun v hv w hw => by
    obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
    have hadj := (G.mem_neighborFinset v w).mp hvw
    obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hI1 K hK)
    by_contra hwS
    have hwK : w ∈ K := (hcomps K (Finset.mem_erase.mp hK).2).2.2.2.1 v hvK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hadj
    rw [hx] at hvK hwK; rw [Finset.mem_singleton.mp hvK, Finset.mem_singleton.mp hwK] at hadj
    exact (G.loopless.irrefl _) hadj
  have hI_deg2 : ∀ v ∈ I, 2 ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
    have hvC := (Finset.mem_sdiff.mp (hI_subF hv)).1
    have hbd := (resid_degC_bounds hres hvC).1; dsimp [degC] at hbd
    have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ S :=
      fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hI_subS v hv hz⟩
    exact hbd.trans (Finset.card_le_card hsub)
  have hI_eqS : ∀ v ∈ I, v ∉ A → G.neighborFinset v ∩ S = S := fun v hv hvA => by
    have hvC := (Finset.mem_sdiff.mp (hI_subF hv)).1
    have hbd := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at hbd
    have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ S :=
      fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hI_subS v hv hz⟩
    exact Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS3]; exact hbd.trans (Finset.card_le_card hsub))
  have hK3_deg1 : ∀ v ∈ K3, v ∉ A → 1 ≤ (G.neighborFinset v ∩ S).card := fun v hv hvA => by
    have hvC := (Finset.mem_sdiff.mp (hK3_subF hv)).1
    have hbd := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at hbd
    have hsub : G.neighborFinset v ∩ C1 ⊆ (K3.erase v) ∪ (G.neighborFinset v ∩ S) := fun z hz => by
      have hzv := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1
      have hzC := (Finset.mem_inter.mp hz).2
      by_cases hzS : z ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzS⟩)
      · have hzK := (hcomps K3 hK3_in).2.2.2.1 v hv z (Finset.mem_sdiff.mpr ⟨hzC, hzS⟩) hzv
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hzv), hzK⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKe : (K3.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hK3_card]
    omega
  have hK3_conn := (hcomps K3 hK3_in).2.2.1
  -- Case 1: `I ∩ A = ∅`
  by_cases hIA_empty : ¬ ∃ w ∈ I, w ∈ A
  · push Not at hIA_empty
    have hI_allS : ∀ w ∈ I, ∀ s ∈ S, G.Adj w s := fun w hw s hs =>
      (G.mem_neighborFinset w s).mp (Finset.mem_inter.mp (hI_eqS w hw (hIA_empty w hw) ▸ hs)).1
    obtain ⟨w0, w1, w2, hw01, hw02, hw12, hI_eq3⟩ := Finset.card_eq_three.mp hI_card3
    have hw0I : w0 ∈ I := by rw [hI_eq3]; simp
    have hw1I : w1 ∈ I := by rw [hI_eq3]; simp
    have hw2I : w2 ∈ I := by rw [hI_eq3]; simp
    have hw0C := (Finset.mem_sdiff.mp (hI_subF hw0I)).1
    by_cases hAS : ∃ s0 ∈ S, s0 ∈ A
    · obtain ⟨s0, hs0S, hs0A⟩ := hAS
      have hs0C := hSsub hs0S
      have hus0 : G.Adj u s0 := (G.mem_neighborFinset u s0).mp (Finset.mem_inter.mp hs0A).1
      have hs0w0 : G.Adj s0 w0 := (hI_allS w0 hw0I s0 hs0S).symm
      have hno_K3 : ∀ c ∈ K3, ¬ G.Adj s0 c := fun c hc hadj => by
        have hdisj1 : Disjoint I S := Disjoint.mono hI_subF Subset.rfl hF_disj_S
        have hc_notI : c ∉ I := fun h => Finset.disjoint_right.mp hIK3_disj hc h
        have hc_notS : c ∉ S := fun h => (Finset.mem_sdiff.mp (hK3_subF hc)).2 h
        have hdisj2 : Disjoint {c} (I ∪ S) := Finset.disjoint_singleton_left.mpr (by simp [hc_notI, hc_notS])
        have hsub : insert c (I ∪ S) ⊆ (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w0 ∩ C1) := fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr hadj, (Finset.mem_sdiff.mp (hK3_subF hc)).1⟩))
          · rcases Finset.mem_union.mp hv' with hvI | hvS
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hI_allS v hvI s0 hs0S).symm, (Finset.mem_sdiff.mp (hI_subF hvI)).1⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hI_allS w0 hw0I v hvS), hSsub hvS⟩)
        exact hRC (ruleC_loc_of_sub7 hs0C hw0C hus0 hs0w0 _ hsub
          (by rw [Finset.card_insert_of_notMem (by simp [hc_notI, hc_notS]),
                Finset.card_union_of_disjoint hdisj1, hI_card3, hS3]))
      by_cases hAK3 : ∃ c0 ∈ K3, c0 ∈ A
      · obtain ⟨c0, hc0K3, hc0A⟩ := hAK3
        have hdisj1 : Disjoint I S := Disjoint.mono hI_subF Subset.rfl hF_disj_S
        have hc0_notI : c0 ∉ I := fun h => Finset.disjoint_right.mp hIK3_disj hc0K3 h
        have hc0_notS : c0 ∉ S := fun h => (Finset.mem_sdiff.mp (hK3_subF hc0K3)).2 h
        have hsub : insert c0 (I ∪ S) ⊆ (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w0 ∩ C1) := fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc0A)
          · rcases Finset.mem_union.mp hv' with hvI | hvS
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hI_allS v hvI s0 hs0S).symm, (Finset.mem_sdiff.mp (hI_subF hvI)).1⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hI_allS w0 hw0I v hvS), hSsub hvS⟩)
        exact hRC (ruleC_loc_of_sub7 hs0C hw0C hus0 hs0w0 _ hsub
          (by rw [Finset.card_insert_of_notMem (by simp [hc0_notI, hc0_notS]),
                Finset.card_union_of_disjoint hdisj1, hI_card3, hS3]))
      · push Not at hAK3
        have hA_sub_S : A ⊆ S := fun v hv => by
          by_contra hvS
          have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.inter_subset_right hv, hvS⟩
          rcases Finset.mem_union.mp (hIK3_eqF ▸ hvF) with hvI | hvK3
          · exact hIA_empty v hvI hv
          · exact hAK3 v hvK3 hv
        obtain ⟨s1, hs1_in, hs1_ne⟩ : ∃ s1 ∈ S, s1 ≠ s0 := by
          have hpos : 0 < (S.erase s0).card := by rw [Finset.card_erase_of_mem hs0S, hS3]; omega
          obtain ⟨s1, hs1⟩ := Finset.card_pos.mp hpos
          exact ⟨s1, (Finset.mem_erase.mp hs1).2, (Finset.mem_erase.mp hs1).1⟩
        have hs1C := hSsub hs1_in
        have hs1w0 : G.Adj s1 w0 := (hI_allS w0 hw0I s1 hs1_in).symm
        have hno_s1 : ∀ s ∈ S, s ∈ A → ∀ c ∈ K3, ¬ G.Adj s c := fun s hs hsA c hc hadj => by
          have hsC := hSsub hs; have hus := (G.mem_neighborFinset u s).mp (Finset.mem_inter.mp hsA).1
          have hsw0 : G.Adj s w0 := (hI_allS w0 hw0I s hs).symm
          have hdisj1 : Disjoint I S := Disjoint.mono hI_subF Subset.rfl hF_disj_S
          have hc_notI : c ∉ I := fun h => Finset.disjoint_right.mp hIK3_disj hc h
          have hc_notS : c ∉ S := fun h => (Finset.mem_sdiff.mp (hK3_subF hc)).2 h
          have hsub : insert c (I ∪ S) ⊆ (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset s ∩ C1) ∪ (G.neighborFinset w0 ∩ C1) := fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hadj, (Finset.mem_sdiff.mp (hK3_subF hc)).1⟩))
            · rcases Finset.mem_union.mp hv' with hvI | hvS
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (hI_allS v hvI s hs).symm, (Finset.mem_sdiff.mp (hI_subF hvI)).1⟩))
              · exact Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hI_allS w0 hw0I v hvS), hSsub hvS⟩)
          exact hRC (ruleC_loc_of_sub7 hsC hw0C hus hsw0 _ hsub
            (by rw [Finset.card_insert_of_notMem (by simp [hc_notI, hc_notS]),
                  Finset.card_union_of_disjoint hdisj1, hI_card3, hS3]))
        obtain ⟨s2, hs2_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hA_sub_S, hS3, hA2] : (S \ A).card = 1)
        have hs2S : s2 ∈ S := (Finset.mem_sdiff.mp (hs2_eq ▸ Finset.mem_singleton_self s2)).1
        have hK3_to_s2 : ∀ c ∈ K3, G.Adj s2 c := fun c hc => by
          obtain ⟨s, hs⟩ := Finset.card_pos.mp (by have := hK3_deg1 c hc (hAK3 c hc); omega : 0 < (G.neighborFinset c ∩ S).card)
          have hcs := (G.mem_neighborFinset c s).mp (Finset.mem_inter.mp hs).1
          have hsS := (Finset.mem_inter.mp hs).2
          by_cases hsA : s ∈ A
          · exact absurd hcs.symm (hno_s1 s hsS hsA c hc)
          · have : s = s2 := Finset.mem_singleton.mp (hs2_eq ▸ Finset.mem_sdiff.mpr ⟨hsS, hsA⟩)
            exact this ▸ hcs.symm
        have hsub6 : I ∪ K3 ⊆ G.neighborFinset s2 ∩ C1 := fun v hv => by
          rcases Finset.mem_union.mp hv with hvI | hvK
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s2 v).mpr (hI_allS v hvI s2 hs2S).symm, (Finset.mem_sdiff.mp (hI_subF hvI)).1⟩
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s2 v).mpr (hK3_to_s2 v hvK), (Finset.mem_sdiff.mp (hK3_subF hvK)).1⟩
        have hc := Finset.card_le_card hsub6
        rw [Finset.card_union_of_disjoint hIK3_disj, hI_card3, hK3_card] at hc
        have hle5 := (resid_degC_bounds hres (hSsub hs2S)).2.1; dsimp [degC] at hle5; omega
    · push Not at hAS
      -- `A ⊆ K3` (`I ∩ A = ∅` and `S ∩ A = ∅`)!
      have hA_sub_K3 : A ⊆ K3 := fun v hv => by
        have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.inter_subset_right hv, fun hvS => hAS v hvS hv⟩
        rcases Finset.mem_union.mp (hIK3_eqF ▸ hvF) with hvI | hvK3
        · exact absurd hv (hIA_empty v hvI)
        · exact hvK3
      obtain ⟨c0, c1, hc01, hA_eq2⟩ := Finset.card_eq_two.mp hA2
      have hc0A : c0 ∈ A := by change c0 ∈ G.neighborFinset u ∩ C1; rw [hA_eq2]; simp
      have hc1A : c1 ∈ A := by change c1 ∈ G.neighborFinset u ∩ C1; rw [hA_eq2]; simp
      have hc0K3 : c0 ∈ K3 := hA_sub_K3 hc0A
      have hc1K3 : c1 ∈ K3 := hA_sub_K3 hc1A
      obtain ⟨c2, hc2_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hA_sub_K3, hK3_card, hA2] : (K3 \ A).card = 1)
      have hc2_in : c2 ∈ K3 \ A := hc2_eq ▸ Finset.mem_singleton_self c2
      have hc2K3 : c2 ∈ K3 := (Finset.mem_sdiff.mp hc2_in).1
      have hc2_notA : c2 ∉ A := (Finset.mem_sdiff.mp hc2_in).2
      have hc02 : c0 ≠ c2 := fun h => hc2_notA (h ▸ hc0A)
      have hc12 : c1 ≠ c2 := fun h => hc2_notA (h ▸ hc1A)
      have hK3_eq3 : K3 = {c0, c1, c2} := card3_of_distinct hK3_card hc0K3 hc1K3 hc2K3 hc01 hc02 hc12
      obtain ⟨s0, s1, s2, hs01, hs02, hs12, hS_eq3⟩ := Finset.card_eq_three.mp hS3
      have hs0S : s0 ∈ S := by rw [hS_eq3]; simp
      have hs1S : s1 ∈ S := by rw [hS_eq3]; simp
      have hs2S : s2 ∈ S := by rw [hS_eq3]; simp
      have hpath_from_K3 : ∀ p0 p1 p2 s : V, p0 ∈ A → p1 ∈ K3 → p2 ∈ K3 → s ∈ S →
          p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
          G.Adj p0 p1 → G.Adj p1 p2 → G.Adj p2 s → HasHamPathFromNuCellA G C1 u := by
        intro p0 p1 p2 s hp0A hp1K hp2K hsS hp01 hp02 hp12 h01 h12 h2s
        have hp0K : p0 ∈ K3 := hA_sub_K3 hp0A
        have hS2_card : (S.erase s).card = 2 := by rw [Finset.card_erase_of_mem hsS, hS3]
        obtain ⟨s', s'', hs'', hSer⟩ := Finset.card_eq_two.mp hS2_card
        have hs'S : s' ∈ S := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_self s' _)).2
        have hs''S : s'' ∈ S := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s''))).2
        have hs'_ne : s' ≠ s := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_self s' _)).1
        have hs''_ne : s'' ≠ s := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s''))).1
        have hS_eq' : S = {s, s', s''} := card3_of_distinct hS3 hsS hs'S hs''S hs'_ne.symm hs''_ne.symm hs''
        have hK3_eq' : K3 = {p0, p1, p2} := card3_of_distinct hK3_card hp0K hp1K hp2K hp01 hp02 hp12
        let g : Fin 9 → V := ![p0, p1, p2, s, w0, s', w1, s'', w2]
        have hmem : ∀ i : Fin 9, g i ∈ C1 := fun i => by
          fin_cases i
          · exact (Finset.mem_sdiff.mp (hK3_subF hp0K)).1
          · exact (Finset.mem_sdiff.mp (hK3_subF hp1K)).1
          · exact (Finset.mem_sdiff.mp (hK3_subF hp2K)).1
          · exact hSsub hsS
          · exact hw0C
          · exact hSsub hs'S
          · exact (Finset.mem_sdiff.mp (hI_subF hw1I)).1
          · exact hSsub hs''S
          · exact (Finset.mem_sdiff.mp (hI_subF hw2I)).1
        have hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v := fun v hv => by
          by_cases hvS : v ∈ S
          · rw [hS_eq'] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
            rcases hvS with rfl | rfl | rfl
            · exact ⟨3, rfl⟩
            · exact ⟨5, rfl⟩
            · exact ⟨7, rfl⟩
          · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
            rcases Finset.mem_union.mp (hIK3_eqF ▸ hvF) with hvI | hvK
            · rw [hI_eq3] at hvI; simp only [Finset.mem_insert, Finset.mem_singleton] at hvI
              rcases hvI with rfl | rfl | rfl
              · exact ⟨4, rfl⟩
              · exact ⟨6, rfl⟩
              · exact ⟨8, rfl⟩
            · rw [hK3_eq'] at hvK; simp only [Finset.mem_insert, Finset.mem_singleton] at hvK
              rcases hvK with rfl | rfl | rfl
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
        have hu0 : G.Adj u (g 0) := (G.mem_neighborFinset u p0).mp (Finset.mem_inter.mp hp0A).1
        have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := fun i => by
          fin_cases i
          · exact h01
          · exact h12
          · exact h2s
          · exact (hI_allS w0 hw0I s hsS).symm
          · exact hI_allS w0 hw0I s' hs'S
          · exact (hI_allS w1 hw1I s' hs'S).symm
          · exact hI_allS w1 hw1I s'' hs''S
          · exact (hI_allS w2 hw2I s'' hs''S).symm
        exact hamPath9_of_cover hC1 g hmem hcov hu0 hadj
      by_cases hc01_adj : G.Adj c0 c1
      · obtain ⟨s_hit, hs_hit⟩ := Finset.card_pos.mp (by have := hK3_deg1 c2 hc2K3 hc2_notA; omega : 0 < (G.neighborFinset c2 ∩ S).card)
        have hc2s : G.Adj c2 s_hit := (G.mem_neighborFinset c2 s_hit).mp (Finset.mem_inter.mp hs_hit).1
        have hs_S : s_hit ∈ S := (Finset.mem_inter.mp hs_hit).2
        obtain ⟨z2, hz2K, hz2⟩ := conn_ge2_exists_adj hK3_conn hc2K3 hc0K3 hc02.symm
        rw [hK3_eq3] at hz2K; simp only [Finset.mem_insert, Finset.mem_singleton] at hz2K
        rcases hz2K with h | h | h
        · rw [h] at hz2; exact hnoHam (hpath_from_K3 c1 c0 c2 s_hit hc1A hc0K3 hc2K3 hs_S hc01.symm hc12 hc02 hc01_adj.symm hz2.symm hc2s)
        · rw [h] at hz2; exact hnoHam (hpath_from_K3 c0 c1 c2 s_hit hc0A hc1K3 hc2K3 hs_S hc01 hc02 hc12 hc01_adj hz2.symm hc2s)
        · rw [h] at hz2; exact absurd hz2 (G.loopless.irrefl _)
      · obtain ⟨hc02_adj, hc12_adj⟩ := conn_card3_missing_adj hK3_conn hK3_eq3 hc01 hc02 hc12 hc01_adj
        have hc1_deg1 : 1 ≤ (G.neighborFinset c1 ∩ S).card := by
          have hc1C := (Finset.mem_sdiff.mp (hK3_subF hc1K3)).1
          have hbd := (resid_degC_bounds hres hc1C).1; dsimp [degC] at hbd
          have hsub : G.neighborFinset c1 ∩ C1 ⊆ {c2} ∪ (G.neighborFinset c1 ∩ S) := fun z hz => by
            have h1z := (G.mem_neighborFinset c1 z).mp (Finset.mem_inter.mp hz).1
            have hzC := (Finset.mem_inter.mp hz).2
            by_cases hzS : z ∈ S
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzS⟩)
            · have hzK := (hcomps K3 hK3_in).2.2.2.1 c1 hc1K3 z (Finset.mem_sdiff.mpr ⟨hzC, hzS⟩) h1z
              rw [hK3_eq3] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
              rcases hzK with rfl | rfl | rfl
              · exact absurd h1z.symm hc01_adj
              · exact absurd h1z (G.loopless.irrefl _)
              · exact Finset.mem_union_left _ (Finset.mem_singleton_self z)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [Finset.card_singleton] at hc; omega
        obtain ⟨s_hit, hs_hit⟩ := Finset.card_pos.mp hc1_deg1
        have hc1s : G.Adj c1 s_hit := (G.mem_neighborFinset c1 s_hit).mp (Finset.mem_inter.mp hs_hit).1
        have hs_S : s_hit ∈ S := (Finset.mem_inter.mp hs_hit).2
        exact hnoHam (hpath_from_K3 c0 c2 c1 s_hit hc0A hc2K3 hc1K3 hs_S hc02 hc01 hc12.symm hc02_adj hc12_adj.symm hc1s)
  · push Not at hIA_empty
    obtain ⟨w0, hw0I, hw0A⟩ := hIA_empty
    have hw0F : w0 ∈ F := hI_subF hw0I
    have hw0C := (Finset.mem_sdiff.mp hw0F).1
    have huw0 : G.Adj u w0 := (G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1
    have hw0_S2 := hI_deg2 w0 hw0I
    have hI_er_card : (I.erase w0).card = 2 := by rw [Finset.card_erase_of_mem hw0I, hI_card3]
    obtain ⟨w1, w2, hw12, hI_er_eq⟩ := Finset.card_eq_two.mp hI_er_card
    have hw1I : w1 ∈ I := (Finset.mem_erase.mp (hI_er_eq ▸ Finset.mem_insert_self w1 _)).2
    have hw2I : w2 ∈ I := (Finset.mem_erase.mp (hI_er_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).2
    have hw10 : w1 ≠ w0 := (Finset.mem_erase.mp (hI_er_eq ▸ Finset.mem_insert_self w1 _)).1
    have hw20 : w2 ≠ w0 := (Finset.mem_erase.mp (hI_er_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).1
    have hw1C := (Finset.mem_sdiff.mp (hI_subF hw1I)).1
    have hw2C := (Finset.mem_sdiff.mp (hI_subF hw2I)).1
    have hI_eq3 : I = {w0, w1, w2} := card3_of_distinct hI_card3 hw0I hw1I hw2I hw10.symm hw20.symm hw12
    -- Case 2: `∃ s0 ∈ S, s0 ∈ A` (`A = {w0, s0}`)
    by_cases hAS : ∃ s0 ∈ S, s0 ∈ A
    · obtain ⟨s0, hs0S, hs0A⟩ := hAS
      have hs0w0 : s0 ≠ w0 := fun h => (Finset.mem_sdiff.mp hw0F).2 (h ▸ hs0S)
      have hA_eq2 : A = {w0, s0} := (Finset.eq_of_subset_of_card_le (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hs0w0.symm, hA2])).symm
      have hw1_notA : w1 ∉ A := fun h => by
        rw [hA_eq2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl; exact hw10 rfl; exact (Finset.mem_sdiff.mp (hI_subF hw1I)).2 hs0S
      have hw2_notA : w2 ∉ A := fun h => by
        rw [hA_eq2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl; exact hw20 rfl; exact (Finset.mem_sdiff.mp (hI_subF hw2I)).2 hs0S
      have hK3_notA : ∀ c ∈ K3, c ∉ A := fun c hc h => by
        rw [hA_eq2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact Finset.disjoint_right.mp hIK3_disj hc hw0I
        · exact (Finset.mem_sdiff.mp (hK3_subF hc)).2 hs0S
      have hw1_allS : ∀ s ∈ S, G.Adj w1 s := fun s hs =>
        (G.mem_neighborFinset w1 s).mp (Finset.mem_inter.mp (hI_eqS w1 hw1I hw1_notA ▸ hs)).1
      have hw2_allS : ∀ s ∈ S, G.Adj w2 s := fun s hs =>
        (G.mem_neighborFinset w2 s).mp (Finset.mem_inter.mp (hI_eqS w2 hw2I hw2_notA ▸ hs)).1
      have hs0C := hSsub hs0S
      have hus0 : G.Adj u s0 := (G.mem_neighborFinset u s0).mp (Finset.mem_inter.mp hs0A).1
      have hs0w1 : G.Adj s0 w1 := (hw1_allS s0 hs0S).symm
      have hno_s0_K3 : ∀ c ∈ K3, ¬ G.Adj s0 c := fun c hc hadj => by
        have hdisj1 : Disjoint ({w1, w2} : Finset V) S := Disjoint.mono
          (Finset.insert_subset_iff.mpr ⟨hI_subF hw1I, Finset.singleton_subset_iff.mpr (hI_subF hw2I)⟩)
          Subset.rfl hF_disj_S
        have hnot_in : c ∉ ({w0} ∪ ({w1, w2} ∪ S) : Finset V) := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => Finset.disjoint_right.mp hIK3_disj hc (h ▸ hw0I),
            ⟨fun h => Finset.disjoint_right.mp hIK3_disj hc (h ▸ hw1I),
             fun h => Finset.disjoint_right.mp hIK3_disj hc (h ▸ hw2I)⟩,
            (Finset.mem_sdiff.mp (hK3_subF hc)).2⟩
        have hw0_not_in : w0 ∉ ({w1, w2} ∪ S : Finset V) := by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨⟨hw10.symm, hw20.symm⟩, (Finset.mem_sdiff.mp hw0F).2⟩
        have hsub : insert c ({w0} ∪ ({w1, w2} ∪ S)) ⊆
            (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w1 ∩ C1) := fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr hadj, (Finset.mem_sdiff.mp (hK3_subF hc)).1⟩))
          · simp only [Finset.mem_union, Finset.mem_singleton] at hv'
            rcases hv' with rfl | (hv12 | hvS)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hw0A)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hv12
              rcases hv12 with rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr hs0w1, hw1C⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hw2_allS s0 hs0S).symm, hw2C⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v).mpr (hw1_allS v hvS), hSsub hvS⟩)
        have hcard7 : (insert c ({w0} ∪ ({w1, w2} ∪ S))).card = 7 := by
          rw [Finset.card_insert_of_notMem hnot_in, Finset.singleton_union,
              Finset.card_insert_of_notMem hw0_not_in, Finset.card_union_of_disjoint hdisj1,
              Finset.card_pair hw12, hS3]
        exact hRC (ruleC_loc_of_sub7 hs0C hw1C hus0 hs0w1 _ hsub (by omega))
      obtain ⟨s1, s2, hs12, hSer⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hs0S, hS3] : (S.erase s0).card = 2)
      have hs1S : s1 ∈ S := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_self s1 _)).2
      have hs2S : s2 ∈ S := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))).2
      have hs10 : s1 ≠ s0 := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_self s1 _)).1
      have hs20 : s2 ≠ s0 := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))).1
      have hS_eq3 : S = {s0, s1, s2} := card3_of_distinct hS3 hs0S hs1S hs2S hs10.symm hs20.symm hs12
      have hK3_12 : ∀ c ∈ K3, G.Adj s1 c ∨ G.Adj s2 c := fun c hc => by
        obtain ⟨s, hs⟩ := Finset.card_pos.mp (by have := hK3_deg1 c hc (hK3_notA c hc); omega : 0 < (G.neighborFinset c ∩ S).card)
        have hcs := (G.mem_neighborFinset c s).mp (Finset.mem_inter.mp hs).1
        have hsS := (Finset.mem_inter.mp hs).2
        rw [hS_eq3] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
        rcases hsS with rfl | rfl | rfl
        · exact absurd hcs.symm (hno_s0_K3 c hc)
        · exact Or.inl hcs.symm
        · exact Or.inr hcs.symm
      have hw0_12 : G.Adj s1 w0 ∨ G.Adj s2 w0 := by
        by_contra hno'; push Not at hno'
        have hsub : G.neighborFinset w0 ∩ S ⊆ {s0} := fun z hz => by
          have hwz := (G.mem_neighborFinset w0 z).mp (Finset.mem_inter.mp hz).1
          have hzS := (Finset.mem_inter.mp hz).2
          rw [hS_eq3] at hzS; simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
          rcases hzS with rfl | rfl | rfl
          · simp
          · exact absurd hwz.symm hno'.1
          · exact absurd hwz.symm hno'.2
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s0); omega
      have hdisjFS : Disjoint F S := hF_disj_S
      have hsub9 : F ∪ S ⊆ (G.neighborFinset s1 ∩ C1) ∪ (G.neighborFinset w1 ∩ C1) ∪ (G.neighborFinset s2 ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases Finset.mem_union.mp (hIK3_eqF ▸ hv) with hvI | hvK
          · rw [hI_eq3] at hvI; simp only [Finset.mem_insert, Finset.mem_singleton] at hvI
            rcases hvI with rfl | rfl | rfl
            · rcases hw0_12 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr h1, hw0C⟩))
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s2 v).mpr h2, hw0C⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr (hw1_allS s1 hs1S).symm, hw1C⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr (hw2_allS s1 hs1S).symm, hw2C⟩))
          · rcases hK3_12 v hvK with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr h1, (Finset.mem_sdiff.mp (hK3_subF hvK)).1⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s2 v).mpr h2, (Finset.mem_sdiff.mp (hK3_subF hvK)).1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w1 v).mpr (hw1_allS v hv), hSsub hv⟩))
      exact hRB (ruleB_loc_of_sub (hSsub hs1S) hw1C (hSsub hs2S) (hw1_allS s1 hs1S).symm (hw1_allS s2 hs2S) hs12 _ hsub9
        (by rw [Finset.card_union_of_disjoint hdisjFS, hF6, hS3]; omega))
    · push Not at hAS
      -- Now `A ⊆ F` and `w0 ∈ I ∩ A`!
      have hAF : A ⊆ F := fun v hv => Finset.mem_sdiff.mpr ⟨Finset.inter_subset_right hv, fun hvS => hAS v hvS hv⟩
      -- Case 3: `∃ a1 ∈ I, a1 ≠ w0 ∧ a1 ∈ A` (`A ⊆ I`) vs `∃ c0 ∈ K3, c0 ∈ A` (`A = {w0, c0}`)
      by_cases hI_other : ∃ wA ∈ I, wA ≠ w0 ∧ wA ∈ A
      · obtain ⟨wA, hwAI, hwA0, hwAA⟩ := hI_other
        have hwAC := (Finset.mem_sdiff.mp (hI_subF hwAI)).1
        have hwA_S2 := hI_deg2 wA hwAI
        have hw2_eq : I.erase w0 = {w1, w2} := hI_er_eq
        have hwA_or : wA = w1 ∨ wA = w2 := by
          have hmem : wA ∈ I.erase w0 := Finset.mem_erase.mpr ⟨hwA0, hwAI⟩
          rw [hw2_eq] at hmem; simpa using hmem
        let wFree := if wA = w1 then w2 else w1
        have hwFree_I : wFree ∈ I := by dsimp [wFree]; split_ifs <;> assumption
        have hwFree_0 : wFree ≠ w0 := by dsimp [wFree]; split_ifs <;> assumption
        have hwFree_A : wFree ≠ wA := by
          dsimp [wFree]; rcases hwA_or with rfl | rfl
          · rw [if_pos rfl]; exact hw12.symm
          · rw [if_neg hw12.symm]; exact hw12
        have hA_eq2 : A = {w0, wA} := (Finset.eq_of_subset_of_card_le (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hwA0.symm, hA2])).symm
        have hwFree_notA : wFree ∉ A := by
          intro h
          have h' : wFree ∈ ({w0, wA} : Finset V) := hA_eq2 ▸ h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with h0 | h1
          · exact hwFree_0 h0
          · exact hwFree_A h1
        have hwFree_C := (Finset.mem_sdiff.mp (hI_subF hwFree_I)).1
        have hwFree_allS : ∀ s ∈ S, G.Adj wFree s := fun s hs =>
          (G.mem_neighborFinset wFree s).mp (Finset.mem_inter.mp (hI_eqS wFree hwFree_I hwFree_notA ▸ hs)).1
        have hK3_notA : ∀ c ∈ K3, c ∉ A := fun c hc h => by
          rw [hA_eq2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> exact Finset.disjoint_right.mp hIK3_disj hc (by assumption)
        have hI_cov : ∀ s₁ s₂ : V, s₁ ∈ S → s₂ ∈ S → s₁ ≠ s₂ → ∀ v ∈ I, G.Adj s₁ v ∨ G.Adj s₂ v := by
          intro s₁ s₂ hs1 hs2 h12 v hv
          by_contra hno'; push Not at hno'
          have hsub : G.neighborFinset v ∩ S ⊆ (S.erase s₁).erase s₂ := fun z hz => by
            have hvz := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1
            exact Finset.mem_erase.mpr ⟨fun h => hno'.2 (h ▸ hvz.symm),
              Finset.mem_erase.mpr ⟨fun h => hno'.1 (h ▸ hvz.symm), (Finset.mem_inter.mp hz).2⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hs2⟩), Finset.card_erase_of_mem hs1, hS3] at hc
          have := hI_deg2 v hv; omega
        by_cases hex_pair : ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ ∀ c ∈ K3, G.Adj s₁ c ∨ G.Adj s₂ c
        · obtain ⟨s₁, hs1S, s₂, hs2S, h12, hK3_cov⟩ := hex_pair
          have hsub9 : F ∪ S ⊆ (G.neighborFinset s₁ ∩ C1) ∪ (G.neighborFinset wFree ∩ C1) ∪ (G.neighborFinset s₂ ∩ C1) := fun v hv => by
            rcases Finset.mem_union.mp hv with hv | hv
            · rcases Finset.mem_union.mp (hIK3_eqF ▸ hv) with hvI | hvK
              · rcases hI_cov s₁ s₂ hs1S hs2S h12 v hvI with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s₁ v).mpr h1, (Finset.mem_sdiff.mp (hI_subF hvI)).1⟩))
                · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s₂ v).mpr h2, (Finset.mem_sdiff.mp (hI_subF hvI)).1⟩)
              · rcases hK3_cov v hvK with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s₁ v).mpr h1, (Finset.mem_sdiff.mp (hK3_subF hvK)).1⟩))
                · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s₂ v).mpr h2, (Finset.mem_sdiff.mp (hK3_subF hvK)).1⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset wFree v).mpr (hwFree_allS v hv), hSsub hv⟩))
          exact hRB (ruleB_loc_of_sub (hSsub hs1S) hwFree_C (hSsub hs2S) (hwFree_allS s₁ hs1S).symm (hwFree_allS s₂ hs2S) h12 _ hsub9
            (by rw [Finset.card_union_of_disjoint hF_disj_S, hF6, hS3]; omega))
        · push Not at hex_pair
          have hsole : ∀ s ∈ S, ∃ c ∈ K3, G.Adj s c ∧ ∀ s' ∈ S, s' ≠ s → ¬ G.Adj s' c := fun s hs => by
            obtain ⟨s₁, s₂, hs12, hSer⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hs, hS3] : (S.erase s).card = 2)
            have hs1S : s₁ ∈ S := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_self s₁ _)).2
            have hs2S : s₂ ∈ S := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂))).2
            have hs1_ne : s₁ ≠ s := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_self s₁ _)).1
            have hs2_ne : s₂ ≠ s := (Finset.mem_erase.mp (hSer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂))).1
            obtain ⟨c, hcK, hc_no1, hc_no2⟩ := hex_pair s₁ hs1S s₂ hs2S hs12
            obtain ⟨s', hs'⟩ := Finset.card_pos.mp (by have := hK3_deg1 c hcK (hK3_notA c hcK); omega : 0 < (G.neighborFinset c ∩ S).card)
            have hcs' := (G.mem_neighborFinset c s').mp (Finset.mem_inter.mp hs').1
            have hs'S := (Finset.mem_inter.mp hs').2
            have hS_eq' : S = {s, s₁, s₂} := card3_of_distinct hS3 hs hs1S hs2S hs1_ne.symm hs2_ne.symm hs12
            have hs'_eq : s' = s := by
              rw [hS_eq'] at hs'S; simp only [Finset.mem_insert, Finset.mem_singleton] at hs'S
              rcases hs'S with rfl | rfl | rfl
              · rfl
              · exact absurd hcs'.symm hc_no1
              · exact absurd hcs'.symm hc_no2
            refine ⟨c, hcK, hs'_eq ▸ hcs'.symm, fun t ht hts hadj => ?_⟩
            rw [hS_eq'] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact hts rfl
            · exact hc_no1 hadj
            · exact hc_no2 hadj
          -- Choose `sa ∈ N(w0) ∩ N(wA) ∩ S`, `sb ∈ (S.erase sa) ∩ N(wA)`, `sc ∈ (S.erase sa).erase sb`
          have hex_sa : ∃ sa ∈ S, G.Adj w0 sa ∧ G.Adj wA sa := by
            by_contra hno'; push Not at hno'
            have hsub : (G.neighborFinset w0 ∩ S) ∪ (G.neighborFinset wA ∩ S) ⊆ S :=
              Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
            have hdisj_sa : Disjoint (G.neighborFinset w0 ∩ S) (G.neighborFinset wA ∩ S) := by
              rw [Finset.disjoint_left]
              intro s hs1 hs2
              exact hno' s (Finset.mem_inter.mp hs1).2
                ((G.mem_neighborFinset w0 s).mp (Finset.mem_inter.mp hs1).1)
                ((G.mem_neighborFinset wA s).mp (Finset.mem_inter.mp hs2).1)
            have hc := (Finset.card_union_of_disjoint hdisj_sa).symm.trans_le (Finset.card_le_card hsub)
            rw [hS3] at hc; omega
          obtain ⟨sa, hsaS, hw0sa, hwAsa⟩ := hex_sa
          have hex_sb : ∃ sb ∈ S, sb ≠ sa ∧ G.Adj wA sb := by
            have hsub : (G.neighborFinset wA ∩ S).erase sa ⊆ S.erase sa := Finset.erase_subset_erase _ Finset.inter_subset_right
            have hpos : 0 < ((G.neighborFinset wA ∩ S).erase sa).card := by
              have := Finset.pred_card_le_card_erase (s := G.neighborFinset wA ∩ S) (a := sa); omega
            obtain ⟨sb, hsb⟩ := Finset.card_pos.mp hpos
            have hsb1 := (Finset.mem_erase.mp hsb).1
            have hsb2 := (Finset.mem_erase.mp hsb).2
            exact ⟨sb, (Finset.mem_inter.mp hsb2).2, hsb1, (G.mem_neighborFinset wA sb).mp (Finset.mem_inter.mp hsb2).1⟩
          obtain ⟨sb, hsbS, hsba, hwAsb⟩ := hex_sb
          obtain ⟨sc, hsc_eq⟩ := Finset.card_eq_one.mp (by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hsba, hsbS⟩),
                Finset.card_erase_of_mem hsaS, hS3] : ((S.erase sa).erase sb).card = 1)
          have hsc_er := hsc_eq ▸ Finset.mem_singleton_self sc
          have hscb : sc ≠ sb := (Finset.mem_erase.mp hsc_er).1
          have hsca : sc ≠ sa := (Finset.mem_erase.mp (Finset.mem_erase.mp hsc_er).2).1
          have hscS : sc ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hsc_er).2).2
          have hS_eq' : S = {sa, sb, sc} := card3_of_distinct hS3 hsaS hsbS hscS hsba.symm hsca.symm hscb.symm
          obtain ⟨ca, hcaK, hca_adj, hca_only⟩ := hsole sa hsaS
          obtain ⟨cb, hcbK, hcb_adj, hcb_only⟩ := hsole sb hsbS
          obtain ⟨cc, hccK, hcc_adj, hcc_only⟩ := hsole sc hscS
          have hcab : ca ≠ cb := fun h => (hcb_only sa hsaS hsba.symm (h ▸ hca_adj))
          have hcac : ca ≠ cc := fun h => (hcc_only sa hsaS hsca.symm (h ▸ hca_adj))
          have hcbc : cb ≠ cc := fun h => (hcc_only sb hsbS hscb.symm (h ▸ hcb_adj))
          have hK3_eq' : K3 = {ca, cb, cc} := card3_of_distinct hK3_card hcaK hcbK hccK hcab hcac hcbc
          have hK3_tri : ∀ c ∈ K3, ∀ c' ∈ K3, c ≠ c' → G.Adj c c' := fun c hc c' hc' hcc' => by
            have hc_deg : (G.neighborFinset c ∩ S).card ≤ 1 := by
              rw [hK3_eq'] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
              rcases hc with h1 | h1 | h1
              · rw [h1]; have hsub : G.neighborFinset ca ∩ S ⊆ {sa} := fun s hs => by
                  have hcs := ((G.mem_neighborFinset ca s).mp (Finset.mem_inter.mp hs).1).symm
                  have hsS := (Finset.mem_inter.mp hs).2
                  by_contra hne; exact hca_only s hsS (Finset.mem_singleton.not.mp hne) hcs
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sa)
              · rw [h1]; have hsub : G.neighborFinset cb ∩ S ⊆ {sb} := fun s hs => by
                  have hcs := ((G.mem_neighborFinset cb s).mp (Finset.mem_inter.mp hs).1).symm
                  have hsS := (Finset.mem_inter.mp hs).2
                  by_contra hne; exact hcb_only s hsS (Finset.mem_singleton.not.mp hne) hcs
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sb)
              · rw [h1]; have hsub : G.neighborFinset cc ∩ S ⊆ {sc} := fun s hs => by
                  have hcs := ((G.mem_neighborFinset cc s).mp (Finset.mem_inter.mp hs).1).symm
                  have hsS := (Finset.mem_inter.mp hs).2
                  by_contra hne; exact hcc_only s hsS (Finset.mem_singleton.not.mp hne) hcs
                exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton sc)
            have hcC := (Finset.mem_sdiff.mp (hK3_subF hc)).1
            have hbd := (resid_degC_bounds hres hcC).2.2.1 (hK3_notA c hc); dsimp [degC] at hbd
            have hsub : G.neighborFinset c ∩ C1 ⊆ (K3.erase c) ∪ (G.neighborFinset c ∩ S) := fun z hz => by
              have hcz := (G.mem_neighborFinset c z).mp (Finset.mem_inter.mp hz).1
              have hzC := (Finset.mem_inter.mp hz).2
              by_cases hzS : z ∈ S
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzS⟩)
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl c) (h ▸ hcz),
                  (hcomps K3 hK3_in).2.2.2.1 c hc z (Finset.mem_sdiff.mpr ⟨hzC, hzS⟩) hcz⟩)
            have heq : G.neighborFinset c ∩ K3 = K3.erase c :=
              Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr
                ⟨fun h => (G.loopless.irrefl c) (h ▸ (G.mem_neighborFinset c z).mp (Finset.mem_inter.mp hz).1),
                  (Finset.mem_inter.mp hz).2⟩) (by
                have hc1 : (G.neighborFinset c ∩ C1).card ≤ (G.neighborFinset c ∩ K3).card + (G.neighborFinset c ∩ S).card := by
                  have hsub2 : G.neighborFinset c ∩ C1 ⊆ (G.neighborFinset c ∩ K3) ∪ (G.neighborFinset c ∩ S) := fun z hz => by
                    rcases Finset.mem_union.mp (hsub hz) with hzK | hzS
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, (Finset.mem_erase.mp hzK).2⟩)
                    · exact Finset.mem_union_right _ hzS
                  exact (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
                rw [Finset.card_erase_of_mem hc, hK3_card]; omega)
            exact (G.mem_neighborFinset c c').mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hcc'.symm, hc'⟩)).1
          let g : Fin 9 → V := ![w0, sa, wA, sb, wFree, sc, cc, ca, cb]
          have hmem : ∀ i : Fin 9, g i ∈ C1 := fun i => by
            fin_cases i
            · exact hw0C
            · exact hSsub hsaS
            · exact hwAC
            · exact hSsub hsbS
            · exact hwFree_C
            · exact hSsub hscS
            · exact (Finset.mem_sdiff.mp (hK3_subF hccK)).1
            · exact (Finset.mem_sdiff.mp (hK3_subF hcaK)).1
            · exact (Finset.mem_sdiff.mp (hK3_subF hcbK)).1
          have hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v := fun v hv => by
            by_cases hvS : v ∈ S
            · rw [hS_eq'] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
              rcases hvS with rfl | rfl | rfl
              · exact ⟨1, rfl⟩
              · exact ⟨3, rfl⟩
              · exact ⟨5, rfl⟩
            · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
              rcases Finset.mem_union.mp (hIK3_eqF ▸ hvF) with hvI | hvK
              · have hI_eq'' : I = {w0, wA, wFree} := card3_of_distinct hI_card3 hw0I hwAI hwFree_I hwA0.symm hwFree_0.symm hwFree_A.symm
                rw [hI_eq''] at hvI; simp only [Finset.mem_insert, Finset.mem_singleton] at hvI
                rcases hvI with rfl | rfl | rfl
                · exact ⟨0, rfl⟩
                · exact ⟨2, rfl⟩
                · exact ⟨4, rfl⟩
              · rw [hK3_eq'] at hvK; simp only [Finset.mem_insert, Finset.mem_singleton] at hvK
                rcases hvK with rfl | rfl | rfl
                · exact ⟨7, rfl⟩
                · exact ⟨8, rfl⟩
                · exact ⟨6, rfl⟩
          have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := fun i => by
            fin_cases i
            · exact hw0sa
            · exact hwAsa.symm
            · exact hwAsb
            · exact (hwFree_allS sb hsbS).symm
            · exact hwFree_allS sc hscS
            · exact hcc_adj
            · exact hK3_tri cc hccK ca hcaK hcac.symm
            · exact hK3_tri ca hcaK cb hcbK hcab
          exact hnoHam (hamPath9_of_cover hC1 g hmem hcov huw0 hadj)
      · push Not at hI_other
        -- Case 4: `A = {w0, c0}` with `w0 ∈ I`, `c0 ∈ K3`!
        obtain ⟨c0, hc0A, hc0_ne⟩ : ∃ c0 ∈ A, c0 ≠ w0 := by
          have hpos : 0 < (A.erase w0).card := by
            have hA2' : A.card = 2 := hA2; rw [Finset.card_erase_of_mem hw0A, hA2']; omega
          obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hpos
          exact ⟨c0, (Finset.mem_erase.mp hc0).2, (Finset.mem_erase.mp hc0).1⟩
        have hc0K3 : c0 ∈ K3 := by
          rcases Finset.mem_union.mp (hIK3_eqF ▸ hAF hc0A) with hc0I | hc0K
          · exact absurd hc0A (hI_other c0 hc0I hc0_ne)
          · exact hc0K
        have hA_eq2 : A = {w0, c0} := (Finset.eq_of_subset_of_card_le (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hc0_ne.symm, hA2])).symm
        have hw1_notA : w1 ∉ A := fun h => by
          rw [hA_eq2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl; exact hw10 rfl; exact Finset.disjoint_right.mp hIK3_disj hc0K3 hw1I
        have hw2_notA : w2 ∉ A := fun h => by
          rw [hA_eq2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl; exact hw20 rfl; exact Finset.disjoint_right.mp hIK3_disj hc0K3 hw2I
        have hw1_allS : ∀ s ∈ S, G.Adj w1 s := fun s hs =>
          (G.mem_neighborFinset w1 s).mp (Finset.mem_inter.mp (hI_eqS w1 hw1I hw1_notA ▸ hs)).1
        have hw2_allS : ∀ s ∈ S, G.Adj w2 s := fun s hs =>
          (G.mem_neighborFinset w2 s).mp (Finset.mem_inter.mp (hI_eqS w2 hw2I hw2_notA ▸ hs)).1
        obtain ⟨p1, p2, hp12, hp_eq⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hc0K3, hK3_card] : (K3.erase c0).card = 2)
        have hp1K : p1 ∈ K3 := (Finset.mem_erase.mp (hp_eq ▸ Finset.mem_insert_self p1 _)).2
        have hp2K : p2 ∈ K3 := (Finset.mem_erase.mp (hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2))).2
        have hp10 : p1 ≠ c0 := (Finset.mem_erase.mp (hp_eq ▸ Finset.mem_insert_self p1 _)).1
        have hp20 : p2 ≠ c0 := (Finset.mem_erase.mp (hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2))).1
        have hp1_notA : p1 ∉ A := fun h => by
          rw [hA_eq2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl; exact Finset.disjoint_right.mp hIK3_disj hp1K hw0I; exact hp10 rfl
        have hp2_notA : p2 ∉ A := fun h => by
          rw [hA_eq2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl; exact Finset.disjoint_right.mp hIK3_disj hp2K hw0I; exact hp20 rfl
        have hK3_eq3 : K3 = {c0, p1, p2} := card3_of_distinct hK3_card hc0K3 hp1K hp2K hp10.symm hp20.symm hp12
        have hpath_exitK3 : ∀ q1 q2 s : V, q1 ∈ K3 → q2 ∈ K3 → s ∈ S →
            c0 ≠ q1 → c0 ≠ q2 → q1 ≠ q2 →
            G.Adj c0 q1 → G.Adj q1 q2 → G.Adj q2 s → HasHamPathFromNuCellA G C1 u := by
          intro q1 q2 s hq1K hq2K hsS hq10 hq20 hq12 hc0q1 hq1q2 hq2s
          have hS_er2 : (S.erase s).card = 2 := by rw [Finset.card_erase_of_mem hsS, hS3]
          have hex_s' : ∃ s' ∈ S.erase s, G.Adj w0 s' := by
            by_contra hno'; push Not at hno'
            have hsub : G.neighborFinset w0 ∩ S ⊆ {s} := fun z hz => by
              have hwz := (G.mem_neighborFinset w0 z).mp (Finset.mem_inter.mp hz).1
              have hzS := (Finset.mem_inter.mp hz).2
              by_contra hzs
              exact hno' z (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hzs, hzS⟩) hwz
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s); omega
          obtain ⟨s', hs'_er, hw0s'⟩ := hex_s'
          have hs'S : s' ∈ S := (Finset.mem_erase.mp hs'_er).2
          have hs'_ne : s' ≠ s := (Finset.mem_erase.mp hs'_er).1
          obtain ⟨s'', hs''_eq⟩ := Finset.card_eq_one.mp (by
            rw [Finset.card_erase_of_mem hs'_er, hS_er2] : ((S.erase s).erase s').card = 1)
          have hs''_er := hs''_eq ▸ Finset.mem_singleton_self s''
          have hs''_ne' : s'' ≠ s' := (Finset.mem_erase.mp hs''_er).1
          have hs''_ne : s'' ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hs''_er).2).1
          have hs''S : s'' ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs''_er).2).2
          have hS_eq' : S = {s, s', s''} := card3_of_distinct hS3 hsS hs'S hs''S hs'_ne.symm hs''_ne.symm hs''_ne'.symm
          have hK3_eq' : K3 = {c0, q1, q2} := card3_of_distinct hK3_card hc0K3 hq1K hq2K hq10 hq20 hq12
          let g : Fin 9 → V := ![c0, q1, q2, s, w1, s'', w2, s', w0]
          have hmem : ∀ i : Fin 9, g i ∈ C1 := fun i => by
            fin_cases i
            · exact (Finset.mem_sdiff.mp (hK3_subF hc0K3)).1
            · exact (Finset.mem_sdiff.mp (hK3_subF hq1K)).1
            · exact (Finset.mem_sdiff.mp (hK3_subF hq2K)).1
            · exact hSsub hsS
            · exact hw1C
            · exact hSsub hs''S
            · exact hw2C
            · exact hSsub hs'S
            · exact hw0C
          have hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v := fun v hv => by
            by_cases hvS : v ∈ S
            · rw [hS_eq'] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
              rcases hvS with rfl | rfl | rfl
              · exact ⟨3, rfl⟩
              · exact ⟨7, rfl⟩
              · exact ⟨5, rfl⟩
            · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
              rcases Finset.mem_union.mp (hIK3_eqF ▸ hvF) with hvI | hvK
              · rw [hI_eq3] at hvI; simp only [Finset.mem_insert, Finset.mem_singleton] at hvI
                rcases hvI with rfl | rfl | rfl
                · exact ⟨8, rfl⟩
                · exact ⟨4, rfl⟩
                · exact ⟨6, rfl⟩
              · rw [hK3_eq'] at hvK; simp only [Finset.mem_insert, Finset.mem_singleton] at hvK
                rcases hvK with rfl | rfl | rfl
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
          have huc0 : G.Adj u (g 0) := (G.mem_neighborFinset u c0).mp (Finset.mem_inter.mp hc0A).1
          have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := fun i => by
            fin_cases i
            · exact hc0q1
            · exact hq1q2
            · exact hq2s
            · exact (hw1_allS s hsS).symm
            · exact hw1_allS s'' hs''S
            · exact (hw2_allS s'' hs''S).symm
            · exact hw2_allS s' hs'S
            · exact hw0s'.symm
          exact hamPath9_of_cover hC1 g hmem hcov huc0 hadj
        have hpath_enterK3 : ∀ s q1 q2 : V, s ∈ S → q1 ∈ K3 → q2 ∈ K3 →
            c0 ≠ q1 → c0 ≠ q2 → q1 ≠ q2 →
            G.Adj s c0 → G.Adj c0 q1 → G.Adj q1 q2 → HasHamPathFromNuCellA G C1 u := by
          intro s q1 q2 hsS hq1K hq2K hq10 hq20 hq12 hsc0 hc0q1 hq1q2
          have hS_er2 : (S.erase s).card = 2 := by rw [Finset.card_erase_of_mem hsS, hS3]
          have hex_s' : ∃ s' ∈ S.erase s, G.Adj w0 s' := by
            by_contra hno'; push Not at hno'
            have hsub : G.neighborFinset w0 ∩ S ⊆ {s} := fun z hz => by
              have hwz := (G.mem_neighborFinset w0 z).mp (Finset.mem_inter.mp hz).1
              have hzS := (Finset.mem_inter.mp hz).2
              by_contra hzs
              exact hno' z (Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hzs, hzS⟩) hwz
            have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton s); omega
          obtain ⟨s', hs'_er, hw0s'⟩ := hex_s'
          have hs'S : s' ∈ S := (Finset.mem_erase.mp hs'_er).2
          have hs'_ne : s' ≠ s := (Finset.mem_erase.mp hs'_er).1
          obtain ⟨s'', hs''_eq⟩ := Finset.card_eq_one.mp (by
            rw [Finset.card_erase_of_mem hs'_er, hS_er2] : ((S.erase s).erase s').card = 1)
          have hs''_er := hs''_eq ▸ Finset.mem_singleton_self s''
          have hs''_ne' : s'' ≠ s' := (Finset.mem_erase.mp hs''_er).1
          have hs''_ne : s'' ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hs''_er).2).1
          have hs''S : s'' ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs''_er).2).2
          have hS_eq' : S = {s, s', s''} := card3_of_distinct hS3 hsS hs'S hs''S hs'_ne.symm hs''_ne.symm hs''_ne'.symm
          have hK3_eq' : K3 = {c0, q1, q2} := card3_of_distinct hK3_card hc0K3 hq1K hq2K hq10 hq20 hq12
          let g : Fin 9 → V := ![w0, s', w2, s'', w1, s, c0, q1, q2]
          have hmem : ∀ i : Fin 9, g i ∈ C1 := fun i => by
            fin_cases i
            · exact hw0C
            · exact hSsub hs'S
            · exact hw2C
            · exact hSsub hs''S
            · exact hw1C
            · exact hSsub hsS
            · exact (Finset.mem_sdiff.mp (hK3_subF hc0K3)).1
            · exact (Finset.mem_sdiff.mp (hK3_subF hq1K)).1
            · exact (Finset.mem_sdiff.mp (hK3_subF hq2K)).1
          have hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v := fun v hv => by
            by_cases hvS : v ∈ S
            · rw [hS_eq'] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
              rcases hvS with rfl | rfl | rfl
              · exact ⟨5, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨3, rfl⟩
            · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
              rcases Finset.mem_union.mp (hIK3_eqF ▸ hvF) with hvI | hvK
              · rw [hI_eq3] at hvI; simp only [Finset.mem_insert, Finset.mem_singleton] at hvI
                rcases hvI with rfl | rfl | rfl
                · exact ⟨0, rfl⟩
                · exact ⟨4, rfl⟩
                · exact ⟨2, rfl⟩
              · rw [hK3_eq'] at hvK; simp only [Finset.mem_insert, Finset.mem_singleton] at hvK
                rcases hvK with rfl | rfl | rfl
                · exact ⟨6, rfl⟩
                · exact ⟨7, rfl⟩
                · exact ⟨8, rfl⟩
          have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := fun i => by
            fin_cases i
            · exact hw0s'
            · exact (hw2_allS s' hs'S).symm
            · exact hw2_allS s'' hs''S
            · exact (hw1_allS s'' hs''S).symm
            · exact hw1_allS s hsS
            · exact hsc0
            · exact hc0q1
            · exact hq1q2
          exact hamPath9_of_cover hC1 g hmem hcov huw0 hadj
        have hp_miss_deg2 : ∀ q1 q2 : V, q1 ∈ K3 → q2 ∈ K3 → c0 ≠ q1 → c0 ≠ q2 → q1 ≠ q2 →
            ¬ G.Adj q1 q2 → 2 ≤ (G.neighborFinset q1 ∩ S).card := fun q1 q2 hq1K hq2K hq10 hq20 hq12 hno_adj => by
          have hq1C := (Finset.mem_sdiff.mp (hK3_subF hq1K)).1
          have hq1_notA : q1 ∉ A := fun h => by
            rw [hA_eq2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl; exact Finset.disjoint_right.mp hIK3_disj hq1K hw0I; exact hq10 rfl
          have hbd := (resid_degC_bounds hres hq1C).2.2.1 hq1_notA; dsimp [degC] at hbd
          have hK3_eq' : K3 = {c0, q1, q2} := card3_of_distinct hK3_card hc0K3 hq1K hq2K hq10 hq20 hq12
          have hsub : G.neighborFinset q1 ∩ C1 ⊆ {c0} ∪ (G.neighborFinset q1 ∩ S) := fun z hz => by
            have hqz := (G.mem_neighborFinset q1 z).mp (Finset.mem_inter.mp hz).1
            have hzC := (Finset.mem_inter.mp hz).2
            by_cases hzS : z ∈ S
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzS⟩)
            · have hzK := (hcomps K3 hK3_in).2.2.2.1 q1 hq1K z (Finset.mem_sdiff.mpr ⟨hzC, hzS⟩) hqz
              rw [hK3_eq'] at hzK; simp only [Finset.mem_insert, Finset.mem_singleton] at hzK
              rcases hzK with rfl | rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_singleton_self z)
              · exact absurd hqz (G.loopless.irrefl _)
              · exact absurd hqz hno_adj
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [Finset.card_singleton] at hc; omega
        by_cases hp12_adj : G.Adj p1 p2
        · by_cases hc0p1 : G.Adj c0 p1
          · by_cases hc0p2 : G.Adj c0 p2
            · obtain ⟨s, hsS, y, hyK, hsy⟩ := (hcomps K3 hK3_in).2.2.2.2
              rw [hK3_eq3] at hyK; simp only [Finset.mem_insert, Finset.mem_singleton] at hyK
              rcases hyK with h1 | h1 | h1
              · rw [h1] at hsy; exact hnoHam (hpath_enterK3 s p1 p2 hsS hp1K hp2K hp10.symm hp20.symm hp12 hsy hc0p1 hp12_adj)
              · rw [h1] at hsy; exact hnoHam (hpath_exitK3 p2 p1 s hp2K hp1K hsS hp20.symm hp10.symm hp12.symm hc0p2 hp12_adj.symm hsy.symm)
              · rw [h1] at hsy; exact hnoHam (hpath_exitK3 p1 p2 s hp1K hp2K hsS hp10.symm hp20.symm hp12 hc0p1 hp12_adj hsy.symm)
            · obtain ⟨s, hs⟩ := Finset.card_pos.mp (hK3_deg1 p2 hp2K hp2_notA)
              have hp2s := (G.mem_neighborFinset p2 s).mp (Finset.mem_inter.mp hs).1
              exact hnoHam (hpath_exitK3 p1 p2 s hp1K hp2K (Finset.mem_inter.mp hs).2 hp10.symm hp20.symm hp12 hc0p1 hp12_adj hp2s)
          · obtain ⟨hc0p2, _⟩ := conn_card3_missing_adj hK3_conn hK3_eq3 hp10.symm hp20.symm hp12 hc0p1
            obtain ⟨s, hs⟩ := Finset.card_pos.mp (hK3_deg1 p1 hp1K hp1_notA)
            have hp1s := (G.mem_neighborFinset p1 s).mp (Finset.mem_inter.mp hs).1
            exact hnoHam (hpath_exitK3 p2 p1 s hp2K hp1K (Finset.mem_inter.mp hs).2 hp20.symm hp10.symm hp12.symm hc0p2 hp12_adj.symm hp1s)
        · have hp1_S2 := hp_miss_deg2 p1 p2 hp1K hp2K hp10.symm hp20.symm hp12 hp12_adj
          let Sw0 := G.neighborFinset w0 ∩ S
          have hSw0_sub : Sw0 ⊆ S := Finset.inter_subset_right
          have hSw0_2 : 2 ≤ Sw0.card := hw0_S2
          have hno_s_p1 : ∀ s ∈ Sw0, ¬ G.Adj s p1 := fun s hs hsp1 => by
            have hsS : s ∈ S := hSw0_sub hs
            have hw0s : G.Adj w0 s := (G.mem_neighborFinset w0 s).mp (Finset.mem_inter.mp hs).1
            have hsC : s ∈ C1 := hSsub hsS
            have hdisj1 : Disjoint {w1, w2} Sw0 := Disjoint.mono
              (Finset.insert_subset_iff.mpr ⟨hI_subF hw1I, Finset.singleton_subset_iff.mpr (hI_subF hw2I)⟩)
              hSw0_sub hF_disj_S
            have hp1_not : p1 ∉ ({w0, c0} ∪ ({w1, w2} ∪ Sw0) : Finset V) := by
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨⟨fun h => Finset.disjoint_right.mp hIK3_disj hp1K (h ▸ hw0I), hp10⟩,
                ⟨fun h => Finset.disjoint_right.mp hIK3_disj hp1K (h ▸ hw1I),
                 fun h => Finset.disjoint_right.mp hIK3_disj hp1K (h ▸ hw2I)⟩,
                fun h => (Finset.mem_sdiff.mp (hK3_subF hp1K)).2 (hSw0_sub h)⟩
            have hdisj2 : Disjoint {w0, c0} ({w1, w2} ∪ Sw0) := by
              rw [Finset.disjoint_left]; intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
              rcases hv with rfl | rfl
              · exact ⟨⟨hw10.symm, hw20.symm⟩, fun h => (Finset.mem_sdiff.mp hw0F).2 (hSw0_sub h)⟩
              · exact ⟨⟨fun h => Finset.disjoint_right.mp hIK3_disj hc0K3 (h ▸ hw1I),
                    fun h => Finset.disjoint_right.mp hIK3_disj hc0K3 (h ▸ hw2I)⟩,
                  fun h => (Finset.mem_sdiff.mp (hK3_subF hc0K3)).2 (hSw0_sub h)⟩
            have hsub : insert p1 ({w0, c0} ∪ ({w1, w2} ∪ Sw0)) ⊆
                (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset w0 ∩ C1) ∪ (G.neighborFinset s ∩ C1) := fun v hv => by
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hsp1, (Finset.mem_sdiff.mp (hK3_subF hp1K)).1⟩)
              · rcases Finset.mem_union.mp hv' with hvA | hvWS
                · rw [← hA_eq2] at hvA; exact Finset.mem_union_left _ (Finset.mem_union_left _ hvA)
                · rcases Finset.mem_union.mp hvWS with hv12 | hvS
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv12
                    rcases hv12 with rfl | rfl
                    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (hw1_allS s hsS).symm, hw1C⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (hw2_allS s hsS).symm, hw2C⟩)
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvS).1, hSsub (hSw0_sub hvS)⟩))
            have h7 : 7 ≤ (insert p1 ({w0, c0} ∪ ({w1, w2} ∪ Sw0))).card := by
              rw [Finset.card_insert_of_notMem hp1_not, Finset.card_union_of_disjoint hdisj2,
                  Finset.card_pair hc0_ne.symm, Finset.card_union_of_disjoint hdisj1,
                  Finset.card_pair hw12]
              omega
            exact hRC (ruleC_loc_of_sub7 hw0C hsC huw0 hw0s _ hsub h7)
          have hsub_p1 : G.neighborFinset p1 ∩ S ⊆ S \ Sw0 := fun s hs =>
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hs).2, fun hs' =>
              hno_s_p1 s hs' ((G.mem_neighborFinset p1 s).mp (Finset.mem_inter.mp hs).1).symm⟩
          have hc1 := Finset.card_le_card hsub_p1
          have hc2 : (S \ Sw0).card ≤ 1 := by rw [Finset.card_sdiff_of_subset hSw0_sub, hS3]; omega
          omega

lemma h11k_k3 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS3 : S.card = 3)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (hnoHam : ¬ HasHamPathFromNuCellA G C1 u)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hbiU : comps.biUnion id = C1 \ S)
    (hsum : ∑ K ∈ comps, K.card = 9 - S.card)
    (hge : S.card + 1 ≤ comps.card) :
    RuleB_loc G u C1 ∨ RuleC_loc G u C1 := by
  by_cases hc6 : 6 ≤ comps.card
  · exact absurd (h11k_k3_6singletons hres hC1 hSsub hS3 hA2 comps hcomps hbiU hsum hc6) id
  · by_cases hc5 : comps.card = 5
    · exact Or.inl (h11k_k3_11112 hres hC1 hSsub hS3 hA2 comps hcomps hdisj hbiU hsum hc5)
    · have hc4 : comps.card = 4 := by omega
      by_cases hex3 : ∃ K3 ∈ comps, 3 ≤ K3.card
      · obtain ⟨K3, hK3_in, hK3_3⟩ := hex3
        have hK3_eq3 : K3.card = 3 := by
          have hge1 : ∀ K ∈ comps, 1 ≤ K.card := fun K hK => Finset.card_pos.mpr (hcomps K hK).2.1
          have hsum_er : ∑ K ∈ comps.erase K3, 1 ≤ ∑ K ∈ comps.erase K3, K.card :=
            Finset.sum_le_sum fun K hK => hge1 K (Finset.mem_erase.mp hK).2
          have hsplit : ∑ K ∈ comps, K.card = K3.card + ∑ K ∈ comps.erase K3, K.card :=
            (Finset.add_sum_erase comps Finset.card hK3_in).symm
          rw [Finset.sum_const, Finset.card_erase_of_mem hK3_in, smul_eq_mul, mul_one, hc4] at hsum_er
          omega
        exact h11k_k3_1113 hres hC1 hSsub hS3 hA2 hnoHam comps hcomps hdisj hbiU hsum hc4 K3 hK3_in hK3_eq3
      · push Not at hex3
        exact Or.inl (h11k_k3_1122 hres hC1 hSsub hS3 hA2 comps hcomps hdisj hbiU hsum hc4
          (fun K hK => Nat.le_of_lt_succ (hex3 K hK)))

/- ## Section 4: `k = 2` Closure (`h11k_k2`) -/


end WOWII190
