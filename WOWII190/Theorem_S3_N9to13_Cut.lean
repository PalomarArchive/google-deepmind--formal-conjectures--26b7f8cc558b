module

public import WOWII190.Theorem_S3_N9to13_Cut_Part1

@[expose] public section


set_option maxHeartbeats 1200000

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]


/-- **`|N(u) ∩ C1| = 1` dichotomy**: for `3 ≤ |C1| ≤ 9`, `C1` connected, `u` with a unique
neighbour `x` in `C1`, and every `v ∈ C1` having `≥ 3` neighbours in `insert u C1`,
either `CompCDS_k G C1 u 3`, and additionally either a Hamiltonian path of `C1` from `u`
or `CompCDS_k G C1 u 4`. -/
lemma c1_dichotomy_le1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1 : Finset V) (u : V) (huC1 : u ∉ C1) (hC1conn : IsConnectedSet G C1)
    (h1 : (G.neighborFinset u ∩ C1).card = 1)
    (hminC1 : ∀ v ∈ C1, 3 ≤ (G.neighborFinset v ∩ insert u C1).card)
    (hC1card3 : 3 ≤ C1.card) (hC1card9 : C1.card ≤ 9) :
    CompCDS_k G C1 u 3 ∧ (HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4) := by
  classical
  obtain ⟨x, hxeq⟩ := Finset.card_eq_one.mp h1
  have hx_mem : x ∈ G.neighborFinset u ∩ C1 := by rw [hxeq]; exact Finset.mem_singleton_self x
  have hxC : x ∈ C1 := (Finset.mem_inter.mp hx_mem).2
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx_mem).1
  have hxuniq : ∀ v ∈ C1, G.Adj u v → v = x := by
    intro v hvC huv
    have hmem : v ∈ G.neighborFinset u ∩ C1 :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvC⟩
    rw [hxeq] at hmem
    exact Finset.mem_singleton.mp hmem
  have hdeg2 : ∀ v ∈ C1, 2 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv
    have h3 := hminC1 v hv
    have hsub : G.neighborFinset v ∩ insert u C1 ⊆ insert u (G.neighborFinset v ∩ C1) := by
      intro w hw
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · rw [hwu]; exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  have hdeg3 : ∀ v ∈ C1, v ≠ x → 3 ≤ (G.neighborFinset v ∩ C1).card := by
    intro v hv hvx
    have h3 := hminC1 v hv
    have hnotadj : ¬ G.Adj u v := fun h => hvx (hxuniq v hv h)
    have hsub : G.neighborFinset v ∩ insert u C1 ⊆ G.neighborFinset v ∩ C1 := by
      intro w hw
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw).2 with hwu | hwC
      · rw [hwu] at hw
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp hw).1
        exact absurd hvu.symm hnotadj
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwC⟩
    exact h3.trans (Finset.card_le_card hsub)
  have hdegx_ge2 : 2 ≤ (G.neighborFinset x ∩ C1).card := hdeg2 x hxC
  by_cases hm3 : C1.card = 3
  · exfalso
    have hcpos : 0 < (C1.erase x).card := by
      rw [Finset.card_erase_of_mem hxC, hm3]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcpos
    have hyC : y ∈ C1 := (Finset.mem_erase.mp hy).2
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyu : ¬ G.Adj u y := fun h => hyx (hxuniq y hyC h)
    have h3 := hminC1 y hyC
    have hsub : G.neighborFinset y ∩ insert u C1 ⊆ C1.erase y := by
      intro w hw
      have h1 := Finset.mem_inter.mp hw
      rcases Finset.mem_insert.mp h1.2 with hwu | hwC
      · rw [hwu] at h1
        have hyu' : G.Adj y u := (G.mem_neighborFinset y u).mp h1.1
        exact absurd hyu'.symm hyu
      · exact Finset.mem_erase.mpr
          ⟨fun h => G.loopless.irrefl y (h ▸ (G.mem_neighborFinset y w).mp h1.1), hwC⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyC, hm3] at hc
    omega
  have hcard4 : 4 ≤ C1.card := by omega
  have hCDS3 : CompCDS_k G C1 u 3 := by
    by_cases hm4 : C1.card = 4
    · refine ⟨{x}, Finset.singleton_subset_iff.mpr hxC, by rw [Finset.card_singleton]; omega, ?_, ?_⟩
      · refine isConnectedSet_insert_of_adj G ?_ (Finset.mem_singleton_self x) hux
        refine ⟨⟨x, Finset.mem_singleton_self x⟩, fun p hp q hq => ?_⟩
        rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq]
        exact rIn_refl G _ (Finset.mem_singleton_self x)
      · intro v hv
        by_cases hvx : v = x
        · rw [hvx]
          exact ⟨x, by simp, Finset.mem_insert_self x _⟩
        · have h3 := hdeg3 v hv hvx
          have hsub : G.neighborFinset v ∩ C1 ⊆ C1.erase v := fun w hw =>
            Finset.mem_erase.mpr
              ⟨fun h => G.loopless.irrefl v (h ▸ (G.mem_neighborFinset v w).mp
                (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv, hm4] at hc
          have heqcard : (G.neighborFinset v ∩ C1).card = 3 := by omega
          have hce : (C1.erase v).card = 3 := by rw [Finset.card_erase_of_mem hv, hm4]
          have heqset : G.neighborFinset v ∩ C1 = C1.erase v :=
            Finset.eq_of_subset_of_card_le hsub (by rw [heqcard, hce])
          have hxset : x ∈ G.neighborFinset v ∩ C1 := by
            rw [heqset]
            exact Finset.mem_erase.mpr ⟨fun h => hvx h.symm, hxC⟩
          have hvx_adj : G.Adj v x :=
            (G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hxset).1
          exact ⟨x, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hvx_adj)⟩
    · exact c1_le1_cds_of_kw3 G C1 u x huC1 hxC hux hC1conn hminC1 (d := 3) (k := 3)
        (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hm4 : C1.card = 4
  · exact ⟨hCDS3, Or.inl (c1_le1_small_hamPath G C1 u x hxC hux hC1conn hdeg2 hdeg3
      (by omega) (by omega))⟩
  by_cases hm5 : C1.card = 5
  · exact ⟨hCDS3, Or.inl (c1_le1_small_hamPath G C1 u x hxC hux hC1conn hdeg2 hdeg3
      (by omega) (by omega))⟩
  by_cases hm6 : C1.card = 6
  · exact ⟨hCDS3, Or.inl (c1_le1_small_hamPath G C1 u x hxC hux hC1conn hdeg2 hdeg3
      (by omega) (by omega))⟩
  by_cases hdx : 3 ≤ (G.neighborFinset x ∩ C1).card
  · have hCDS4 : CompCDS_k G C1 u 4 := by
      by_cases hm9 : C1.card = 9
      · exact c1_le1_cds_of_kw3 G C1 u x huC1 hxC hux hC1conn hminC1 (d := 3) (k := 4)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact c1_le1_cds_of_kw3 G C1 u x huC1 hxC hux hC1conn hminC1 (d := 4) (k := 4)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    exact ⟨hCDS3, Or.inr hCDS4⟩
  · have hdegx2eq : (G.neighborFinset x ∩ C1).card = 2 := by omega
    by_cases hm9 : C1.card = 9
    · exact ⟨hCDS3, Or.inr (c1_le1_cds_of_kw3 G C1 u x huC1 hxC hux hC1conn hminC1
        (d := 3) (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega))⟩
    by_cases hm8 : C1.card = 8
    · exact ⟨hCDS3, Or.inr (c1_le1_cds4_eight G C1 u x huC1 hxC hux hC1conn hminC1
        hm8 hdegx2eq h1)⟩
    · have hm7 : C1.card = 7 := by omega
      exact ⟨hCDS3, Or.inl (c1_le1_seven_hamPath G C1 u x hxC hux hC1conn hm7 hdegx2eq
        hdeg2 hdeg3)⟩



/-! ### Section 5B: `m0 = 1` 2-Connected Closures (`n = 9, 10, 11, 12`) -/

private lemma ls6_of_cds_Gprime (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : G.Adj u z) (D : Finset V)
    (hDsub : D ⊆ Finset.univ.erase z) (huD : u ∈ D)
    (hDconn : IsConnectedSet G D)
    (hDdom : ∀ v ∈ Finset.univ.erase z, ∃ d ∈ D, d ∈ closedN G v)
    (hDcard : D.card + 6 ≤ Fintype.card V) :
    (6 : ℝ) ≤ Ls G := by
  have hDomAll : ∀ v : V, ∃ d ∈ D, d ∈ closedN G v := fun v => by
    by_cases hvz : v = z
    · exact ⟨u, huD, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr (hvz ▸ huz.symm))⟩
    · exact hDdom v (Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ v⟩)
  have hL : ((Fintype.card V - D.card : ℕ) : ℝ) ≤ Ls G := ls_ge_of_cds G D hDconn hDomAll
  have h6 : (6 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 6 ≤ Fintype.card V - D.card)
  exact h6.trans hL

private lemma traceable_of_hp_Gprime [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z u : V) (huz : G.Adj u z)
    (hcard3 : 3 ≤ Fintype.card V)
    (P : PathVec (G.induce ((Finset.univ.erase z : Finset V) : Set V)) (Fintype.card V - 2))
    (hP0 : (P.f 0).1 = u)
    (hPsurj : ∀ v ∈ Finset.univ.erase z, ∃ i, (P.f i).1 = v) :
    IsTraceable G := by
  let C0 : Finset V := {z}
  let C1 : Finset V := (Finset.univ.erase u).erase z
  have hdisj : Disjoint C0 C1 := Finset.disjoint_singleton_left.mpr (fun h => (Finset.mem_erase.mp h).1 rfl)
  have hcover : Finset.univ.erase u = C0 ∪ C1 := by
    ext x; simp only [C0, C1, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hxu; by_cases hxz : x = z; exact Or.inl hxz; exact Or.inr ⟨hxz, hxu⟩
    · rintro (rfl | ⟨_, hxu⟩); exact huz.ne.symm; exact hxu
  have hC0card : C0.card = 1 := Finset.card_singleton z
  have hP0_hp : HasHamPathFromNu G C0 u :=
    ⟨{ f := fun _ => z, inj := fun a b _ => Fin.ext (by have ha := a.2; have hb := b.2; simp only [hC0card] at ha hb; omega),
       adj := fun t => by have ht := t.2; simp only [hC0card] at ht; omega },
     fun _ => Finset.mem_singleton_self z,
     fun v hv => ⟨⟨0, by rw [hC0card]; omega⟩, (Finset.mem_singleton.mp hv).symm⟩, huz⟩
  have hC1card : C1.card = Fintype.card V - 2 := by
    have hu_in : u ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨huz.ne, Finset.mem_univ u⟩
    have heq : C1 = (Finset.univ.erase z).erase u := by ext x; simp [C1, and_comm]
    rw [heq, Finset.card_erase_of_mem hu_in, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    omega
  have hC1pos : 1 ≤ C1.card := by omega
  let P1 : PathVec G (C1.card - 1) :=
    { f := fun i => (P.f ⟨i.1 + 1, by omega⟩).1
      inj := fun a b hab => Fin.ext (by
        have h := congrArg Fin.val (P.inj (Subtype.ext hab)); dsimp at h; omega)
      adj := fun i => by
        have heq : (⟨i.succ.1 + 1, by omega⟩ : Fin (Fintype.card V - 2 + 1)) =
            (⟨i.1 + 1, by omega⟩ : Fin (Fintype.card V - 2)).succ := Fin.ext (by simp)
        change G.Adj (P.f ⟨i.1 + 1, by omega⟩).1 (P.f ⟨i.succ.1 + 1, by omega⟩).1
        rw [heq]; exact P.adj ⟨i.1 + 1, by omega⟩ }
  have hP1cov : ∀ i, P1.f i ∈ C1 := fun i => by
    have h1 : (P.f ⟨i.1 + 1, by omega⟩).1 ∈ Finset.univ.erase z := (P.f ⟨i.1 + 1, by omega⟩).2
    have hne : (P.f ⟨i.1 + 1, by omega⟩).1 ≠ u := fun h => by
      have hinj := congrArg Fin.val (P.inj (Subtype.ext (h.trans hP0.symm)))
      dsimp at hinj; omega
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h1).1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
  have hP1surj : ∀ v ∈ C1, ∃ i, P1.f i = v := fun v hv => by
    have hv' : v ∈ Finset.univ.erase z := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ v⟩
    obtain ⟨j, hj⟩ := hPsurj v hv'
    have hj0 : j.1 ≠ 0 := fun h0 => by
      have hv_ne : v ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      rw [← hj, show j = 0 from Fin.ext h0, hP0] at hv_ne; exact hv_ne rfl
    refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
    dsimp [P1]
    have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin (Fintype.card V - 2 + 1)) = j := Fin.ext (Nat.sub_add_cancel (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hj0)))
    exact (congrArg (fun t => (P.f t).1) hj_eq).trans hj
  have hP1u : G.Adj u (P1.f 0) := by
    have h := P.adj ⟨0, by omega⟩
    have h0eq : (⟨0, by omega⟩ : Fin (Fintype.card V - 2)).castSucc = 0 := Fin.ext rfl
    have h1eq : (⟨0, by omega⟩ : Fin (Fintype.card V - 2)).succ = ⟨0 + 1, by omega⟩ := Fin.ext rfl
    rw [h0eq, h1eq] at h
    change G.Adj (P.f 0).1 (P1.f 0) at h
    rwa [hP0] at h
  exact traceable_of_hamPath_gluing G u C0 C1 (by simp [C0]) hC1pos hdisj hcover hP0_hp ⟨P1, hP1cov, hP1surj, hP1u⟩

private lemma longest_cycle_ge_6_twoConn {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hTwo : IsTwoConnected H)
    (u0 : W) (hdu2 : 2 ≤ H.degree u0) (hrest : ∀ v : W, v ≠ u0 → 3 ≤ H.degree v)
    (hW8 : 8 ≤ Fintype.card W) {ℓ : ℕ} (C : CycleVec H ℓ)
    (hmax : ∀ ℓ', ℓ < ℓ' → IsEmpty (CycleVec H ℓ')) : 6 ≤ ℓ := by
  by_contra hlt
  have hℓ3 : 3 ≤ ℓ := C.hm
  let R := Finset.univ \ C.verts
  have hRcard : 3 ≤ R.card := by
    have hle : C.verts ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hle, Finset.card_univ, C.card_verts]
    omega
  by_cases hadjR : ∃ x ∈ R, ∃ y ∈ R, H.Adj x y
  · obtain ⟨x, hxR, y, hyR, hxy⟩ := hadjR
    let K := R.filter (fun w => ReachIn H R x w)
    have hxK : x ∈ K := Finset.mem_filter.mpr ⟨hxR, rIn_refl H R hxR⟩
    have hyK : y ∈ K := Finset.mem_filter.mpr ⟨hyR, rIn_step H R hxR hyR hxy⟩
    have hK2 : 2 ≤ K.card := by
      have hsub : ({x, y} : Finset W) ⊆ K := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hxK
        · rw [Finset.mem_singleton.mp hw']; exact hyK
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hxy.ne] at this; exact this
    have hA2 := twoConn_attach_card_ge_two hTwo C hxR hK2
    let A := K.filter (fun w => ∃ c ∈ C.verts, H.Adj w c)
    let NC := C.verts.filter (fun c => ∃ w ∈ K, H.Adj w c)
    have hNC2 : 2 ≤ NC.card := by
      by_contra hNC1
      have hNC0 : NC.Nonempty := by
        have hApos : 0 < A.card := lt_of_lt_of_le (by omega) hA2
        obtain ⟨a, haA⟩ := Finset.card_pos.mp hApos
        obtain ⟨c, hcC, hac⟩ := (Finset.mem_filter.mp haA).2
        exact ⟨c, Finset.mem_filter.mpr ⟨hcC, a, (Finset.mem_filter.mp haA).1, hac⟩⟩
      have hNC_eq1 : NC.card = 1 := by have := Finset.card_pos.mpr hNC0; omega
      obtain ⟨c0, hc0_eq⟩ := Finset.card_eq_one.mp hNC_eq1
      have hc0C : c0 ∈ C.verts := (Finset.mem_filter.mp (hc0_eq ▸ Finset.mem_singleton_self c0)).1
      obtain ⟨c1, hc1C, hc1_ne⟩ : ∃ c1 ∈ C.verts, c1 ≠ c0 := by
        have hsub : C.verts.erase c0 ⊂ C.verts := Finset.erase_ssubset hc0C
        have hpos : 0 < (C.verts.erase c0).card := by rw [Finset.card_erase_of_mem hc0C, C.card_verts]; omega
        obtain ⟨c1, hc1⟩ := Finset.card_pos.mp hpos
        exact ⟨c1, (Finset.mem_erase.mp hc1).2, (Finset.mem_erase.mp hc1).1⟩
      have hconn_c0 := hTwo.2 c0
      have hx_e : x ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hxR).2 (h ▸ hc0C), Finset.mem_univ _⟩
      have hc1_e : c1 ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨hc1_ne, Finset.mem_univ _⟩
      obtain ⟨w, hw⟩ := hconn_c0.2 x hx_e c1 hc1_e
      have hK_closed : ∀ v ∈ K, ∀ z : W, z ≠ c0 → H.Adj v z → z ∈ K := fun v hv z hzc0 hvz => by
        by_cases hzC : z ∈ C.verts
        · have hzNC : z ∈ NC := Finset.mem_filter.mpr ⟨hzC, v, hv, hvz⟩
          rw [hc0_eq, Finset.mem_singleton] at hzNC
          exact absurd hzNC hzc0
        · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzC⟩,
            rIn_trans H R (Finset.mem_filter.mp hv).2 (rIn_step H R (Finset.mem_filter.mp hv).1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzC⟩) hvz)⟩
      have hc1_in_K : c1 ∈ K := by
        have hwalk : ∀ {s t : W} (q : H.Walk s t), s ∈ K → (∀ y ∈ q.support, y ∈ Finset.univ.erase c0) → t ∈ K := by
          intro s t q
          induction q with
          | nil => intro hs _; exact hs
          | @cons s1 s2 _ hadj rest ih =>
            intro hs hsup
            have hs2_ne : s2 ≠ c0 := (Finset.mem_erase.mp (hsup s2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest)))).1
            exact ih (hK_closed s1 hs s2 hs2_ne hadj) (fun y hy => hsup y (List.mem_cons_of_mem _ hy))
        exact hwalk w hxK hw
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc1_in_K).1).2 hc1C
    obtain ⟨c1, hc1NC, c2, hc2NC, hc12⟩ := Finset.one_lt_card.mp hNC2
    obtain ⟨a1, ha1K, ha1c1⟩ := (Finset.mem_filter.mp hc1NC).2
    obtain ⟨a2, ha2K, ha2c2⟩ := (Finset.mem_filter.mp hc2NC).2
    have h_pair : ∃ (u1 u2 : W) (d1 d2 : W), u1 ∈ K ∧ u2 ∈ K ∧ u1 ≠ u2 ∧
        d1 ∈ C.verts ∧ d2 ∈ C.verts ∧ d1 ≠ d2 ∧ H.Adj u1 d1 ∧ H.Adj u2 d2 := by
      by_cases ha12 : a1 ≠ a2
      · exact ⟨a1, a2, c1, c2, ha1K, ha2K, ha12, (Finset.mem_filter.mp hc1NC).1, (Finset.mem_filter.mp hc2NC).1, hc12, ha1c1, ha2c2⟩
      · obtain ⟨b1, hb1A, b2, hb2A, hb12⟩ := Finset.one_lt_card.mp hA2
        have hb : ∃ b ∈ A, b ≠ a1 := by
          by_cases h1 : b1 = a1; exact ⟨b2, hb2A, fun h => hb12 (h.trans h1.symm).symm⟩; exact ⟨b1, hb1A, h1⟩
        obtain ⟨b, hbA, hba1⟩ := hb
        obtain ⟨d, hdC, hbd⟩ := (Finset.mem_filter.mp hbA).2
        have hbK : b ∈ K := (Finset.mem_filter.mp hbA).1
        by_cases hdc1 : d ≠ c1
        · exact ⟨b, a1, d, c1, hbK, ha1K, hba1, hdC, (Finset.mem_filter.mp hc1NC).1, hdc1, hbd, ha1c1⟩
        · have hdc1_eq : d = c1 := not_not.mp hdc1
          have hdc2 : d ≠ c2 := fun h => hc12 (hdc1_eq.symm.trans h)
          exact ⟨b, a2, d, c2, hbK, ha2K, fun h => hba1 (h.trans (not_not.mp ha12).symm),
            hdC, (Finset.mem_filter.mp hc2NC).1, hdc2, hbd, ha2c2⟩
    obtain ⟨u1, u2, d1, d2, hu1K, hu2K, hu12, hd1C, hd2C, hd12, hu1d1, hu2d2⟩ := h_pair
    obtain ⟨i1, hi1⟩ := C.mem_verts.mp hd1C
    obtain ⟨i2, hi2⟩ := C.mem_verts.mp hd2C
    have hij : i1 ≠ i2 := fun h => hd12 (hi1.symm.trans (congrArg C.f h |>.trans hi2))
    have hK_walk : ∀ {a b : W} (w : H.Walk a b), a ∈ K → (∀ y ∈ w.support, y ∈ R) →
        ∀ y ∈ w.support, y ∈ K := by
      intro a b w ha hw
      induction w with
      | nil => intro y hy; simp only [Walk.support_nil, List.mem_singleton] at hy; exact hy ▸ ha
      | @cons s1 s2 _ hadj rest ih =>
        intro y hy
        simp only [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hyr
        · exact ha
        · have hs2R : s2 ∈ R := hw s2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
          have hs2K : s2 ∈ K := Finset.mem_filter.mpr ⟨hs2R, rIn_trans H R (Finset.mem_filter.mp ha).2 (rIn_step H R (Finset.mem_filter.mp ha).1 hs2R hadj)⟩
          exact ih hs2K (fun z hz => hw z (List.mem_cons_of_mem _ hz)) y hyr
    have hreach : ReachIn H K u1 u2 := by
      have h1 : ReachIn H K x u1 := by
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hu1K).2
        exact ⟨w, hK_walk w hxK hw⟩
      have h2 : ReachIn H K x u2 := by
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hu2K).2
        exact ⟨w, hK_walk w hxK hw⟩
      exact rIn_trans H K (rIn_symm H K h1) h2
    obtain ⟨w, hw⟩ := hreach
    let q := w.toPath
    have hq_sub : ∀ y ∈ q.1.support, y ∈ K := fun y hy => hw y (Walk.support_toPath_subset_support _ hy)
    have hq_len : 1 ≤ q.1.length := by
      by_cases h0 : q.1.length = 0
      · exact absurd (Walk.eq_of_length_eq_zero h0) hu12
      · omega
    let P : PathVec H q.1.length :=
      { f := fun t => q.1.getVert t.1
        inj := fun a b hab => by
          have hnd : q.1.support.Nodup := q.2.support_nodup
          have ha : a.1 < q.1.support.length := by rw [Walk.length_support]; exact a.2
          have hb : b.1 < q.1.support.length := by rw [Walk.length_support]; exact b.2
          have hga := (Walk.getVert_eq_support_getElem q.1 (Nat.le_of_lt_succ a.2)).symm
          have hgb := (Walk.getVert_eq_support_getElem q.1 (Nat.le_of_lt_succ b.2)).symm
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hga.trans (hab.trans hgb.symm)))
        adj := fun t => Walk.adj_getVert_succ q.1 t.2 }
    have hPout : ∀ t, P.f t ∉ C.verts := fun t =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hq_sub _ (Walk.getVert_mem_support q.1 t.1))).1).2
    have hP0 : P.f 0 = u1 := Walk.getVert_zero q.1
    have hPlast : P.f (Fin.last q.1.length) = u2 := Walk.getVert_length q.1
    have hdist := longest_cycle_path_dist_ge C hmax P hPout i1 i2 hij
      (by rw [hP0, hi1]; exact hu1d1) (by rw [hPlast, hi2]; exact hu2d2)
    have h2c := two_mul_cycDist_le i1.2 i2.2
    omega
  · push Not at hadjR
    have hRdeg2 : ∀ x ∈ R, (H.neighborFinset x).card ≤ 2 := fun x hxR => by
      have hxC : x ∉ C.verts := (Finset.mem_sdiff.mp hxR).2
      have hsub : H.neighborFinset x ⊆ C.verts := fun y hy => by
        by_contra hyC
        exact hadjR x hxR y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyC⟩) ((H.mem_neighborFinset x y).mp hy)
      by_contra h3
      have h3' : 3 ≤ (H.neighborFinset x).card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset x).card)
      obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ H.neighborFinset x, c ≠ a ∧ c ≠ b := by
        have hpos : 0 < ((H.neighborFinset x).erase a |>.erase b).card := by
          have := Finset.card_erase_of_mem ha
          have hb' : b ∈ (H.neighborFinset x).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
          have := Finset.card_erase_of_mem hb'
          omega
        obtain ⟨c, hc'⟩ := Finset.card_pos.mp hpos
        exact ⟨c, (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1, (Finset.mem_erase.mp hc').1⟩
      obtain ⟨ia, hia⟩ := C.mem_verts.mp (hsub ha)
      obtain ⟨ib, hib⟩ := C.mem_verts.mp (hsub hb)
      obtain ⟨ic, hic⟩ := C.mem_verts.mp (hsub hc)
      have hiab : ia ≠ ib := fun h => hab (hia.symm.trans (congrArg C.f h |>.trans hib))
      have hiac : ia ≠ ic := fun h => hca.symm (hia.symm.trans (congrArg C.f h |>.trans hic))
      have hibc : ib ≠ ic := fun h => hcb.symm (hib.symm.trans (congrArg C.f h |>.trans hic))
      have dab := longest_cycle_same_out_dist_ge2 C hmax hxC hiab ((H.mem_neighborFinset x a).mp ha |> fun h => hia ▸ h) ((H.mem_neighborFinset x b).mp hb |> fun h => hib ▸ h)
      have dac := longest_cycle_same_out_dist_ge2 C hmax hxC hiac ((H.mem_neighborFinset x a).mp ha |> fun h => hia ▸ h) ((H.mem_neighborFinset x c).mp hc |> fun h => hic ▸ h)
      have dbc := longest_cycle_same_out_dist_ge2 C hmax hxC hibc ((H.mem_neighborFinset x b).mp hb |> fun h => hib ▸ h) ((H.mem_neighborFinset x c).mp hc |> fun h => hic ▸ h)
      have hℓ_cases : ℓ = 3 ∨ ℓ = 4 ∨ ℓ = 5 := by omega
      rcases hℓ_cases with h3l | h4l | h5l
      · subst h3l; have := ia.2; have := ib.2; have := ic.2; unfold cycDistU at dab dac dbc; omega
      · subst h4l; have := ia.2; have := ib.2; have := ic.2; unfold cycDistU at dab dac dbc; omega
      · subst h5l; have := ia.2; have := ib.2; have := ic.2; unfold cycDistU at dab dac dbc; omega
    obtain ⟨x1, hx1R, x2, hx2R, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have hne : x1 ≠ u0 ∨ x2 ≠ u0 := by by_cases h1 : x1 = u0; exact Or.inr (fun h2 => hx12 (h1.trans h2.symm)); exact Or.inl h1
    rcases hne with hx1u | hx2u
    · have := hrest x1 hx1u; have := hRdeg2 x1 hx1R; rw [H.card_neighborFinset_eq_degree] at this; omega
    · have := hrest x2 hx2u; have := hRdeg2 x2 hx2R; rw [H.card_neighborFinset_eq_degree] at this; omega

private lemma m0_1_n12_twin_k4
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (PH : PathVec (G.induce (C1' : Set V)) k)
    (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k)
    (hk4eq : k = 4) : IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  let P4 : PathVec G 4 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hxy)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP4cov : ∀ i : Fin 5, P4.f i ∈ C1' := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hP4surj : ∀ w ∈ Set.range PH.f, ∃ i : Fin 5, P4.f i = w.1 := fun w ⟨t, ht⟩ =>
    ⟨⟨t.1, by omega⟩, by dsimp [P4]; exact congrArg Subtype.val ht⟩
  have hnf4 : k + 1 ≠ Fintype.card (C1' : Set V) := by rw [hH'card]; omega
  obtain ⟨_, hsum4⟩ := max_path_deg_sum_le H' hH'conn PH hmaxH hnf4
  have hd0 : H'.degree (PH.f 0) = 2 := by have := hH'deg2 (PH.f 0); have := hH'deg2 (PH.f (Fin.last k)); omega
  have hd4 : H'.degree (PH.f (Fin.last k)) = 2 := by have := hH'deg2 (PH.f 0); have := hH'deg2 (PH.f (Fin.last k)); omega
  have h0cd : P4.f 0 = c ∨ P4.f 0 = d := by
    by_contra hnot; push Not at hnot
    have h3 := hmin_C1' (PH.f 0).1 (PH.f 0).2 hnot.1 hnot.2
    rw [← hH'deg] at h3; omega
  have h_not_out : ∀ w : (C1' : Set V), w ∉ Set.range PH.f →
      ¬ H'.Adj (PH.f 0) w ∧ ¬ H'.Adj (PH.f (Fin.last k)) w := fun w hw =>
    ⟨fun h => max_path_not_adj_outside_start PH hmaxH hw h,
     fun h => max_path_not_adj_outside_end PH hmaxH hw h⟩
  have hp01 : G.Adj (P4.f 0) (P4.f 1) := P4.adj 0
  have hp12 : G.Adj (P4.f 1) (P4.f 2) := P4.adj 1
  have hp23 : G.Adj (P4.f 2) (P4.f 3) := P4.adj 2
  have hp34 : G.Adj (P4.f 3) (P4.f 4) := P4.adj 3
  have hP4_last : (PH.f (Fin.last k)).1 = P4.f 4 := by
    dsimp [P4]; exact congrArg (fun t => (PH.f t).1) (Fin.ext (by simp [Fin.last, hk4eq]))
  have h04_not : ¬ G.Adj (P4.f 0) (P4.f 4) := fun h => by
    -- If P4.f 0 ~ P4.f 4 (5-cycle), w outside must hit it since H' connected!
    have hexw : ∃ w : (C1' : Set V), w ∉ Set.range PH.f ∧ (H'.Adj (PH.f 1) w ∨ H'.Adj (PH.f 2) w ∨ H'.Adj (PH.f 3) w) := by
      by_contra hno; push Not at hno
      have hS_ne : (Finset.univ \ Finset.univ.image PH.f).Nonempty := by
        have hc : (Finset.univ.image PH.f).card = 5 := by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Fintype.card_fin]; omega
        exact Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc]; omega)
      obtain ⟨w₀, hw₀⟩ := hS_ne
      have hw₀_out : w₀ ∉ Set.range PH.f := fun ⟨t, ht⟩ => (Finset.mem_sdiff.mp hw₀).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
      obtain ⟨q⟩ := hH'conn w₀ (PH.f 0)
      have hhit : ∀ {s t : (C1' : Set V)} (p : H'.Walk s t), s ∉ Set.range PH.f → t ∈ Set.range PH.f → False := by
        intro s t p
        induction p with
        | nil => intro hs ht; exact hs ht
        | @cons s1 s2 _ hadj rest ih =>
          intro hs ht
          by_cases hs2 : s2 ∈ Set.range PH.f
          · obtain ⟨j, hj⟩ := hs2
            have hno_s1 := h_not_out s1 hs
            have hj0 : j.1 ≠ 0 := fun h0 => hno_s1.1 (by rw [← hj, show j = 0 from Fin.ext h0] at hadj; exact hadj.symm)
            have hj4 : j.1 ≠ 4 := fun h4 => hno_s1.2 (by rw [← hj, show j = Fin.last k from Fin.ext (by simp [Fin.last]; omega)] at hadj; exact hadj.symm)
            have hjor : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by have := j.2; omega
            rcases hjor with h1 | h2 | h3
            · exact (hno s1 hs).1 (by rw [← hj, show j = 1 from Fin.ext (by simp [hk4eq]; omega)] at hadj; exact hadj.symm)
            · exact (hno s1 hs).2.1 (by rw [← hj, show j = 2 from Fin.ext (by simp [hk4eq]; omega)] at hadj; exact hadj.symm)
            · exact (hno s1 hs).2.2 (by rw [← hj, show j = 3 from Fin.ext (by simp [hk4eq]; omega)] at hadj; exact hadj.symm)
          · exact ih hs2 ht
      exact hhit q hw₀_out ⟨0, rfl⟩
    obtain ⟨w, hw_out, hwadj⟩ := hexw
    have h0eq : (PH.f 0).1 = P4.f 0 := rfl
    -- If 5-cycle + w adjacent to PH.f j, we get a 6-vertex path!
    have hp04 : H'.Adj (PH.f 0) (PH.f ⟨4, by omega⟩) := h
    rcases hwadj with hw1 | hw2 | hw3
    · let g : Fin 6 → (C1' : Set V) := ![w, PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩, PH.f ⟨4, by omega⟩, PH.f 0]
      have hginj : Function.Injective g := fun x y hxy => by
        fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
          first | rfl | exact absurd hxy.symm (fun h => hw_out ⟨_, h⟩) | exact absurd hxy (fun h => hw_out ⟨_, h⟩) |
            (have := congrArg Fin.val (PH.inj hxy); dsimp at this; omega)
      have hgadj : ∀ t : Fin 5, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
        fin_cases t
        · dsimp [g]; rw [show (⟨1, by omega⟩ : Fin (k + 1)) = 1 from Fin.ext (by simp [hk4eq])]; exact hw1.symm
        · exact PH.adj ⟨1, by omega⟩
        · exact PH.adj ⟨2, by omega⟩
        · exact PH.adj ⟨3, by omega⟩
        · exact hp04.symm
      exact absurd (hmaxH 5 ⟨g, hginj, hgadj⟩) (by omega)
    · let g : Fin 6 → (C1' : Set V) := ![w, PH.f ⟨2, by omega⟩, PH.f ⟨1, by omega⟩, PH.f 0, PH.f ⟨4, by omega⟩, PH.f ⟨3, by omega⟩]
      have hginj : Function.Injective g := fun x y hxy => by
        fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
          first | rfl | exact absurd hxy.symm (fun h => hw_out ⟨_, h⟩) | exact absurd hxy (fun h => hw_out ⟨_, h⟩) |
            (have := congrArg Fin.val (PH.inj hxy); dsimp at this; omega)
      have hgadj : ∀ t : Fin 5, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
        fin_cases t
        · dsimp [g]; rw [show (⟨2, by omega⟩ : Fin (k + 1)) = 2 from Fin.ext (by simp [hk4eq])]; exact hw2.symm
        · exact (PH.adj ⟨1, by omega⟩).symm
        · exact (PH.adj ⟨0, by omega⟩).symm
        · exact hp04
        · exact (PH.adj ⟨3, by omega⟩).symm
      exact absurd (hmaxH 5 ⟨g, hginj, hgadj⟩) (by omega)
    · let g : Fin 6 → (C1' : Set V) := ![w, PH.f ⟨3, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨1, by omega⟩, PH.f 0, PH.f ⟨4, by omega⟩]
      have hginj : Function.Injective g := fun x y hxy => by
        fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
          first | rfl | exact absurd hxy.symm (fun h => hw_out ⟨_, h⟩) | exact absurd hxy (fun h => hw_out ⟨_, h⟩) |
            (have := congrArg Fin.val (PH.inj hxy); dsimp at this; omega)
      have hgadj : ∀ t : Fin 5, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
        fin_cases t
        · dsimp [g]; rw [show (⟨3, by omega⟩ : Fin (k + 1)) = 3 from Fin.ext (by simp [hk4eq])]; exact hw3.symm
        · exact (PH.adj ⟨2, by omega⟩).symm
        · exact (PH.adj ⟨1, by omega⟩).symm
        · exact (PH.adj ⟨0, by omega⟩).symm
        · exact hp04
      exact absurd (hmaxH 5 ⟨g, hginj, hgadj⟩) (by omega)
  -- Every w ∉ range PH.f has H'.degree w ≥ 2, and |C1' \ range PH.f| = 3 (only 2 other vertices outside PH.f).
  --Wait: if w1 hits w2, w3 and none of P4, then H'.Adj w1 w2, H'.Adj w1 w3 ⇒ w1..w3 has deg 2 if only each other!
  --Since each w ≠ P4.f 0, P4.f 4, at most one of outside can be c or d? No, P4.f 0 ∈ {c,d} and P4.f 4 ∈ {c,d} (deg(P4 4)=2)!
  have h4cd : P4.f 4 = c ∨ P4.f 4 = d := by
    by_contra hnot; push Not at hnot
    have h3 := hmin_C1' (PH.f (Fin.last k)).1 (PH.f (Fin.last k)).2 (hP4_last ▸ hnot.1) (hP4_last ▸ hnot.2)
    rw [← hH'deg] at h3; omega
  have h_out_deg3 : ∀ w : (C1' : Set V), w ∉ Set.range PH.f → 3 ≤ H'.degree w := fun w hw => by
    rw [hH'deg]
    have hne0 : w.1 ≠ P4.f 0 := fun h => hw ⟨0, Subtype.ext h.symm⟩
    have hne4 : w.1 ≠ P4.f 4 := fun h => hw ⟨⟨4, by omega⟩, Subtype.ext h.symm⟩
    have hnec : w.1 ≠ c := fun h => by
      rcases h0cd with h0c | h0d
      · exact hne0 (h.trans h0c.symm)
      · rcases h4cd with h4c | h4d
        · exact hne4 (h.trans h4c.symm)
        · have : P4.f 0 = P4.f 4 := h0d.trans h4d.symm
          have := congrArg Fin.val (P4.inj this); simp at this
    have hned : w.1 ≠ d := fun h => by
      rcases h0cd with h0c | h0d
      · rcases h4cd with h4c | h4d
        · have : P4.f 0 = P4.f 4 := h0c.trans h4c.symm
          have := congrArg Fin.val (P4.inj this); simp at this
        · exact hne4 (h.trans h4d.symm)
      · exact hne0 (h.trans h0d.symm)
    exact hmin_C1' w.1 w.2 hnec hned
  have h_out_hit123 : ∀ v ∈ C1',
      v = P4.f 0 ∨ v = P4.f 1 ∨ v = P4.f 2 ∨ v = P4.f 3 ∨
      G.Adj v (P4.f 0) ∨ G.Adj v (P4.f 1) ∨ G.Adj v (P4.f 2) ∨ G.Adj v (P4.f 3) := fun v hv => by
    by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
    · obtain ⟨t, rfl⟩ := hP4surj ⟨v, hv⟩ hv_in
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp34.symm))))))
    · have hw3 := h_out_deg3 ⟨v, hv⟩ hv_in
      have hno := h_not_out ⟨v, hv⟩ hv_in
      by_contra hnot
      have hsub_out : H'.neighborFinset ⟨v, hv⟩ ⊆ (Finset.univ \ Finset.univ.image PH.f).erase ⟨v, hv⟩ := fun y hy => by
        have hvy : H'.Adj ⟨v, hv⟩ y := (H'.mem_neighborFinset _ _).mp hy
        refine Finset.mem_erase.mpr ⟨hvy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyimg => ?_⟩⟩
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyimg
        have hno0 := hno.1; have hno4 := hno.2
        have ht0 : t.1 ≠ 0 := fun h0 => hno0 ((Fin.ext h0 : t = 0) ▸ hvy.symm)
        have ht4 : t.1 ≠ 4 := fun h4 => hno4 ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hvy.symm)
        have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 := by have := t.2; omega
        rcases htor with h1 | h2 | h3
        · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change G.Adj v (PH.f ⟨1, by omega⟩).1; rw [← show t = ⟨1, by omega⟩ from Fin.ext h1]; exact hvy)))))))
        · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by change G.Adj v (PH.f ⟨2, by omega⟩).1; rw [← show t = ⟨2, by omega⟩ from Fin.ext h2]; exact hvy))))))))
        · exact hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by change G.Adj v (PH.f ⟨3, by omega⟩).1; rw [← show t = ⟨3, by omega⟩ from Fin.ext h3]; exact hvy))))))))
      have hc_img : (Finset.univ.image PH.f).card = 5 := by
        rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Fintype.card_fin]; omega
      have hc_sdiff : (Finset.univ \ Finset.univ.image PH.f).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc_img]
      have hv_sdiff : (⟨v, hv⟩ : (C1' : Set V)) ∈ Finset.univ \ Finset.univ.image PH.f :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
      have hc := Finset.card_le_card hsub_out
      rw [Finset.card_erase_of_mem hv_sdiff, hc_sdiff, H'.card_neighborFinset_eq_degree] at hc
      omega
  exact h_conn4 (P4.f 0) (P4.f 1) (P4.f 2) (P4.f 3) (hP4cov 0) (hP4cov 1) (hP4cov 2) (hP4cov 3)
    (h0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
    (h_conn_path4 _ _ _ _ hp01 hp12 hp23) h_out_hit123


set_option maxHeartbeats 600000 in
private lemma m0_1_n12_twin_k5
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (PH : PathVec (G.induce (C1' : Set V)) k)
    (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k)
    (hk5eq : k = 5) : IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  -- k = 5: P5 = [0..5], 2 vertices outside
  let P5 : PathVec G 5 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hxy)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP5cov : ∀ i : Fin 6, P5.f i ∈ C1' := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hp01 : G.Adj (P5.f 0) (P5.f 1) := P5.adj 0
  have hp12 : G.Adj (P5.f 1) (P5.f 2) := P5.adj 1
  have hp23 : G.Adj (P5.f 2) (P5.f 3) := P5.adj 2
  have hp34 : G.Adj (P5.f 3) (P5.f 4) := P5.adj 3
  have hp45 : G.Adj (P5.f 4) (P5.f 5) := P5.adj 4
  let R5 := Finset.univ \ Finset.univ.image PH.f
  have hR5card : R5.card = 2 := by
    have hc : (Finset.univ.image PH.f).card = 6 := by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Fintype.card_fin]; omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc]
  obtain ⟨w1, w2, hw12, hwR5⟩ := Finset.card_eq_two.mp hR5card
  have hw1_out : w1 ∉ Set.range PH.f := fun ⟨t, ht⟩ => by
    have hmem : w1 ∈ R5 := hwR5 ▸ Finset.mem_insert_self w1 {w2}
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
  have hw2_out : w2 ∉ Set.range PH.f := fun ⟨t, ht⟩ => by
    have hmem : w2 ∈ R5 := hwR5 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2)
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
  have hR5_hit1234 : ∀ w : (C1' : Set V), w ∉ Set.range PH.f →
      H'.Adj w (PH.f ⟨1, by omega⟩) ∨ H'.Adj w (PH.f ⟨2, by omega⟩) ∨
      H'.Adj w (PH.f ⟨3, by omega⟩) ∨ H'.Adj w (PH.f ⟨4, by omega⟩) := fun w hw => by
    by_contra hnot; push Not at hnot
    have hsubw : H'.neighborFinset w ⊆ R5.erase w := fun y hy => by
      have hwy : H'.Adj w y := (H'.mem_neighborFinset w y).mp hy
      refine Finset.mem_erase.mpr ⟨hwy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyimg => ?_⟩⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyimg
      have ht0 : t.1 ≠ 0 := fun h0 => max_path_not_adj_outside_start PH hmaxH hw ((Fin.ext h0 : t = 0) ▸ hwy.symm)
      have ht5 : t.1 ≠ 5 := fun h5 => max_path_not_adj_outside_end PH hmaxH hw ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hwy.symm)
      have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 := by have := t.2; omega
      rcases htor with h1 | h2 | h3 | h4
      · exact hnot.1 (by rw [← show t = ⟨1, by omega⟩ from Fin.ext h1]; exact hwy)
      · exact hnot.2.1 (by rw [← show t = ⟨2, by omega⟩ from Fin.ext h2]; exact hwy)
      · exact hnot.2.2.1 (by rw [← show t = ⟨3, by omega⟩ from Fin.ext h3]; exact hwy)
      · exact hnot.2.2.2 (by rw [← show t = ⟨4, by omega⟩ from Fin.ext h4]; exact hwy)
    have hw_in : w ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hw ⟨t, ht⟩⟩
    have hc := Finset.card_le_card hsubw
    rw [Finset.card_erase_of_mem hw_in, hR5card, H'.card_neighborFinset_eq_degree] at hc
    have := hH'deg2 w; omega
  have h_dom_1234 : ∀ v ∈ C1', v = P5.f 1 ∨ v = P5.f 2 ∨ v = P5.f 3 ∨ v = P5.f 4 ∨
      G.Adj v (P5.f 1) ∨ G.Adj v (P5.f 2) ∨ G.Adj v (P5.f 3) ∨ G.Adj v (P5.f 4) := fun v hv => by
    by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
    · obtain ⟨t, ht⟩ := hv_in
      have ht_val : (⟨v, hv⟩ : (C1' : Set V)).1 = P5.f ⟨t.1, by omega⟩ := by
        dsimp [P5]; exact congrArg Subtype.val ht.symm
      have hv_eq : v = P5.f ⟨t.1, by omega⟩ := ht_val
      rw [hv_eq]
      have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
      rcases htor with h0 | h1 | h2 | h3 | h4 | h5
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 0 from Fin.ext h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp01))))
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; exact Or.inl rfl
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; exact Or.inr (Or.inl rfl)
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [show (⟨t.1, by omega⟩ : Fin 6) = 5 from Fin.ext h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp45.symm))))))
    · rcases hR5_hit1234 ⟨v, hv⟩ hv_in with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4))))))
  by_cases hcd_mid : (c ∈ ({P5.f 1, P5.f 2, P5.f 3, P5.f 4} : Finset V) ∨
      d ∈ ({P5.f 1, P5.f 2, P5.f 3, P5.f 4} : Finset V))
  · exact h_conn4 (P5.f 1) (P5.f 2) (P5.f 3) (P5.f 4) (hP5cov 1) (hP5cov 2) (hP5cov 3) (hP5cov 4)
      hcd_mid (h_conn_path4 _ _ _ _ hp12 hp23 hp34) h_dom_1234
  · push Not at hcd_mid
    have hR5_hit_of_not_adj_w : ∀ wa wb : (C1' : Set V), wa ∉ Set.range PH.f → wb ∉ Set.range PH.f →
        wa ≠ wb → ¬ H'.Adj wa wb →
        (H'.Adj wa (PH.f ⟨1, by omega⟩) ∧ H'.Adj wa (PH.f ⟨3, by omega⟩)) ∨
        (H'.Adj wa (PH.f ⟨1, by omega⟩) ∧ H'.Adj wa (PH.f ⟨4, by omega⟩)) ∨
        (H'.Adj wa (PH.f ⟨2, by omega⟩) ∧ H'.Adj wa (PH.f ⟨4, by omega⟩)) := by
      intro wa wb hwa hwb hne hno_edge
      have hwa_sub : H'.neighborFinset wa ⊆ {PH.f ⟨1, by omega⟩, PH.f ⟨2, by omega⟩, PH.f ⟨3, by omega⟩, PH.f ⟨4, by omega⟩} := by
        intro y hy
        have hwy : H'.Adj wa y := (H'.mem_neighborFinset wa y).mp hy
        have hy_in : y ∈ Set.range PH.f := by
          by_contra hy_out
          have hmem : y ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_out ⟨t, ht⟩⟩
          have hwa_mem : wa ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ wa, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hwa ⟨t, ht⟩⟩
          have hwb_mem : wb ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ wb, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hwb ⟨t, ht⟩⟩
          rw [hwR5] at hmem hwa_mem hwb_mem
          rcases Finset.mem_insert.mp hwa_mem with rfl | hwa2 <;>
            rcases Finset.mem_insert.mp hwb_mem with hwb1 | hwb2
          · exact absurd hwb1 hne.symm
          · have hwb_eq := Finset.mem_singleton.mp hwb2
            rcases Finset.mem_insert.mp hmem with rfl | hy2
            · exact H'.loopless.irrefl _ hwy
            · rw [Finset.mem_singleton.mp hy2, ← hwb_eq] at hwy; exact hno_edge hwy
          · have hwa_eq := Finset.mem_singleton.mp hwa2
            rcases Finset.mem_insert.mp hmem with hy1 | hy2
            · rw [hy1, ← hwb1] at hwy; exact hno_edge hwy
            · rw [Finset.mem_singleton.mp hy2, ← hwa_eq] at hwy; exact H'.loopless.irrefl _ hwy
          · exact absurd ((Finset.mem_singleton.mp hwa2).trans (Finset.mem_singleton.mp hwb2).symm) hne
        obtain ⟨t, rfl⟩ := hy_in
        have ht0 : t.1 ≠ 0 := fun h0 => max_path_not_adj_outside_start PH hmaxH hwa ((Fin.ext h0 : t = 0) ▸ hwy.symm)
        have ht5 : t.1 ≠ 5 := fun h5 => max_path_not_adj_outside_end PH hmaxH hwa ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hwy.symm)
        have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 := by have := t.2; omega
        rcases htor with h1 | h2 | h3 | h4
        · rw [show t = ⟨1, by omega⟩ from Fin.ext h1]; simp
        · rw [show t = ⟨2, by omega⟩ from Fin.ext h2]; simp
        · rw [show t = ⟨3, by omega⟩ from Fin.ext h3]; simp
        · rw [show t = ⟨4, by omega⟩ from Fin.ext h4]; simp
      have h12_not : ¬ (H'.Adj wa (PH.f ⟨1, by omega⟩) ∧ H'.Adj wa (PH.f ⟨2, by omega⟩)) := fun ⟨h1, h2⟩ =>
        max_path_no_consec_adj PH hmaxH hwa ⟨1, by omega⟩ h1 h2
      have h23_not : ¬ (H'.Adj wa (PH.f ⟨2, by omega⟩) ∧ H'.Adj wa (PH.f ⟨3, by omega⟩)) := fun ⟨h2, h3⟩ =>
        max_path_no_consec_adj PH hmaxH hwa ⟨2, by omega⟩ h2 h3
      have h34_not : ¬ (H'.Adj wa (PH.f ⟨3, by omega⟩) ∧ H'.Adj wa (PH.f ⟨4, by omega⟩)) := fun ⟨h3, h4⟩ =>
        max_path_no_consec_adj PH hmaxH hwa ⟨3, by omega⟩ h3 h4
      have hdwa := hH'deg2 wa
      rw [← H'.card_neighborFinset_eq_degree] at hdwa
      by_cases h1 : H'.Adj wa (PH.f ⟨1, by omega⟩)
      · by_cases h3 : H'.Adj wa (PH.f ⟨3, by omega⟩)
        · exact Or.inl ⟨h1, h3⟩
        · by_cases h4 : H'.Adj wa (PH.f ⟨4, by omega⟩)
          · exact Or.inr (Or.inl ⟨h1, h4⟩)
          · exfalso
            have hsub1 : H'.neighborFinset wa ⊆ {PH.f ⟨1, by omega⟩} := fun y hy => by
              have hy' := hwa_sub hy
              have hwy := (H'.mem_neighborFinset wa y).mp hy
              rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd ⟨h1, hwy⟩ h12_not
              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy h3
              rw [Finset.mem_singleton.mp hy3] at hwy; exact absurd hwy h4
            have hc := (Finset.card_le_card hsub1).trans (by simp : ({PH.f ⟨1, by omega⟩} : Finset _).card ≤ 1)
            omega
      · by_cases h2 : H'.Adj wa (PH.f ⟨2, by omega⟩)
        · by_cases h4 : H'.Adj wa (PH.f ⟨4, by omega⟩)
          · exact Or.inr (Or.inr ⟨h2, h4⟩)
          · exfalso
            have hsub1 : H'.neighborFinset wa ⊆ {PH.f ⟨2, by omega⟩} := fun y hy => by
              have hy' := hwa_sub hy
              have hwy := (H'.mem_neighborFinset wa y).mp hy
              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy h1
              rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd ⟨h2, hwy⟩ h23_not
              rw [Finset.mem_singleton.mp hy3] at hwy; exact absurd hwy h4
            have hc := (Finset.card_le_card hsub1).trans (by simp : ({PH.f ⟨2, by omega⟩} : Finset _).card ≤ 1)
            omega
        · exfalso
          have hsub1 : H'.neighborFinset wa ⊆ {PH.f ⟨3, by omega⟩} := fun y hy => by
            have hy' := hwa_sub hy
            have hwy := (H'.mem_neighborFinset wa y).mp hy
            rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy h1
            rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy h2
            rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
            rw [Finset.mem_singleton.mp hy3] at hwy
            have : H'.Adj wa (PH.f ⟨3, by omega⟩) := by
              -- if not 1,2 and not 3&4, neighborFinset ⊆ {3, 4} without 3&4 gives ≤ 1
              exact False.elim (by
                have hsub34 : H'.neighborFinset wa ⊆ {PH.f ⟨3, by omega⟩, PH.f ⟨4, by omega⟩} := fun z hz => by
                  have hz' := hwa_sub hz; have hwz := (H'.mem_neighborFinset wa z).mp hz
                  rcases Finset.mem_insert.mp hz' with rfl | hz1; exact absurd hwz h1
                  rcases Finset.mem_insert.mp hz1 with rfl | hz2; exact absurd hwz h2
                  rcases Finset.mem_insert.mp hz2 with rfl | hz3; simp
                  rw [Finset.mem_singleton.mp hz3]; simp
                have : H'.Adj wa (PH.f ⟨3, by omega⟩) := by
                  by_contra hno3
                  have hsub4 : H'.neighborFinset wa ⊆ {PH.f ⟨4, by omega⟩} := fun z hz => by
                    have hz' := hsub34 hz; have hwz := (H'.mem_neighborFinset wa z).mp hz
                    rcases Finset.mem_insert.mp hz' with rfl | hz4; exact absurd hwz hno3; exact hz4
                  have hc := (Finset.card_le_card hsub4).trans (by simp : ({PH.f ⟨4, by omega⟩} : Finset _).card ≤ 1)
                  omega
                exact h34_not ⟨this, hwy⟩)
            exact absurd this (fun h3' => by
              -- actually handled inside False.elim above!
              exact absurd this (fun _ => h34_not ⟨h3', hwy⟩))
          have hc := (Finset.card_le_card hsub1).trans (by simp : ({PH.f ⟨3, by omega⟩} : Finset _).card ≤ 1)
          omega
    have h_close_0cd : ∀ (Q : PathVec G 5) (QP : PathVec H' 5),
        (∀ i : Fin 6, Q.f i = (QP.f i).1) →
        (∀ w : (C1' : Set V), w ∉ Set.range QP.f → ¬ H'.Adj (QP.f 0) w ∧ ¬ H'.Adj (QP.f 5) w) →
        (Q.f 0 = c ∨ Q.f 0 = d) → IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
      intro Q QP hQQP hQP_no hQ0cd
      have hQcov : ∀ i : Fin 6, Q.f i ∈ C1' := fun i => hQQP i ▸ (QP.f i).2
      have hq01 : G.Adj (Q.f 0) (Q.f 1) := Q.adj 0
      have hq12 : G.Adj (Q.f 1) (Q.f 2) := Q.adj 1
      have hq23 : G.Adj (Q.f 2) (Q.f 3) := Q.adj 2
      have hq34 : G.Adj (Q.f 3) (Q.f 4) := Q.adj 3
      have hq45 : G.Adj (Q.f 4) (Q.f 5) := Q.adj 4
      have hQ_not_05 : ¬ G.Adj (Q.f 0) (Q.f 5) := fun h05 => by
        have hR5Q_ne : (Finset.univ \ Finset.univ.image QP.f).Nonempty := by
          have hc : (Finset.univ.image QP.f).card = 6 := by rw [Finset.card_image_of_injective _ QP.inj, Finset.card_univ, Fintype.card_fin]
          exact Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc]; omega)
        obtain ⟨w, hw_mem⟩ := hR5Q_ne
        have hw_out : w ∉ Set.range QP.f := fun ⟨t, ht⟩ => (Finset.mem_sdiff.mp hw_mem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
        have hnoQ := hQP_no w hw_out
        have hhit1234 : H'.Adj w (QP.f 1) ∨ H'.Adj w (QP.f 2) ∨ H'.Adj w (QP.f 3) ∨ H'.Adj w (QP.f 4) := by
          by_contra hno; push Not at hno
          have hsub : H'.neighborFinset w ⊆ (Finset.univ \ Finset.univ.image QP.f).erase w := fun y hy => by
            have hwy := (H'.mem_neighborFinset w y).mp hy
            refine Finset.mem_erase.mpr ⟨hwy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyimg => ?_⟩⟩
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hyimg
            fin_cases t
            · exact hnoQ.1 hwy.symm
            · exact hno.1 hwy
            · exact hno.2.1 hwy
            · exact hno.2.2.1 hwy
            · exact hno.2.2.2 hwy
            · exact hnoQ.2 hwy.symm
          have hc := Finset.card_le_card hsub
          have hcR : (Finset.univ \ Finset.univ.image QP.f).card = 2 := by
            have hci : (Finset.univ.image QP.f).card = 6 := by rw [Finset.card_image_of_injective _ QP.inj, Finset.card_univ, Fintype.card_fin]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hci]
          rw [Finset.card_erase_of_mem hw_mem, hcR, H'.card_neighborFinset_eq_degree] at hc
          have := hH'deg2 w; omega
        have hQ05_H : H'.Adj (QP.f 0) (QP.f 5) := by change G.Adj (QP.f 0).1 (QP.f 5).1; rw [← hQQP 0, ← hQQP 5]; exact h05
        have mk7 : ∀ (s : Fin 6 → Fin 6), Function.Injective s →
            (∀ t : Fin 5, H'.Adj (QP.f (s t.castSucc)) (QP.f (s t.succ))) →
            H'.Adj w (QP.f (s 0)) → False := fun s hs_inj hs_adj hws => by
          let g : Fin 7 → (C1' : Set V) := fun i => if h0 : i.1 = 0 then w else QP.f (s ⟨i.1 - 1, by omega⟩)
          have hginj : Function.Injective g := fun x y hxy => by
            dsimp only [g] at hxy
            split_ifs at hxy with hx hy
            · exact Fin.ext (by omega)
            · exact absurd hxy.symm (fun h => hw_out ⟨_, h⟩)
            · exact absurd hxy (fun h => hw_out ⟨_, h⟩)
            · have h := congrArg Fin.val (hs_inj (QP.inj hxy)); dsimp at h; exact Fin.ext (by omega)
          have hgadj : ∀ t : Fin 6, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
            dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
            by_cases ht0 : t.1 = 0
            · rw [dif_pos ht0, dif_neg (by omega)]
              have h1 : s ⟨t.1 + 1 - 1, by omega⟩ = s 0 := congrArg s (Fin.ext (by simp [ht0]))
              rw [h1]; exact hws
            · rw [dif_neg ht0, dif_neg (by omega)]
              have h := hs_adj ⟨t.1 - 1, by omega⟩
              have h1 : s ⟨t.1 + 1 - 1, by omega⟩ = s (Fin.succ ⟨t.1 - 1, by omega⟩) := congrArg s (Fin.ext (by
                have hpos : 1 ≤ t.1 := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero ht0)
                exact (Nat.add_sub_cancel_right t.1 1).trans (Nat.sub_add_cancel hpos).symm))
              rw [h1]; exact h
          have := hmaxH 6 ⟨g, hginj, hgadj⟩; omega
        rcases hhit1234 with hw1 | hw2 | hw3 | hw4
        · exact mk7 ![1, 2, 3, 4, 5, 0] (by decide) (fun t => by fin_cases t <;> first | exact QP.adj 1 | exact QP.adj 2 | exact QP.adj 3 | exact QP.adj 4 | exact hQ05_H.symm) hw1
        · exact mk7 ![2, 3, 4, 5, 0, 1] (by decide) (fun t => by fin_cases t <;> first | exact QP.adj 2 | exact QP.adj 3 | exact QP.adj 4 | exact hQ05_H.symm | exact QP.adj 0) hw2
        · exact mk7 ![3, 4, 5, 0, 1, 2] (by decide) (fun t => by fin_cases t <;> first | exact QP.adj 3 | exact QP.adj 4 | exact hQ05_H.symm | exact QP.adj 0 | exact QP.adj 1) hw3
        · exact mk7 ![4, 5, 0, 1, 2, 3] (by decide) (fun t => by fin_cases t <;> first | exact QP.adj 4 | exact hQ05_H.symm | exact QP.adj 0 | exact QP.adj 1 | exact QP.adj 2) hw4
      -- Thus Q.f 0 hits one of {Q.f 2, Q.f 3, Q.f 4}!
      have hQ0_deg2 : (G.neighborFinset (Q.f 0) ∩ C1').card = 2 := by
        rcases hQ0cd with h0c | h0d
        · rw [show Q.f 0 = (⟨c, hcC⟩ : (C1' : Set V)).1 from h0c, ← hH'deg]; exact hc_eq2
        · rw [show Q.f 0 = (⟨d, hdC⟩ : (C1' : Set V)).1 from h0d, ← hH'deg]; exact hd_eq2
      have hQ0_sub : G.neighborFinset (Q.f 0) ∩ C1' ⊆ {Q.f 1, Q.f 2, Q.f 3, Q.f 4} := fun y hy => by
        have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
        have hyC := (Finset.mem_inter.mp hy).2
        by_cases hy_in : (⟨y, hyC⟩ : (C1' : Set V)) ∈ Set.range QP.f
        · obtain ⟨t, ht⟩ := hy_in
          have hy_eq : y = Q.f t := by rw [hQQP t]; exact congrArg Subtype.val ht.symm
          rw [hy_eq] at h0y ⊢
          fin_cases t
          · exact absurd h0y (G.loopless.irrefl _)
          · simp
          · simp
          · simp
          · simp
          · exact absurd h0y hQ_not_05
        · exact absurd (by change G.Adj (QP.f 0).1 y; rw [← hQQP 0]; exact h0y) (hQP_no ⟨y, hyC⟩ hy_in).1
      have hQ0_hit234 : G.Adj (Q.f 0) (Q.f 2) ∨ G.Adj (Q.f 0) (Q.f 3) ∨ G.Adj (Q.f 0) (Q.f 4) := by
        by_contra hnot; push Not at hnot
        have hsub1 : G.neighborFinset (Q.f 0) ∩ C1' ⊆ {Q.f 1} := fun y hy => by
          have hy' := hQ0_sub hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
          rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
          rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y hnot.1
          rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h0y hnot.2.1
          rw [Finset.mem_singleton.mp hy3] at h0y; exact absurd h0y hnot.2.2
        have hc := (Finset.card_le_card hsub1).trans (by simp : ({Q.f 1} : Finset V).card ≤ 1)
        omega
      have hQ0m : c ∈ ({Q.f 0, Q.f 2, Q.f 3, Q.f 4} : Finset V) ∨ d ∈ ({Q.f 0, Q.f 2, Q.f 3, Q.f 4} : Finset V) :=
        hQ0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
      have hQ0m' : c ∈ ({Q.f 0, Q.f 1, Q.f 2, Q.f 3} : Finset V) ∨ d ∈ ({Q.f 0, Q.f 1, Q.f 2, Q.f 3} : Finset V) :=
        hQ0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
      have hQ0m'' : c ∈ ({Q.f 0, Q.f 3, Q.f 4, Q.f 5} : Finset V) ∨ d ∈ ({Q.f 0, Q.f 3, Q.f 4, Q.f 5} : Finset V) :=
        hQ0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
      have h_out234_or_extend : (∀ w : (C1' : Set V), w ∉ Set.range QP.f →
          H'.Adj w (QP.f 2) ∨ H'.Adj w (QP.f 3) ∨ H'.Adj w (QP.f 4)) ∨
          (∀ v ∈ C1', v = Q.f 0 ∨ v = Q.f 1 ∨ v = Q.f 2 ∨ v = Q.f 3 ∨
            G.Adj v (Q.f 0) ∨ G.Adj v (Q.f 1) ∨ G.Adj v (Q.f 2) ∨ G.Adj v (Q.f 3)) := by
        -- If some w ∉ range QP.f misses {QP.f 2, QP.f 3, QP.f 4}, then w ~ QP.f 1 AND w ~ w_other;
        -- if w_other ALSO misses {2,3,4}, then BOTH w, w_other hit ONLY QP.f 1, so Q.f 5 hits {1,2,3} giving {0,1,2,3}!
        -- Wait: if w ~ QP.f 1, w ~ w_other, and w_other hits {3,4}, we get a 7-path contradicting hmaxH!
        by_cases hhit : ∀ w : (C1' : Set V), w ∉ Set.range QP.f → H'.Adj w (QP.f 2) ∨ H'.Adj w (QP.f 3) ∨ H'.Adj w (QP.f 4)
        · exact Or.inl hhit
        · push Not at hhit
          obtain ⟨wa, hwa_out, hwa2, hwa3, hwa4⟩ := hhit
          let R5Q : Finset (C1' : Set V) := Finset.univ \ Finset.univ.image QP.f
          have hR5_eq : R5Q.card = 2 := by
            have hci : (Finset.univ.image QP.f).card = 6 := by rw [Finset.card_image_of_injective _ QP.inj, Finset.card_univ, Fintype.card_fin]
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hci]
          obtain ⟨u1, u2, hu12, hu12_eq⟩ := Finset.card_eq_two.mp hR5_eq
          have hwa_mem : wa ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hwa_out ⟨t, ht⟩⟩
          have hwa_is_u : wa = u1 ∨ wa = u2 := by rw [hu12_eq] at hwa_mem; simpa using hwa_mem
          let wb := if wa = u1 then u2 else u1
          have hwb_mem : wb ∈ R5Q := by
            dsimp [wb]; rw [hu12_eq]; split_ifs <;> simp
          have hwb_out : wb ∉ Set.range QP.f := fun ⟨t, ht⟩ =>
            (Finset.mem_sdiff.mp hwb_mem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
          have hwa_ne_wb : wa ≠ wb := by dsimp [wb]; split_ifs with h <;> [exact h ▸ hu12; exact fun h2 => h h2]
          have hwa_sub : H'.neighborFinset wa ⊆ {QP.f 1, wb} := fun y hy => by
            have hwy := (H'.mem_neighborFinset wa y).mp hy
            by_cases hy_in : y ∈ Set.range QP.f
            · obtain ⟨t, rfl⟩ := hy_in
              fin_cases t
              · exact absurd hwy.symm (hQP_no wa hwa_out).1
              · simp
              · exact absurd hwy hwa2
              · exact absurd hwy hwa3
              · exact absurd hwy hwa4
              · exact absurd hwy.symm (hQP_no wa hwa_out).2
            · have hy_mem : y ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_in ⟨t, ht⟩⟩
              have hy_ne : y ≠ wa := hwy.ne.symm
              rw [hu12_eq] at hy_mem
              have hy_u : y = u1 ∨ y = u2 := by simpa using hy_mem
              by_cases hwu1 : wa = u1
              · have hwb_eq : wb = u2 := if_pos hwu1
                rw [hwb_eq]
                rcases hy_u with rfl | rfl
                · exact absurd hwu1.symm hy_ne
                · simp
              · have hwb_eq : wb = u1 := if_neg hwu1
                have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                rw [hwb_eq]
                rcases hy_u with rfl | rfl
                · simp
                · exact absurd hwa_u2.symm hy_ne
          have hwa_eq : H'.neighborFinset wa = {QP.f 1, wb} :=
            Finset.eq_of_subset_of_card_le hwa_sub (by
              have hd := hH'deg2 wa
              rw [← H'.card_neighborFinset_eq_degree] at hd
              have hne1 : QP.f 1 ≠ wb := fun h => hwb_out ⟨1, h⟩
              rw [Finset.card_pair hne1]; exact hd)
          have hwa1 : H'.Adj wa (QP.f 1) := (H'.mem_neighborFinset wa _).mp (by rw [hwa_eq]; simp)
          have hwab : H'.Adj wa wb := (H'.mem_neighborFinset wa _).mp (by rw [hwa_eq]; simp)
          have hwb_no3 : ¬ H'.Adj wb (QP.f 3) := fun hwb3 => by
            let g : Fin 7 → (C1' : Set V) := ![QP.f 0, QP.f 1, wa, wb, QP.f 3, QP.f 4, QP.f 5]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                  exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                  exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                  (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 6, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact QP.adj 0 | exact hwa1.symm | exact hwab | exact hwb3 | exact QP.adj 3 | exact QP.adj 4
            exact absurd (hmaxH 6 ⟨g, hginj, hgadj⟩) (by omega)
          have hwb_no4 : ¬ H'.Adj wb (QP.f 4) := fun hwb4 => by
            let g : Fin 7 → (C1' : Set V) := ![wb, wa, QP.f 1, QP.f 2, QP.f 3, QP.f 4, QP.f 5]
            -- wait: wb ~ QP.f 4 gives [QP.f 0, QP.f 1, wa, wb, QP.f 4, QP.f 5] (6), whereas [wa, wb, QP.f 4, QP.f 3, QP.f 2, QP.f 1, QP.f 0] IS a 7-path!!
            let g' : Fin 7 → (C1' : Set V) := ![wa, wb, QP.f 4, QP.f 3, QP.f 2, QP.f 1, QP.f 0]
            have hginj : Function.Injective g' := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g'] at hxy <;>
                first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                  exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                  exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                  (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 6, H'.Adj (g' t.castSucc) (g' t.succ) := fun t => by
              fin_cases t <;> first | exact hwab | exact hwb4 | exact (QP.adj 3).symm | exact (QP.adj 2).symm | exact (QP.adj 1).symm | exact (QP.adj 0).symm
            exact absurd (hmaxH 6 ⟨g', hginj, hgadj⟩) (by omega)
          have hwb_no2 : ¬ H'.Adj wb (QP.f 2) := fun hwb2 => by
            let g' : Fin 7 → (C1' : Set V) := ![QP.f 0, QP.f 1, wa, wb, QP.f 2, QP.f 3, QP.f 4]
            -- 7-path!!
            have hginj : Function.Injective g' := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g'] at hxy <;>
                first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                  exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                  exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                  (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 6, H'.Adj (g' t.castSucc) (g' t.succ) := fun t => by
              fin_cases t <;> first | exact QP.adj 0 | exact hwa1.symm | exact hwab | exact hwb2 | exact QP.adj 2 | exact QP.adj 3
            exact absurd (hmaxH 6 ⟨g', hginj, hgadj⟩) (by omega)
          have hwb1 : H'.Adj wb (QP.f 1) := by
            by_contra hno1
            have hsub : H'.neighborFinset wb ⊆ {wa} := fun y hy => by
              have hwy := (H'.mem_neighborFinset wb y).mp hy
              by_cases hy_in : y ∈ Set.range QP.f
              · obtain ⟨t, rfl⟩ := hy_in
                fin_cases t
                · exact absurd hwy.symm (hQP_no wb hwb_out).1
                · exact absurd hwy hno1
                · exact absurd hwy hwb_no2
                · exact absurd hwy hwb_no3
                · exact absurd hwy hwb_no4
                · exact absurd hwy.symm (hQP_no wb hwb_out).2
              · have hy_mem : y ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_in ⟨t, ht⟩⟩
                rw [hu12_eq] at hy_mem
                have hy_u : y = u1 ∨ y = u2 := by simpa using hy_mem
                by_cases hwu1 : wa = u1
                · have hwb_eq : wb = u2 := if_pos hwu1
                  rcases hy_u with rfl | rfl
                  · rw [hwu1]; simp
                  · exact absurd hwb_eq.symm hwy.ne.symm
                · have hwb_eq : wb = u1 := if_neg hwu1
                  have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                  rcases hy_u with rfl | rfl
                  · exact absurd hwb_eq.symm hwy.ne.symm
                  · rw [hwa_u2]; simp
            have hc := (Finset.card_le_card hsub).trans (by simp : ({wa} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc
            have := hH'deg2 wb; omega
          -- Now both wa and wb are adj to QP.f 1! Also QP.f 5 hits {1, 2, 3} (since ¬ 5 ~ 0, wa, wb)!
          have h5_hit123 : G.Adj (Q.f 5) (Q.f 1) ∨ G.Adj (Q.f 5) (Q.f 2) ∨ G.Adj (Q.f 5) (Q.f 3) := by
            by_contra hno5; push Not at hno5
            have hsub5 : H'.neighborFinset (QP.f 5) ⊆ {QP.f 4} := fun y hy => by
              have h5y := (H'.mem_neighborFinset (QP.f 5) y).mp hy
              by_cases hy_in : y ∈ Set.range QP.f
              · obtain ⟨t, rfl⟩ := hy_in
                fin_cases t
                · exact absurd (by change G.Adj (Q.f 0) (Q.f 5); rw [hQQP 0, hQQP 5]; exact h5y.symm) hQ_not_05
                · exact absurd (by change G.Adj (Q.f 5) (Q.f 1); rw [hQQP 5, hQQP 1]; exact h5y) hno5.1
                · exact absurd (by change G.Adj (Q.f 5) (Q.f 2); rw [hQQP 5, hQQP 2]; exact h5y) hno5.2.1
                · exact absurd (by change G.Adj (Q.f 5) (Q.f 3); rw [hQQP 5, hQQP 3]; exact h5y) hno5.2.2
                · simp
                · exact absurd h5y (H'.loopless.irrefl _)
              · exact absurd h5y (hQP_no y hy_in).2
            have hc := (Finset.card_le_card hsub5).trans (by simp : ({QP.f 4} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc
            have := hH'deg2 (QP.f 5); omega
          refine Or.inr (fun v hv => ?_)
          by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range QP.f
          · obtain ⟨t, ht⟩ := hv_in
            have hvt : v = Q.f t := by rw [hQQP t]; exact congrArg Subtype.val ht.symm
            rw [hvt]
            fin_cases t
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))))
            · rcases h5_hit123 with h51 | h52 | h53
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h51)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h52))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h53))))))
          · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5Q :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
            rw [hu12_eq] at hmem
            have h_adj1 : H'.Adj ⟨v, hv⟩ (QP.f 1) := by
              have hv_ab : (⟨v, hv⟩ : (C1' : Set V)) = wa ∨ (⟨v, hv⟩ : (C1' : Set V)) = wb := by
                have hv_u : (⟨v, hv⟩ : (C1' : Set V)) = u1 ∨ (⟨v, hv⟩ : (C1' : Set V)) = u2 := by simpa using hmem
                by_cases hwu1 : wa = u1
                · have hwb_eq : wb = u2 := if_pos hwu1
                  rcases hv_u with h1 | h2
                  · exact Or.inl (h1.trans hwu1.symm)
                  · exact Or.inr (h2.trans hwb_eq.symm)
                · have hwb_eq : wb = u1 := if_neg hwu1
                  have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                  rcases hv_u with h1 | h2
                  · exact Or.inr (h1.trans hwb_eq.symm)
                  · exact Or.inl (h2.trans hwa_u2.symm)
              rcases hv_ab with h_wa | h_wb
              · exact h_wa ▸ hwa1
              · exact h_wb ▸ hwb1
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 1]; exact h_adj1))))))
      rcases h_out234_or_extend with h234 | hdom0123
      · have h_dom_0234 : ∀ v ∈ C1', v = Q.f 0 ∨ v = Q.f 2 ∨ v = Q.f 3 ∨ v = Q.f 4 ∨
            G.Adj v (Q.f 0) ∨ G.Adj v (Q.f 2) ∨ G.Adj v (Q.f 3) ∨ G.Adj v (Q.f 4) := fun v hv => by
          by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range QP.f
          · obtain ⟨t, ht⟩ := hv_in
            rw [show v = Q.f t by rw [hQQP t]; exact congrArg Subtype.val ht.symm]
            fin_cases t
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
          · rcases h234 ⟨v, hv⟩ hv_in with h2 | h3 | h4
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 2]; exact h2))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 3]; exact h3)))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hQQP 4]; exact h4)))))))
        rcases hQ0_hit234 with h02 | h03 | h04
        · exact h_conn4 (Q.f 0) (Q.f 2) (Q.f 3) (Q.f 4) (hQcov 0) (hQcov 2) (hQcov 3) (hQcov 4)
            hQ0m (h_conn_path4 _ _ _ _ h02 hq23 hq34) h_dom_0234
        · -- Q.f 0 ~ Q.f 3:
          by_cases h_all123 : ∀ w : (C1' : Set V), w ∉ Set.range QP.f →
              H'.Adj w (QP.f 1) ∨ H'.Adj w (QP.f 2) ∨ H'.Adj w (QP.f 3)
          · have h5_hit123 : G.Adj (Q.f 5) (Q.f 1) ∨ G.Adj (Q.f 5) (Q.f 2) ∨ G.Adj (Q.f 5) (Q.f 3) := by
              by_contra hno5; push Not at hno5
              have hsub5 : H'.neighborFinset (QP.f 5) ⊆ {QP.f 4} := fun y hy => by
                have h5y := (H'.mem_neighborFinset (QP.f 5) y).mp hy
                by_cases hy_in : y ∈ Set.range QP.f
                · obtain ⟨t, rfl⟩ := hy_in
                  fin_cases t
                  · exact absurd (by change G.Adj (Q.f 0) (Q.f 5); rw [hQQP 0, hQQP 5]; exact h5y.symm) hQ_not_05
                  · exact absurd (by change G.Adj (Q.f 5) (Q.f 1); rw [hQQP 5, hQQP 1]; exact h5y) hno5.1
                  · exact absurd (by change G.Adj (Q.f 5) (Q.f 2); rw [hQQP 5, hQQP 2]; exact h5y) hno5.2.1
                  · exact absurd (by change G.Adj (Q.f 5) (Q.f 3); rw [hQQP 5, hQQP 3]; exact h5y) hno5.2.2
                  · simp
                  · exact absurd h5y (H'.loopless.irrefl _)
                · exact absurd h5y (hQP_no y hy_in).2
              have hc := (Finset.card_le_card hsub5).trans (by simp : ({QP.f 4} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (QP.f 5); omega
            exact h_conn4 (Q.f 0) (Q.f 1) (Q.f 2) (Q.f 3) (hQcov 0) (hQcov 1) (hQcov 2) (hQcov 3)
              hQ0m' (h_conn_path4 _ _ _ _ hq01 hq12 hq23) (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range QP.f
              · obtain ⟨t, ht⟩ := hv_in
                rw [show v = Q.f t by rw [hQQP t]; exact congrArg Subtype.val ht.symm]
                fin_cases t
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))))
                · rcases h5_hit123 with h51 | h52 | h53
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h51)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h52))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h53))))))
              · rcases h_all123 ⟨v, hv⟩ hv_in with h1 | h2 | h3
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 1]; exact h1))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hQQP 2]; exact h2)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hQQP 3]; exact h3))))))))
          · push Not at h_all123
            obtain ⟨wa, hwa_out, hwa1, hwa2, hwa3⟩ := h_all123
            let R5Q : Finset (C1' : Set V) := Finset.univ \ Finset.univ.image QP.f
            have hR5_eq : R5Q.card = 2 := by
              have hci : (Finset.univ.image QP.f).card = 6 := by rw [Finset.card_image_of_injective _ QP.inj, Finset.card_univ, Fintype.card_fin]
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hci]
            obtain ⟨u1, u2, hu12, hu12_eq⟩ := Finset.card_eq_two.mp hR5_eq
            have hwa_mem : wa ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
              obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hwa_out ⟨t, ht⟩⟩
            have hwa_is_u : wa = u1 ∨ wa = u2 := by rw [hu12_eq] at hwa_mem; simpa using hwa_mem
            let wb := if wa = u1 then u2 else u1
            have hwb_mem : wb ∈ R5Q := by
              dsimp [wb]; rw [hu12_eq]; split_ifs <;> simp
            have hwb_out : wb ∉ Set.range QP.f := fun ⟨t, ht⟩ =>
              (Finset.mem_sdiff.mp hwb_mem).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
            have hwa_ne_wb : wa ≠ wb := by dsimp [wb]; split_ifs with h <;> [exact h ▸ hu12; exact fun h2 => h h2]
            have hwa_sub : H'.neighborFinset wa ⊆ {QP.f 4, wb} := fun y hy => by
              have hwy := (H'.mem_neighborFinset wa y).mp hy
              by_cases hy_in : y ∈ Set.range QP.f
              · obtain ⟨t, rfl⟩ := hy_in
                fin_cases t
                · exact absurd hwy.symm (hQP_no wa hwa_out).1
                · exact absurd hwy hwa1
                · exact absurd hwy hwa2
                · exact absurd hwy hwa3
                · simp
                · exact absurd hwy.symm (hQP_no wa hwa_out).2
              · have hy_mem : y ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_in ⟨t, ht⟩⟩
                rw [hu12_eq] at hy_mem
                have hy_ne : y ≠ wa := hwy.ne.symm
                have hy_u : y = u1 ∨ y = u2 := by simpa using hy_mem
                by_cases hwu1 : wa = u1
                · have hwb_eq : wb = u2 := if_pos hwu1
                  rw [hwb_eq]
                  rcases hy_u with rfl | rfl
                  · exact absurd hwu1.symm hy_ne
                  · simp
                · have hwb_eq : wb = u1 := if_neg hwu1
                  have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                  rw [hwb_eq]
                  rcases hy_u with rfl | rfl
                  · simp
                  · exact absurd hwa_u2.symm hy_ne
            have hwa_eq : H'.neighborFinset wa = {QP.f 4, wb} :=
              Finset.eq_of_subset_of_card_le hwa_sub (by
                have hd := hH'deg2 wa; rw [← H'.card_neighborFinset_eq_degree] at hd
                have hne4 : QP.f 4 ≠ wb := fun h => hwb_out ⟨4, h⟩
                rw [Finset.card_pair hne4]; exact hd)
            have hwa4 : H'.Adj wa (QP.f 4) := (H'.mem_neighborFinset wa _).mp (by rw [hwa_eq]; simp)
            have hwab : H'.Adj wa wb := (H'.mem_neighborFinset wa _).mp (by rw [hwa_eq]; simp)
            have hQ03_H : H'.Adj (QP.f 0) (QP.f 3) := by change G.Adj (QP.f 0).1 (QP.f 3).1; rw [← hQQP 0, ← hQQP 3]; exact h03
            have hwb_no1 : ¬ H'.Adj wb (QP.f 1) := fun hwb1 => by
              let g : Fin 8 → (C1' : Set V) := ![QP.f 2, QP.f 3, QP.f 0, QP.f 1, wb, wa, QP.f 4, QP.f 5]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                    exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                    exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                    (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact QP.adj 2 | exact hQ03_H.symm | exact QP.adj 0 | exact hwb1.symm | exact hwab.symm | exact hwa4 | exact QP.adj 4
              exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
            have hwb_no2 : ¬ H'.Adj wb (QP.f 2) := fun hwb2 => by
              let g : Fin 7 → (C1' : Set V) := ![QP.f 0, QP.f 1, QP.f 2, wb, wa, QP.f 4, QP.f 5]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                    exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                    exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                    (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
              have hgadj : ∀ t : Fin 6, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact QP.adj 0 | exact QP.adj 1 | exact hwb2.symm | exact hwab.symm | exact hwa4 | exact QP.adj 4
              exact absurd (hmaxH 6 ⟨g, hginj, hgadj⟩) (by omega)
            have hwb_no3 : ¬ H'.Adj wb (QP.f 3) := fun hwb3 => by
              let g : Fin 8 → (C1' : Set V) := ![QP.f 0, QP.f 1, QP.f 2, QP.f 3, wb, wa, QP.f 4, QP.f 5]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | exact absurd hxy hwa_ne_wb | exact absurd hxy.symm hwa_ne_wb |
                    exact absurd hxy (fun h => hwa_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwa_out ⟨_, h.symm⟩) |
                    exact absurd hxy (fun h => hwb_out ⟨_, h.symm⟩) | exact absurd hxy.symm (fun h => hwb_out ⟨_, h.symm⟩) |
                    (have := congrArg Fin.val (QP.inj hxy); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact QP.adj 0 | exact QP.adj 1 | exact QP.adj 2 | exact hwb3.symm | exact hwab.symm | exact hwa4 | exact QP.adj 4
              exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
            have hwb4 : H'.Adj wb (QP.f 4) := by
              by_contra hno4
              have hsub : H'.neighborFinset wb ⊆ {wa} := fun y hy => by
                have hwy := (H'.mem_neighborFinset wb y).mp hy
                by_cases hy_in : y ∈ Set.range QP.f
                · obtain ⟨t, rfl⟩ := hy_in
                  fin_cases t
                  · exact absurd hwy.symm (hQP_no wb hwb_out).1
                  · exact absurd hwy hwb_no1
                  · exact absurd hwy hwb_no2
                  · exact absurd hwy hwb_no3
                  · exact absurd hwy hno4
                  · exact absurd hwy.symm (hQP_no wb hwb_out).2
                · have hy_mem : y ∈ R5Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy_in ⟨t, ht⟩⟩
                  rw [hu12_eq] at hy_mem
                  have hy_u : y = u1 ∨ y = u2 := by simpa using hy_mem
                  by_cases hwu1 : wa = u1
                  · have hwb_eq : wb = u2 := if_pos hwu1
                    rcases hy_u with rfl | rfl
                    · rw [hwu1]; simp
                    · exact absurd hwb_eq.symm hwy.ne.symm
                  · have hwb_eq : wb = u1 := if_neg hwu1
                    have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                    rcases hy_u with rfl | rfl
                    · exact absurd hwb_eq.symm hwy.ne.symm
                    · rw [hwa_u2]; simp
              have hc := (Finset.card_le_card hsub).trans (by simp : ({wa} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 wb; omega
            exact h_conn4 (Q.f 1) (Q.f 0) (Q.f 3) (Q.f 4) (hQcov 1) (hQcov 0) (hQcov 3) (hQcov 4)
              (hQ0cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
              (h_conn_path4 _ _ _ _ hq01.symm h03 hq34) (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range QP.f
              · obtain ⟨t, ht⟩ := hv_in
                rw [show v = Q.f t by rw [hQQP t]; exact congrArg Subtype.val ht.symm]
                fin_cases t
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm))))
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
              · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5Q :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
                rw [hu12_eq] at hmem
                have hadj4 : H'.Adj ⟨v, hv⟩ (QP.f 4) := by
                  have hv_ab : (⟨v, hv⟩ : (C1' : Set V)) = wa ∨ (⟨v, hv⟩ : (C1' : Set V)) = wb := by
                    have hv_u : (⟨v, hv⟩ : (C1' : Set V)) = u1 ∨ (⟨v, hv⟩ : (C1' : Set V)) = u2 := by simpa using hmem
                    by_cases hwu1 : wa = u1
                    · have hwb_eq : wb = u2 := if_pos hwu1
                      rcases hv_u with h1 | h2
                      · exact Or.inl (h1.trans hwu1.symm)
                      · exact Or.inr (h2.trans hwb_eq.symm)
                    · have hwb_eq : wb = u1 := if_neg hwu1
                      have hwa_u2 : wa = u2 := hwa_is_u.resolve_left hwu1
                      rcases hv_u with h1 | h2
                      · exact Or.inr (h1.trans hwb_eq.symm)
                      · exact Or.inl (h2.trans hwa_u2.symm)
                  rcases hv_ab with h_wa | h_wb
                  · exact h_wa ▸ hwa4
                  · exact h_wb ▸ hwb4
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by have h4 : H'.Adj ⟨v, hv⟩ (QP.f 4) := hadj4; rw [hQQP 4]; exact h4))))))))
        · exact h_conn4 (Q.f 0) (Q.f 2) (Q.f 3) (Q.f 4) (hQcov 0) (hQcov 2) (hQcov 3) (hQcov 4)
            hQ0m (by
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G hq23 hq34)
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) h04
              convert h1 using 1) h_dom_0234
      · exact h_conn4 (Q.f 0) (Q.f 1) (Q.f 2) (Q.f 3) (hQcov 0) (hQcov 1) (hQcov 2) (hQcov 3)
          hQ0m' (h_conn_path4 _ _ _ _ hq01 hq12 hq23) hdom0123
    let P5H : PathVec H' 5 :=
      { f := fun i => PH.f ⟨i.1, by omega⟩
        inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj hxy); dsimp at h; exact h)
        adj := fun i => PH.adj ⟨i.1, by omega⟩ }
    have hP5H_range : Set.range P5H.f = Set.range PH.f := by
      ext x; constructor
      · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, by omega⟩, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, by omega⟩, rfl⟩
    by_cases h0cd : P5.f 0 = c ∨ P5.f 0 = d
    · exact h_close_0cd P5 P5H (fun i => rfl) (fun w hw =>
        ⟨fun h => max_path_not_adj_outside_start PH hmaxH (hP5H_range ▸ hw) h,
         fun h => max_path_not_adj_outside_end PH hmaxH (hP5H_range ▸ hw)
           (by have heq : P5H.f 5 = PH.f (Fin.last k) := by dsimp [P5H]; congr 1; exact Fin.ext (by simp [Fin.last, hk5eq])
               rw [← heq]; exact h)⟩) h0cd
    · by_cases h5cd : P5.f 5 = c ∨ P5.f 5 = d
      · let P5r := P5.reverse
        let P5Hr := P5H.reverse
        have h5r0 : P5r.f 0 = P5.f 5 := by simp [P5r, PathVec.reverse, Fin.rev]
        have hP5Hr_range : Set.range P5Hr.f = Set.range P5H.f := by
          ext x; constructor
          · rintro ⟨t, rfl⟩; exact ⟨t.rev, by simp [P5Hr, PathVec.reverse]⟩
          · rintro ⟨t, rfl⟩; exact ⟨t.rev, by simp [P5Hr, PathVec.reverse]⟩
        exact h_close_0cd P5r P5Hr (fun i => by dsimp [P5r, P5Hr, PathVec.reverse]) (fun w hw => by
          rw [hP5Hr_range, hP5H_range] at hw
          refine ⟨fun h => max_path_not_adj_outside_end PH hmaxH hw ?_, fun h => max_path_not_adj_outside_start PH hmaxH hw ?_⟩
          · have h0eq : P5Hr.f 0 = PH.f (Fin.last k) := by
              simp [P5Hr, PathVec.reverse, P5H, Fin.rev, Fin.last, hk5eq]
            exact h0eq ▸ h
          · have h5eq : P5Hr.f 5 = PH.f 0 := by
              simp [P5Hr, PathVec.reverse, P5H, Fin.rev]
            exact h5eq ▸ h) (h5r0 ▸ h5cd)
      · -- c, d ∉ P5.verts ⇒ {c, d} = {w1.1, w2.1}, so ¬ H'.Adj w1 w2!
        push Not at h0cd h5cd
        have hc_in_R : ⟨c, hcC⟩ = w1 ∨ ⟨c, hcC⟩ = w2 := by
          have hmem : (⟨c, hcC⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
            have htc : P5.f ⟨t.1, by omega⟩ = c := congrArg Subtype.val ht
            have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
            rcases htor with h0 | h1 | h2 | h3 | h4 | h5
            · exact h0cd.1 (by rw [← htc]; congr 1; exact Fin.ext h0.symm)
            · exact hcd_mid.1 (by rw [← htc, show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; simp)
            · exact hcd_mid.1 (by rw [← htc, show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; simp)
            · exact hcd_mid.1 (by rw [← htc, show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; simp)
            · exact hcd_mid.1 (by rw [← htc, show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; simp)
            · exact h5cd.1 (by rw [← htc]; congr 1; exact Fin.ext h5.symm)⟩
          rw [hwR5] at hmem; simpa using hmem
        have hd_in_R : ⟨d, hdC⟩ = w1 ∨ ⟨d, hdC⟩ = w2 := by
          have hmem : (⟨d, hdC⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
            have htd : P5.f ⟨t.1, by omega⟩ = d := congrArg Subtype.val ht
            have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
            rcases htor with h0 | h1 | h2 | h3 | h4 | h5
            · exact h0cd.2 (by rw [← htd]; congr 1; exact Fin.ext h0.symm)
            · exact hcd_mid.2 (by rw [← htd, show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; simp)
            · exact hcd_mid.2 (by rw [← htd, show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; simp)
            · exact hcd_mid.2 (by rw [← htd, show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; simp)
            · exact hcd_mid.2 (by rw [← htd, show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; simp)
            · exact h5cd.2 (by rw [← htd]; congr 1; exact Fin.ext h5.symm)⟩
          rw [hwR5] at hmem; simpa using hmem
        have hno_w12 : ¬ H'.Adj w1 w2 := by
          rcases hc_in_R with hcw1 | hcw2 <;> rcases hd_in_R with hdw1 | hdw2
          · exact absurd (congrArg Subtype.val (hcw1.trans hdw1.symm)) hcd
          · rw [← hcw1, ← hdw2]; exact hcd_adj
          · rw [← hcw2, ← hdw1]; exact fun h => hcd_adj h.symm
          · exact absurd (congrArg Subtype.val (hcw2.trans hdw2.symm)) hcd
        have hw1c_or_d : w1.1 = c ∨ w1.1 = d := by
          rcases hc_in_R with hcw1 | hcw2
          · exact Or.inl (congrArg Subtype.val hcw1.symm)
          · rcases hd_in_R with hdw1 | hdw2
            · exact Or.inr (congrArg Subtype.val hdw1.symm)
            · exact absurd (congrArg Subtype.val (hcw2.trans hdw2.symm)) hcd
        have hw1_hit := hR5_hit_of_not_adj_w w1 w2 hw1_out hw2_out hw12 hno_w12
        have hw2_hit := hR5_hit_of_not_adj_w w2 w1 hw2_out hw1_out hw12.symm (fun h => hno_w12 h.symm)
        have hw1_m : c ∈ ({w1.1, P5.f 1, P5.f 3, P5.f 4} : Finset V) ∨ d ∈ ({w1.1, P5.f 1, P5.f 3, P5.f 4} : Finset V) :=
          hw1c_or_d.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
        have hw1_m' : c ∈ ({w1.1, P5.f 1, P5.f 2, P5.f 4} : Finset V) ∨ d ∈ ({w1.1, P5.f 1, P5.f 2, P5.f 4} : Finset V) :=
          hw1c_or_d.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
        rcases hw1_hit with ⟨hw1_1, hw1_3⟩ | ⟨hw1_1, hw1_4⟩ | ⟨hw1_2, hw1_4⟩
        · exact h_conn4 w1.1 (P5.f 1) (P5.f 3) (P5.f 4) w1.2 (hP5cov 1) (hP5cov 3) (hP5cov 4)
            hw1_m (by
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hp34) (Finset.mem_insert_self _ _) hw1_3
              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self w1.1 _) hw1_1.symm
              convert h2 using 1
              exact (Finset.insert_comm (P5.f 1) w1.1 {P5.f 3, P5.f 4}).symm)
            (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
              · obtain ⟨t, ht⟩ := hv_in
                have hvt : v = P5.f ⟨t.1, by omega⟩ := congrArg Subtype.val ht.symm
                rw [hvt]
                have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
                rcases htor with h0 | h1 | h2 | h3 | h4 | h5
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 0 from Fin.ext h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp01)))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; exact Or.inr (Or.inl rfl)
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp12.symm)))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; exact Or.inr (Or.inr (Or.inl rfl))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 5 from Fin.ext h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp45.symm))))))
              · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
                rw [hwR5] at hmem
                rcases Finset.mem_insert.mp hmem with h_w1 | h_w2
                · exact Or.inl (congrArg Subtype.val h_w1)
                · have hw2_eq : (⟨v, hv⟩ : (C1' : Set V)) = w2 := Finset.mem_singleton.mp h_w2
                  rcases hw2_hit with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h4⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h4))))))))
        · exact h_conn4 w1.1 (P5.f 1) (P5.f 2) (P5.f 4) w1.2 (hP5cov 1) (hP5cov 2) (hP5cov 4)
            hw1_m' (by
              have hw1_4G : G.Adj (P5.f 4) w1.1 := hw1_4.symm
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hp12) (Finset.mem_insert_self _ _) hw1_1
              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self w1.1 _) hw1_4G
              convert h2 using 1; ext w; simp [or_comm, or_left_comm, or_assoc])
            (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
              · obtain ⟨t, ht⟩ := hv_in
                have hvt : v = P5.f ⟨t.1, by omega⟩ := congrArg Subtype.val ht.symm
                rw [hvt]
                have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
                rcases htor with h0 | h1 | h2 | h3 | h4 | h5
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 0 from Fin.ext h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp01)))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; exact Or.inr (Or.inl rfl)
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; exact Or.inr (Or.inr (Or.inl rfl))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp23.symm))))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 5 from Fin.ext h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp45.symm))))))
              · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
                rw [hwR5] at hmem
                rcases Finset.mem_insert.mp hmem with h_w1 | h_w2
                · exact Or.inl (congrArg Subtype.val h_w1)
                · have hw2_eq : (⟨v, hv⟩ : (C1' : Set V)) = w2 := Finset.mem_singleton.mp h_w2
                  rcases hw2_hit with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h2))))))))
        · exact h_conn4 w1.1 (P5.f 1) (P5.f 2) (P5.f 4) w1.2 (hP5cov 1) (hP5cov 2) (hP5cov 4)
            hw1_m' (by
              have hw1_4G : G.Adj (P5.f 4) w1.1 := hw1_4.symm
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hp12.symm) (Finset.mem_insert_self _ _) hw1_2
              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self w1.1 _) hw1_4G
              convert h2 using 1; ext w; simp [or_comm, or_left_comm, or_assoc])
            (fun v hv => by
              by_cases hv_in : (⟨v, hv⟩ : (C1' : Set V)) ∈ Set.range PH.f
              · obtain ⟨t, ht⟩ := hv_in
                have hvt : v = P5.f ⟨t.1, by omega⟩ := congrArg Subtype.val ht.symm
                rw [hvt]
                have htor : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
                rcases htor with h0 | h1 | h2 | h3 | h4 | h5
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 0 from Fin.ext h0]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp01)))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 1 from Fin.ext h1]; exact Or.inr (Or.inl rfl)
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 2 from Fin.ext h2]; exact Or.inr (Or.inr (Or.inl rfl))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 3 from Fin.ext h3]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp23.symm))))))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 4 from Fin.ext h4]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · rw [show (⟨t.1, by omega⟩ : Fin 6) = 5 from Fin.ext h5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp45.symm))))))
              · have hmem : (⟨v, hv⟩ : (C1' : Set V)) ∈ R5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
                  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hv_in ⟨t, ht⟩⟩
                rw [hwR5] at hmem
                rcases Finset.mem_insert.mp hmem with h_w1 | h_w2
                · exact Or.inl (congrArg Subtype.val h_w1)
                · have hw2_eq : (⟨v, hv⟩ : (C1' : Set V)) = w2 := Finset.mem_singleton.mp h_w2
                  rcases hw2_hit with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h1))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have hv2 : v = w2.1 := congrArg Subtype.val hw2_eq; rw [hv2]; exact h2))))))))


set_option maxHeartbeats 1200000 in
private lemma m0_1_n12_twin_k6_cyc7
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k) (hk6eq : k = 6)
    (C7 : CycleVec (G.induce (C1' : Set V)) 7) (hC7cd : (C7.f 0).1 = c ∨ (C7.f 0).1 = d) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  let R7 := Finset.univ \ C7.verts
  have hR7card : R7.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, C7.card_verts, hH'card]
  obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp hR7card
  have hw'_not : w' ∉ C7.verts := by
    have hmem : w' ∈ R7 := hw'_eq ▸ Finset.mem_singleton_self w'
    exact (Finset.mem_sdiff.mp hmem).2
  have hw'_sub : H'.neighborFinset w' ⊆ C7.verts := fun y hy => by
    by_contra hyC7
    have hwy := (H'.mem_neighborFinset w' y).mp hy
    have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC7⟩
    rw [hw'_eq, Finset.mem_singleton] at hyR
    exact hwy.ne.symm hyR
  have hmaxC7 : ∀ ℓ', 7 < ℓ' → IsEmpty (CycleVec H' ℓ') := fun ℓ' hlt => ⟨fun C' => by
    have P7 : PathVec H' 7 :=
      { f := fun i => C'.f ⟨i.1, by omega⟩
        inj := fun a b hab => Fin.ext (by have := congrArg Fin.val (C'.inj hab); dsimp at this; exact this)
        adj := fun i => by
          have h := C'.adj ⟨i.1, by omega⟩
          have heq : (⟨(i.1 + 1) % ℓ', Nat.mod_lt _ (by omega)⟩ : Fin ℓ') = ⟨i.succ.1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rwa [heq] at h }
    have := hmaxH 7 P7; omega⟩
  have h_no_consec7 : ∀ i : Fin 7, ¬ (H'.Adj w' (C7.f i) ∧ H'.Adj w' (C7.f (nextIdx i))) := fun i ⟨h1, h2⟩ =>
    max_cycle_no_consec_nbr C7 hmaxC7 hw'_not i h1 h2
  have h_hp_of_perm7 : ∀ (C' : CycleVec H' 7) (s : Fin 7 → Fin 7), Function.Injective s →
      (∀ t : Fin 6, H'.Adj (C'.f (s t.castSucc)) (C'.f (s t.succ))) →
      H'.Adj (C'.f (s 6)) w' → (C'.f (s 0)).1 = c ∨ (C'.f (s 0)).1 = d →
      C'.verts = C7.verts → IsTraceable G := by
    intro C' s hs_inj hs_adj h6w hs0cd hverts_eq
    let g : Fin 8 → V := fun t => if h : t.1 < 7 then (C'.f (s ⟨t.1, h⟩)).1 else w'.1
    have hginj : Function.Injective g := fun x y hxy => by
      dsimp only [g] at hxy
      by_cases hx : x.1 < 7 <;> by_cases hy : y.1 < 7
      · rw [dif_pos hx, dif_pos hy] at hxy
        have h := congrArg Fin.val (hs_inj (C'.inj (Subtype.ext hxy))); dsimp at h; exact Fin.ext (by omega)
      · rw [dif_pos hx, dif_neg hy] at hxy
        exact absurd (hverts_eq ▸ (C'.mem_verts.mpr ⟨s ⟨x.1, hx⟩, Subtype.ext hxy⟩)) hw'_not
      · rw [dif_neg hx, dif_pos hy] at hxy
        exact absurd (hverts_eq ▸ (C'.mem_verts.mpr ⟨s ⟨y.1, hy⟩, Subtype.ext hxy.symm⟩)) hw'_not
      · exact Fin.ext (by omega)
    have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
      dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases ht6 : t.1 < 6
      · rw [dif_pos (by omega), dif_pos (by omega)]
        have h := hs_adj ⟨t.1, ht6⟩
        have heq1 : (⟨t.1, by omega⟩ : Fin 7) = (⟨t.1, ht6⟩ : Fin 6).castSucc := Fin.ext rfl
        have heq2 : (⟨t.1 + 1, by omega⟩ : Fin 7) = (⟨t.1, ht6⟩ : Fin 6).succ := Fin.ext rfl
        rw [heq1, heq2]; exact h
      · have ht6eq : t.1 = 6 := by omega
        rw [dif_pos (by omega), dif_neg (by omega)]
        have h1 : (⟨t.1, by omega⟩ : Fin 7) = 6 := Fin.ext ht6eq
        rw [h1]; exact h6w
    let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
    exact h_tr_of_hp (Q.f 0) (by dsimp [Q, g]; exact (C'.f (s 0)).2) hs0cd ⟨Q, fun i => by
      dsimp [Q, g]; split_ifs; exact (C'.f _).2; exact w'.2, fun v hv => by
      by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
      · exact ⟨7, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
      · have hvC7 : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
          rw [hverts_eq]; by_contra hnot
          have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
        obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC7
        obtain ⟨u_t, hu_t⟩ := Finite.injective_iff_surjective.mp hs_inj t
        refine ⟨⟨u_t.1, by omega⟩, ?_⟩
        dsimp [Q, g]; change (if h : (u_t : Fin 7).1 < 7 then (C'.f (s ⟨u_t.1, h⟩)).1 else w'.1) = v; rw [dif_pos u_t.2]
        have heq : (⟨u_t.1, u_t.2⟩ : Fin 7) = u_t := Fin.ext rfl
        rw [heq, hu_t]; exact congrArg Subtype.val ht,
      rfl⟩
  have hc7_adj : ∀ t : Fin 7, H'.Adj (C7.f t) (C7.f ⟨(t.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩) := fun t => C7.adj t
  have hc01 : H'.Adj (C7.f 0) (C7.f 1) := hc7_adj 0
  have hc12 : H'.Adj (C7.f 1) (C7.f 2) := hc7_adj 1
  have hc23 : H'.Adj (C7.f 2) (C7.f 3) := hc7_adj 2
  have hc34 : H'.Adj (C7.f 3) (C7.f 4) := hc7_adj 3
  have hc45 : H'.Adj (C7.f 4) (C7.f 5) := hc7_adj 4
  have hc56 : H'.Adj (C7.f 5) (C7.f 6) := hc7_adj 5
  have hc60 : H'.Adj (C7.f 6) (C7.f 0) := hc7_adj 6
  have hC7_dom : ∀ x0 x1 x2 x3 : Fin 7,
      IsConnectedSet G {(C7.f x0).1, (C7.f x1).1, (C7.f x2).1, (C7.f x3).1} →
      (x0 = 0 ∨ x1 = 0 ∨ x2 = 0 ∨ x3 = 0) →
      (∀ i : Fin 7, i = x0 ∨ i = x1 ∨ i = x2 ∨ i = x3 ∨
        H'.Adj (C7.f i) (C7.f x0) ∨ H'.Adj (C7.f i) (C7.f x1) ∨
        H'.Adj (C7.f i) (C7.f x2) ∨ H'.Adj (C7.f i) (C7.f x3)) →
      (H'.Adj w' (C7.f x0) ∨ H'.Adj w' (C7.f x1) ∨ H'.Adj w' (C7.f x2) ∨ H'.Adj w' (C7.f x3)) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hconn h0m hdom hwdom => by
    refine h_conn4 _ _ _ _ (C7.f x0).2 (C7.f x1).2 (C7.f x2).2 (C7.f x3).2 ?_ hconn ?_
    · rcases h0m with rfl | rfl | rfl | rfl <;> exact hC7cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
    · intro v hv
      by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
      · have hvw' : v = w'.1 := congrArg Subtype.val hvw
        rw [hvw']
        rcases hwdom with h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · have hvC7 : (⟨v, hv⟩ : (C1' : Set V)) ∈ C7.verts := by
          by_contra hnot
          have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
        obtain ⟨i, hi⟩ := C7.mem_verts.mp hvC7
        rw [show v = (C7.f i).1 from congrArg Subtype.val hi.symm]
        rcases hdom i with rfl | rfl | rfl | rfl | h0 | h1 | h2 | h3
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))))
  by_cases hw1 : H'.Adj w' (C7.f 1)
  · exact Or.inl (h_hp_of_perm7 C7 ![0, 6, 5, 4, 3, 2, 1] (by decide) (fun t => by
      fin_cases t <;> first | exact hc60.symm | exact hc56.symm | exact hc45.symm | exact hc34.symm | exact hc23.symm | exact hc12.symm)
      hw1.symm hC7cd rfl)
  · by_cases hw6 : H'.Adj w' (C7.f 6)
    · exact Or.inl (h_hp_of_perm7 C7 ![0, 1, 2, 3, 4, 5, 6] (by decide) (fun t => by
        fin_cases t <;> first | exact hc01 | exact hc12 | exact hc23 | exact hc34 | exact hc45 | exact hc56)
        hw6.symm hC7cd rfl)
    · by_cases hw0 : H'.Adj w' (C7.f 0)
      · by_cases hw3 : H'.Adj w' (C7.f 3)
        · exact h_conn4 (C7.f 0).1 w'.1 (C7.f 3).1 (C7.f 4).1 (C7.f 0).2 w'.2 (C7.f 3).2 (C7.f 4).2
              (hC7cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
              (h_conn_path4 _ _ _ _ hw0.symm hw3 hc34) (fun v hv => by
                by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                · rw [show v = w'.1 from congrArg Subtype.val hvw]; exact Or.inr (Or.inl rfl)
                · have hvC7 : (⟨v, hv⟩ : (C1' : Set V)) ∈ C7.verts := by
                    by_contra hnot
                    have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                    rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                  obtain ⟨t, ht⟩ := C7.mem_verts.mp hvC7
                  rw [show v = (C7.f t).1 from congrArg Subtype.val ht.symm]
                  fin_cases t
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01.symm))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23))))))
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45.symm))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60)))))
        · by_cases hw4 : H'.Adj w' (C7.f 4)
          · exact h_conn4 (C7.f 0).1 w'.1 (C7.f 4).1 (C7.f 3).1 (C7.f 0).2 w'.2 (C7.f 4).2 (C7.f 3).2
              (hC7cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
              (h_conn_path4 _ _ _ _ hw0.symm hw4 hc34.symm) (fun v hv => by
                by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                · rw [show v = w'.1 from congrArg Subtype.val hvw]; exact Or.inr (Or.inl rfl)
                · have hvC7 : (⟨v, hv⟩ : (C1' : Set V)) ∈ C7.verts := by
                    by_contra hnot
                    have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                    rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                  obtain ⟨t, ht⟩ := C7.mem_verts.mp hvC7
                  rw [show v = (C7.f t).1 from congrArg Subtype.val ht.symm]
                  fin_cases t
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01.symm))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc23))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc45.symm))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60)))))
          · -- w' ~ C7.f 0 and ¬ w' ~ 1, 3, 4, 6 ⇒ w' ~ C7.f 2 ∨ w' ~ C7.f 5!
            have hw25 : H'.Adj w' (C7.f 2) ∨ H'.Adj w' (C7.f 5) := by
              by_contra hno; push Not at hno
              have hsub1 : H'.neighborFinset w' ⊆ {C7.f 0} := fun y hy => by
                obtain ⟨t, rfl⟩ := C7.mem_verts.mp (hw'_sub hy)
                have hwy := (H'.mem_neighborFinset w' _).mp hy
                fin_cases t
                · simp
                · exact absurd hwy hw1
                · exact absurd hwy hno.1
                · exact absurd hwy hw3
                · exact absurd hwy hw4
                · exact absurd hwy hno.2
                · exact absurd hwy hw6
              have hc := (Finset.card_le_card hsub1).trans (by simp : ({C7.f 0} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w'; omega
            have handle_w02 : ∀ (C' : CycleVec H' 7), (C'.f 0).1 = c ∨ (C'.f 0).1 = d →
                C'.verts = C7.verts → H'.Adj w' (C'.f 0) → H'.Adj w' (C'.f 2) →
                ¬ H'.Adj w' (C'.f 1) → ¬ H'.Adj w' (C'.f 3) → ¬ H'.Adj w' (C'.f 4) → ¬ H'.Adj w' (C'.f 6) →
                IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun C' hC'cd hveq hw0' hw2' hw1' hw3' hw4' hw6' => by
              have hc01' : H'.Adj (C'.f 0) (C'.f 1) := C'.adj 0
              have hc12' : H'.Adj (C'.f 1) (C'.f 2) := C'.adj 1
              have hc23' : H'.Adj (C'.f 2) (C'.f 3) := C'.adj 2
              have hc34' : H'.Adj (C'.f 3) (C'.f 4) := C'.adj 3
              have hc45' : H'.Adj (C'.f 4) (C'.f 5) := C'.adj 4
              have hc56' : H'.Adj (C'.f 5) (C'.f 6) := C'.adj 5
              have hc60' : H'.Adj (C'.f 6) (C'.f 0) := C'.adj 6
              have h_dom_C' : ∀ x0 x1 x2 x3 : (C1' : Set V),
                  ((x0).1 = c ∨ (x0).1 = d) → IsConnectedSet G {x0.1, x1.1, x2.1, x3.1} →
                  (x0 = w' ∨ x1 = w' ∨ x2 = w' ∨ x3 = w' ∨ H'.Adj w' x0 ∨ H'.Adj w' x1 ∨ H'.Adj w' x2 ∨ H'.Adj w' x3) →
                  (∀ i : Fin 7, C'.f i = x0 ∨ C'.f i = x1 ∨ C'.f i = x2 ∨ C'.f i = x3 ∨
                    H'.Adj (C'.f i) x0 ∨ H'.Adj (C'.f i) x1 ∨ H'.Adj (C'.f i) x2 ∨ H'.Adj (C'.f i) x3) →
                  IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hconn hwdom hcdom => by
                refine h_conn4 x0.1 x1.1 x2.1 x3.1 x0.2 x1.2 x2.2 x3.2
                  (hx0.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)) hconn (fun v hv => ?_)
                by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                · rw [show v = w'.1 from congrArg Subtype.val hvw]
                  rcases hwdom with h | h | h | h | h | h | h | h
                  · exact Or.inl (congrArg Subtype.val h.symm)
                  · exact Or.inr (Or.inl (congrArg Subtype.val h.symm))
                  · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h.symm)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h.symm))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
                · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                    rw [hveq]; by_contra hnot
                    have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                    rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                  obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                  rw [show v = (C'.f t).1 from congrArg Subtype.val ht.symm]
                  rcases hcdom t with h | h | h | h | h | h | h | h
                  · exact Or.inl (congrArg Subtype.val h)
                  · exact Or.inr (Or.inl (congrArg Subtype.val h))
                  · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
              by_cases hc13 : H'.Adj (C'.f 1) (C'.f 3)
              · exact Or.inl (h_hp_of_perm7 C' ![0, 6, 5, 4, 3, 1, 2] (by decide) (fun t => by
                  fin_cases t <;> first | exact hc60'.symm | exact hc56'.symm | exact hc45'.symm | exact hc34'.symm | exact hc13.symm | exact hc12') hw2'.symm hC'cd hveq)
              · by_cases hc14 : H'.Adj (C'.f 1) (C'.f 4)
                · exact h_dom_C' (C'.f 0) (C'.f 1) (C'.f 4) (C'.f 5) hC'cd
                    (h_conn_path4 _ _ _ _ hc01' hc14 hc45')
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                      fin_cases i
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc12'.symm)))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc34'))))))
                      · exact Or.inr (Or.inr (Or.inl rfl))
                      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
                · by_cases hc15 : H'.Adj (C'.f 1) (C'.f 5)
                  · exact h_dom_C' (C'.f 0) (C'.f 1) (C'.f 5) (C'.f 4) hC'cd
                      (h_conn_path4 _ _ _ _ hc01' hc15 hc45'.symm)
                      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                        fin_cases i
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc12'.symm)))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc34'))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · exact Or.inr (Or.inr (Or.inl rfl))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
                  · by_cases hc16 : H'.Adj (C'.f 1) (C'.f 6)
                    · exact Or.inl (h_hp_of_perm7 C' ![0, 1, 6, 5, 4, 3, 2] (by decide) (fun t => by
                        fin_cases t <;> first | exact hc01' | exact hc16 | exact hc56'.symm | exact hc45'.symm | exact hc34'.symm | exact hc23'.symm) hw2'.symm hC'cd hveq)
                    · -- C'.f 1 has deg 2 (only 0, 2) ⇒ C'.f 1 ∈ {c, d}, so C'.f 3, C'.f 4 have deg ≥ 3!
                      have h1cd' : (C'.f 1).1 = c ∨ (C'.f 1).1 = d := by
                        by_contra hno; push Not at hno
                        have h3 := hmin_C1' (C'.f 1).1 (C'.f 1).2 hno.1 hno.2
                        rw [← hH'deg] at h3
                        have hsub1 : H'.neighborFinset (C'.f 1) ⊆ {C'.f 0, C'.f 2} := fun y hy => by
                          have h1y := (H'.mem_neighborFinset _ _).mp hy
                          by_cases hyC : y ∈ C'.verts
                          · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                            fin_cases t
                            · simp
                            · exact absurd h1y (H'.loopless.irrefl _)
                            · simp
                            · exact absurd h1y hc13
                            · exact absurd h1y hc14
                            · exact absurd h1y hc15
                            · exact absurd h1y hc16
                          · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                            rw [hw'_eq, Finset.mem_singleton] at hyR
                            exact absurd (hyR ▸ h1y.symm) hw1'
                        have hc := (Finset.card_le_card hsub1).trans Finset.card_le_two; rw [H'.card_neighborFinset_eq_degree] at hc; omega
                      have h3_ne_1 : (C'.f 3).1 ≠ (C'.f 1).1 := fun h => by
                        have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
                      have h3_ne_0 : (C'.f 3).1 ≠ (C'.f 0).1 := fun h => by
                        have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
                      have h3deg3 : 3 ≤ H'.degree (C'.f 3) := by
                        rw [hH'deg]; apply hmin_C1' _ (C'.f 3).2 <;> intro h
                        · rcases hC'cd with h0c | h0d
                          · exact h3_ne_0 (h.trans h0c.symm)
                          · rcases h1cd' with h1c | h1d
                            · exact h3_ne_1 (h.trans h1c.symm)
                            · exact absurd (h0d.trans h1d.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                        · rcases hC'cd with h0c | h0d
                          · rcases h1cd' with h1c | h1d
                            · exact absurd (h0c.trans h1c.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                            · exact h3_ne_1 (h.trans h1d.symm)
                          · exact h3_ne_0 (h.trans h0d.symm)
                      have h3_0_or_6_or_5 : H'.Adj (C'.f 3) (C'.f 0) ∨ H'.Adj (C'.f 3) (C'.f 6) ∨ H'.Adj (C'.f 3) (C'.f 5) := by
                        by_contra hno; push Not at hno
                        have hsub3 : H'.neighborFinset (C'.f 3) ⊆ {C'.f 2, C'.f 4} := fun y hy => by
                          have h3y := (H'.mem_neighborFinset _ _).mp hy
                          by_cases hyC : y ∈ C'.verts
                          · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                            fin_cases t
                            · exact absurd h3y hno.1
                            · exact absurd h3y.symm hc13
                            · simp
                            · exact absurd h3y (H'.loopless.irrefl _)
                            · simp
                            · exact absurd h3y hno.2.2
                            · exact absurd h3y hno.2.1
                          · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                            rw [hw'_eq, Finset.mem_singleton] at hyR
                            exact absurd (hyR ▸ h3y.symm) hw3'
                        have hc := (Finset.card_le_card hsub3).trans Finset.card_le_two
                        rw [H'.card_neighborFinset_eq_degree] at hc; omega
                      rcases h3_0_or_6_or_5 with hc30 | hc36 | hc35
                      · exact h_dom_C' (C'.f 0) (C'.f 3) (C'.f 5) (C'.f 6) hC'cd
                          (by
                            have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hc56') (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hc60'.symm : G.Adj _ _)
                            have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hc30
                            convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
                          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                            fin_cases i
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23')))))
                            · exact Or.inr (Or.inl rfl)
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc34'.symm)))))
                            · exact Or.inr (Or.inr (Or.inl rfl))
                            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                      · exact h_dom_C' (C'.f 0) (C'.f 6) (C'.f 3) (C'.f 2) hC'cd
                          (h_conn_path4 _ _ _ _ hc60'.symm hc36.symm hc23'.symm)
                          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                            fin_cases i
                            · exact Or.inl rfl
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                            · exact Or.inr (Or.inr (Or.inl rfl))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc34'.symm))))))
                            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc56')))))
                            · exact Or.inr (Or.inl rfl))
                      · have h4_ne_1 : (C'.f 4).1 ≠ (C'.f 1).1 := fun h => by
                          have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
                        have h4_ne_0 : (C'.f 4).1 ≠ (C'.f 0).1 := fun h => by
                          have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
                        have h4deg3 : 3 ≤ H'.degree (C'.f 4) := by
                          rw [hH'deg]; apply hmin_C1' _ (C'.f 4).2 <;> intro h
                          · rcases hC'cd with h0c | h0d
                            · exact h4_ne_0 (h.trans h0c.symm)
                            · rcases h1cd' with h1c | h1d
                              · exact h4_ne_1 (h.trans h1c.symm)
                              · exact absurd (h0d.trans h1d.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                          · rcases hC'cd with h0c | h0d
                            · rcases h1cd' with h1c | h1d
                              · exact absurd (h0c.trans h1c.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                              · exact h4_ne_1 (h.trans h1d.symm)
                            · exact h4_ne_0 (h.trans h0d.symm)
                        have h4_0_or_2_or_6 : H'.Adj (C'.f 4) (C'.f 0) ∨ H'.Adj (C'.f 4) (C'.f 2) ∨ H'.Adj (C'.f 4) (C'.f 6) := by
                          by_contra hno; push Not at hno
                          have hsub4 : H'.neighborFinset (C'.f 4) ⊆ {C'.f 3, C'.f 5} := fun y hy => by
                            have h4y := (H'.mem_neighborFinset _ _).mp hy
                            by_cases hyC : y ∈ C'.verts
                            · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                              fin_cases t
                              · exact absurd h4y hno.1
                              · exact absurd h4y.symm hc14
                              · exact absurd h4y hno.2.1
                              · simp
                              · exact absurd h4y (H'.loopless.irrefl _)
                              · simp
                              · exact absurd h4y hno.2.2
                            · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                              rw [hw'_eq, Finset.mem_singleton] at hyR
                              exact absurd (hyR ▸ h4y.symm) hw4'
                          have hc := (Finset.card_le_card hsub4).trans Finset.card_le_two
                          rw [H'.card_neighborFinset_eq_degree] at hc; omega
                        rcases h4_0_or_2_or_6 with hc40 | hc42 | hc46
                        · exact h_dom_C' (C'.f 0) w' (C'.f 2) (C'.f 4) hC'cd
                            (by
                              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hw2') (Finset.mem_insert_self _ _) hw0'.symm
                              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hc40
                              convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
                            (Or.inr (Or.inl rfl)) (fun i => by
                              fin_cases i
                              · exact Or.inl rfl
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                              · exact Or.inr (Or.inr (Or.inl rfl))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23'.symm))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45'.symm))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
                        · exact h_dom_C' (C'.f 0) (C'.f 1) (C'.f 2) (C'.f 4) hC'cd
                            (h_conn_path4 _ _ _ _ hc01' hc12' hc42.symm)
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                              fin_cases i
                              · exact Or.inl rfl
                              · exact Or.inr (Or.inl rfl)
                              · exact Or.inr (Or.inr (Or.inl rfl))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23'.symm))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45'.symm))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
                        · exact h_dom_C' (C'.f 0) (C'.f 6) (C'.f 4) (C'.f 3) hC'cd
                            (h_conn_path4 _ _ _ _ hc60'.symm hc46.symm hc34'.symm)
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw0'))))) (fun i => by
                              fin_cases i
                              · exact Or.inl rfl
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc23'))))))
                              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                              · exact Or.inr (Or.inr (Or.inl rfl))
                              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc45'.symm))))))
                              · exact Or.inr (Or.inl rfl))
            rcases hw25 with hw2 | hw5
            · exact handle_w02 C7 hC7cd rfl hw0 hw2 hw1 hw3 hw4 hw6
            · -- Reverse C7 (fixing C7.f 0)!
              let C7r : CycleVec H' 7 :=
                { hm := by omega
                  f := fun t => C7.f ⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩
                  inj := fun x y hxy => Fin.ext (by
                    have h := congrArg Fin.val (C7.inj hxy); dsimp at h
                    have hx := x.2; have hy := y.2; omega)
                  adj := fun t => by
                    have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 ∨ t.1 = 6 := by have := t.2; omega
                    rcases hcases with ht | ht | ht | ht | ht | ht | ht
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc60.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc56.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc45.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc34.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc23.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc12.symm
                    · have h1 : (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 := Fin.ext (by simp [ht])
                      have h2 : (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 := Fin.ext (by simp [ht])
                      rw [h1, h2]; exact hc01.symm }
              have hC7r_verts : C7r.verts = C7.verts := by
                ext z0; simp only [CycleVec.mem_verts]
                constructor
                · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
                · rintro ⟨i, hi⟩; exact ⟨⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩, by
                    dsimp [C7r]; have heq : (⟨(7 - (7 - i.1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = i := by fin_cases i <;> rfl
                    rw [heq]; exact hi⟩
              exact handle_w02 C7r (by simpa [C7r] using hC7cd) hC7r_verts (by simpa [C7r] using hw0) (by simpa [C7r] using hw5)
                (by simpa [C7r] using hw6) (by simpa [C7r] using hw4) (by simpa [C7r] using hw3) (by simpa [C7r] using hw1)
      · -- ¬ w' ~ C7.f 0, ¬ w' ~ C7.f 1, ¬ w' ~ C7.f 6 ⇒ N(w') = {2, 4} ∨ {2, 5} ∨ {3, 5}!
        have hw_2345 : (H'.Adj w' (C7.f 2) ∧ H'.Adj w' (C7.f 4)) ∨
            (H'.Adj w' (C7.f 2) ∧ H'.Adj w' (C7.f 5)) ∨
            (H'.Adj w' (C7.f 3) ∧ H'.Adj w' (C7.f 5)) := by
          have hw_sub' : H'.neighborFinset w' ⊆ {C7.f 2, C7.f 3, C7.f 4, C7.f 5} := fun y hy => by
            obtain ⟨t, rfl⟩ := C7.mem_verts.mp (hw'_sub hy)
            have hwy := (H'.mem_neighborFinset w' _).mp hy
            fin_cases t
            · exact absurd hwy hw0
            · exact absurd hwy hw1
            · simp
            · simp
            · simp
            · simp
            · exact absurd hwy hw6
          have h23_not : ¬ (H'.Adj w' (C7.f 2) ∧ H'.Adj w' (C7.f 3)) := fun ⟨h2, h3⟩ => h_no_consec7 2 ⟨h2, h3⟩
          have h34_not : ¬ (H'.Adj w' (C7.f 3) ∧ H'.Adj w' (C7.f 4)) := fun ⟨h3, h4⟩ => h_no_consec7 3 ⟨h3, h4⟩
          have h45_not : ¬ (H'.Adj w' (C7.f 4) ∧ H'.Adj w' (C7.f 5)) := fun ⟨h4, h5⟩ => h_no_consec7 4 ⟨h4, h5⟩
          have hdw := hH'deg2 w'
          rw [← H'.card_neighborFinset_eq_degree] at hdw
          by_cases h2 : H'.Adj w' (C7.f 2)
          · by_cases h4 : H'.Adj w' (C7.f 4)
            · exact Or.inl ⟨h2, h4⟩
            · by_cases h5 : H'.Adj w' (C7.f 5)
              · exact Or.inr (Or.inl ⟨h2, h5⟩)
              · exfalso
                have hsub1 : H'.neighborFinset w' ⊆ {C7.f 2} := fun y hy => by
                  have hy' := hw_sub' hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                  rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                  rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd ⟨h2, hwy⟩ h23_not
                  rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy h4
                  rw [Finset.mem_singleton.mp hy3] at hwy; exact absurd hwy h5
                have hc := (Finset.card_le_card hsub1).trans (by simp : ({C7.f 2} : Finset _).card ≤ 1); omega
          · by_cases h3 : H'.Adj w' (C7.f 3)
            · by_cases h5 : H'.Adj w' (C7.f 5)
              · exact Or.inr (Or.inr ⟨h3, h5⟩)
              · exfalso
                have hsub1 : H'.neighborFinset w' ⊆ {C7.f 3} := fun y hy => by
                  have hy' := hw_sub' hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                  rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy h2
                  rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                  rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd ⟨h3, hwy⟩ h34_not
                  rw [Finset.mem_singleton.mp hy3] at hwy; exact absurd hwy h5
                have hc := (Finset.card_le_card hsub1).trans (by simp : ({C7.f 3} : Finset _).card ≤ 1); omega
            · exfalso
              have hsub45 : H'.neighborFinset w' ⊆ {C7.f 4, C7.f 5} := fun y hy => by
                have hy' := hw_sub' hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy h2
                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy h3
                exact hy2
              have h4 : H'.Adj w' (C7.f 4) := by
                by_contra hno4
                have hsub5 : H'.neighborFinset w' ⊆ {C7.f 5} := fun y hy => by
                  have hy' := hsub45 hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                  rcases Finset.mem_insert.mp hy' with rfl | hy2; exact absurd hwy hno4; exact hy2
                have hc := (Finset.card_le_card hsub5).trans (by simp : ({C7.f 5} : Finset _).card ≤ 1); omega
              have hsub4 : H'.neighborFinset w' ⊆ {C7.f 4} := fun y hy => by
                have hy' := hsub45 hy; have hwy := (H'.mem_neighborFinset w' y).mp hy
                rcases Finset.mem_insert.mp hy' with rfl | hy2; simp
                rw [Finset.mem_singleton.mp hy2] at hwy; exact absurd ⟨h4, hwy⟩ h45_not
              have hc := (Finset.card_le_card hsub4).trans (by simp : ({C7.f 4} : Finset _).card ≤ 1); omega
        have handle_w24 : ∀ (C' : CycleVec H' 7), (C'.f 0).1 = c ∨ (C'.f 0).1 = d →
            C'.verts = C7.verts → H'.Adj w' (C'.f 2) → H'.Adj w' (C'.f 4) →
            ¬ H'.Adj w' (C'.f 0) → ¬ H'.Adj w' (C'.f 1) → ¬ H'.Adj w' (C'.f 3) → ¬ H'.Adj w' (C'.f 5) → ¬ H'.Adj w' (C'.f 6) →
            IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun C' hC'cd hveq hw2' hw4' hw0' hw1' hw3' hw5' hw6' => by
          have hc01' : H'.Adj (C'.f 0) (C'.f 1) := C'.adj 0
          have hc12' : H'.Adj (C'.f 1) (C'.f 2) := C'.adj 1
          have hc23' : H'.Adj (C'.f 2) (C'.f 3) := C'.adj 2
          have hc34' : H'.Adj (C'.f 3) (C'.f 4) := C'.adj 3
          have hc45' : H'.Adj (C'.f 4) (C'.f 5) := C'.adj 4
          have hc56' : H'.Adj (C'.f 5) (C'.f 6) := C'.adj 5
          have hc60' : H'.Adj (C'.f 6) (C'.f 0) := C'.adj 6
          have h_dom_C' : ∀ x0 x1 x2 x3 : (C1' : Set V),
              ((x0).1 = c ∨ (x0).1 = d) → IsConnectedSet G {x0.1, x1.1, x2.1, x3.1} →
              (H'.Adj w' x0 ∨ H'.Adj w' x1 ∨ H'.Adj w' x2 ∨ H'.Adj w' x3) →
              (∀ i : Fin 7, C'.f i = x0 ∨ C'.f i = x1 ∨ C'.f i = x2 ∨ C'.f i = x3 ∨
                H'.Adj (C'.f i) x0 ∨ H'.Adj (C'.f i) x1 ∨ H'.Adj (C'.f i) x2 ∨ H'.Adj (C'.f i) x3) →
              IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hconn hwdom hcdom => by
            refine h_conn4 x0.1 x1.1 x2.1 x3.1 x0.2 x1.2 x2.2 x3.2
              (hx0.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)) hconn (fun v hv => ?_)
            by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
            · rw [show v = w'.1 from congrArg Subtype.val hvw]
              rcases hwdom with h | h | h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                rw [hveq]; by_contra hnot
                have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
              obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
              rw [show v = (C'.f t).1 from congrArg Subtype.val ht.symm]
              rcases hcdom t with h | h | h | h | h | h | h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (Or.inl (congrArg Subtype.val h))
              · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          have hc31 : ¬ H'.Adj (C'.f 3) (C'.f 1) := fun h => by
            let g : Fin 8 → (C1' : Set V) := ![C'.f 0, C'.f 1, C'.f 3, C'.f 2, w', C'.f 4, C'.f 5, C'.f 6]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl
                      | exact absurd (by subst hxy; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                      | (have := congrArg Fin.val (C'.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hc01' | exact h.symm | exact hc23'.symm | exact hw2'.symm | exact hw4' | exact hc45' | exact hc56'
            exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
          have hc35 : ¬ H'.Adj (C'.f 3) (C'.f 5) := fun h => by
            let g : Fin 8 → (C1' : Set V) := ![C'.f 0, C'.f 1, C'.f 2, w', C'.f 4, C'.f 3, C'.f 5, C'.f 6]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl
                      | exact absurd (by subst hxy; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                      | (have := congrArg Fin.val (C'.inj hxy); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hc01' | exact hc12' | exact hw2'.symm | exact hw4' | exact hc34'.symm | exact h | exact hc56'
            exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
          by_cases hc30 : H'.Adj (C'.f 3) (C'.f 0)
          · exact h_dom_C' (C'.f 0) (C'.f 3) (C'.f 2) (C'.f 4) hC'cd
              (by
                have hc30G : G.Adj (C'.f 3).1 (C'.f 0).1 := hc30
                have hc23G : G.Adj (C'.f 3).1 (C'.f 2).1 := hc23'.symm
                have hc34G : G.Adj (C'.f 3).1 (C'.f 4).1 := hc34'
                convert h_conn_star4 (C'.f 3).1 (C'.f 0).1 (C'.f 2).1 (C'.f 4).1 hc30G hc23G hc34G using 1
                ext z0; simp [or_comm, or_left_comm, or_assoc])
              (Or.inr (Or.inr (Or.inl hw2'))) (fun i => by
                fin_cases i
                · exact Or.inl rfl
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc01'.symm))))
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45'.symm))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
          · by_cases hc36 : H'.Adj (C'.f 3) (C'.f 6)
            · exact Or.inl (by
                let g : Fin 8 → V := ![ (C'.f 0).1, (C'.f 1).1, (C'.f 2).1, w'.1, (C'.f 4).1, (C'.f 5).1, (C'.f 6).1, (C'.f 3).1 ]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl
                          | exact absurd (by have hsub := Subtype.ext hxy; subst hsub; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                          | (have := congrArg Fin.val (C'.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hc01' | exact hc12' | exact hw2'.symm | exact hw4' | exact hc45' | exact hc56' | exact hc36.symm
                let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
                have hverts : ∀ i : Fin 8, Q.f i ∈ C1' := by
                  intro i; fin_cases i <;> first | exact (C'.f _).2 | exact w'.2
                have hsurj : ∀ v ∈ C1', ∃ i, Q.f i = v := by
                  intro v hv
                  by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                  · exact ⟨3, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
                  · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                      rw [hveq]; by_contra hnot
                      have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                      rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                    obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                    have htv : (C'.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩
                have hstart : Q.f 0 = (C'.f 0).1 := rfl
                exact h_tr_of_hp (C'.f 0).1 (C'.f 0).2 hC'cd ⟨Q, hverts, hsurj, hstart⟩)
            · -- C'.f 3 has deg 2 (only C'.f 2, C'.f 4) ⇒ C'.f 3 ∈ {c, d} (≠ C'.f 0) ⇒ C'.f 1 has deg ≥ 3!
              have h3cd' : (C'.f 3).1 = c ∨ (C'.f 3).1 = d := by
                by_contra hno; push Not at hno
                have h3 := hmin_C1' (C'.f 3).1 (C'.f 3).2 hno.1 hno.2
                rw [← hH'deg] at h3
                have hsub3 : H'.neighborFinset (C'.f 3) ⊆ {C'.f 2, C'.f 4} := fun y hy => by
                  have h3y := (H'.mem_neighborFinset _ _).mp hy
                  by_cases hyC : y ∈ C'.verts
                  · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                    fin_cases t
                    · exact absurd h3y hc30
                    · exact absurd h3y hc31
                    · simp
                    · exact absurd h3y (H'.loopless.irrefl _)
                    · simp
                    · exact absurd h3y hc35
                    · exact absurd h3y hc36
                  · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                    rw [hw'_eq, Finset.mem_singleton] at hyR; exact absurd (hyR ▸ h3y.symm) hw3'
                have hc := (Finset.card_le_card hsub3).trans Finset.card_le_two
                rw [H'.card_neighborFinset_eq_degree] at hc; omega
              have h1_ne_0 : (C'.f 1).1 ≠ (C'.f 0).1 := fun h => by have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
              have h1_ne_3 : (C'.f 1).1 ≠ (C'.f 3).1 := fun h => by have := congrArg Fin.val (C'.inj (Subtype.ext h)); simp at this
              have h1deg3 : 3 ≤ H'.degree (C'.f 1) := by
                rw [hH'deg]; apply hmin_C1' _ (C'.f 1).2 <;> intro h
                · rcases hC'cd with h0c | h0d
                  · exact h1_ne_0 (h.trans h0c.symm)
                  · rcases h3cd' with h3c | h3d
                    · exact h1_ne_3 (h.trans h3c.symm)
                    · exact absurd (h0d.trans h3d.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                · rcases hC'cd with h0c | h0d
                  · rcases h3cd' with h3c | h3d
                    · exact absurd (h0c.trans h3c.symm) (fun h' => by have := congrArg Fin.val (C'.inj (Subtype.ext h')); simp at this)
                    · exact h1_ne_3 (h.trans h3d.symm)
                  · exact h1_ne_0 (h.trans h0d.symm)
              have hc16 : ¬ H'.Adj (C'.f 1) (C'.f 6) := fun h => by
                let g : Fin 8 → (C1' : Set V) := ![C'.f 0, C'.f 1, C'.f 6, C'.f 5, C'.f 4, C'.f 3, C'.f 2, w']
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl
                          | exact absurd (by subst hxy; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                          | (have := congrArg Fin.val (C'.inj hxy); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hc01' | exact h | exact hc56'.symm | exact hc45'.symm | exact hc34'.symm | exact hc23'.symm | exact hw2'.symm
                exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
              have hc15 : ¬ H'.Adj (C'.f 1) (C'.f 5) := fun h => by
                let g : Fin 8 → (C1' : Set V) := ![C'.f 0, C'.f 6, C'.f 5, C'.f 1, C'.f 2, w', C'.f 4, C'.f 3]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl
                          | exact absurd (by subst hxy; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not
                          | (have := congrArg Fin.val (C'.inj hxy); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, H'.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hc60'.symm | exact hc56'.symm | exact h.symm | exact hc12' | exact hw2'.symm | exact hw4' | exact hc34'.symm
                exact absurd (hmaxH 7 ⟨g, hginj, hgadj⟩) (by omega)
              have hc14 : H'.Adj (C'.f 1) (C'.f 4) := by
                by_contra hno14
                have hsub1 : H'.neighborFinset (C'.f 1) ⊆ {C'.f 0, C'.f 2} := fun y hy => by
                  have h1y := (H'.mem_neighborFinset _ _).mp hy
                  by_cases hyC : y ∈ C'.verts
                  · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                    fin_cases t
                    · simp
                    · exact absurd h1y (H'.loopless.irrefl _)
                    · simp
                    · exact absurd h1y.symm hc31
                    · exact absurd h1y hno14
                    · exact absurd h1y hc15
                    · exact absurd h1y hc16
                  · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                    rw [hw'_eq, Finset.mem_singleton] at hyR; exact absurd (hyR ▸ h1y.symm) hw1'
                have hc := (Finset.card_le_card hsub1).trans Finset.card_le_two
                rw [H'.card_neighborFinset_eq_degree] at hc; omega
              exact h_dom_C' (C'.f 0) (C'.f 1) (C'.f 2) (C'.f 4) hC'cd
                (by
                  have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hc12') (Finset.mem_insert_self _ _) hc14.symm
                  have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hc01'
                  convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
                (Or.inr (Or.inr (Or.inl hw2'))) (fun i => by
                  fin_cases i
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc23'.symm))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc45'.symm))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
        rcases hw_2345 with ⟨hw2, hw4⟩ | ⟨hw2, hw5⟩ | ⟨hw3, hw5⟩
        · exact handle_w24 C7 hC7cd rfl hw2 hw4 hw0 hw1 (fun h => h_no_consec7 3 ⟨h, hw4⟩) (fun h => h_no_consec7 4 ⟨hw4, h⟩) hw6
        · -- w' ~ C7.f 2, C7.f 5! Look at C7.f 1 vs C7.f 6 (at least one ≠ c, ≠ d ⇒ deg ≥ 3)!
          have h_w25_side : ∀ (C' : CycleVec H' 7), (C'.f 0).1 = c ∨ (C'.f 0).1 = d →
              C'.verts = C7.verts → H'.Adj w' (C'.f 2) → H'.Adj w' (C'.f 5) →
              ¬ H'.Adj w' (C'.f 0) → ¬ H'.Adj w' (C'.f 1) → ¬ H'.Adj w' (C'.f 6) →
              3 ≤ H'.degree (C'.f 1) → IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun C' hC'cd hveq hw2' hw5' hw0' hw1' hw6' h1d3 => by
            have hc01' : H'.Adj (C'.f 0) (C'.f 1) := C'.adj 0
            have hc12' : H'.Adj (C'.f 1) (C'.f 2) := C'.adj 1
            have hc23' : H'.Adj (C'.f 2) (C'.f 3) := C'.adj 2
            have hc34' : H'.Adj (C'.f 3) (C'.f 4) := C'.adj 3
            have hc45' : H'.Adj (C'.f 4) (C'.f 5) := C'.adj 4
            have hc56' : H'.Adj (C'.f 5) (C'.f 6) := C'.adj 5
            have hc60' : H'.Adj (C'.f 6) (C'.f 0) := C'.adj 6
            by_cases hc13 : H'.Adj (C'.f 1) (C'.f 3)
            · let g : Fin 8 → V := ![ (C'.f 0).1, (C'.f 6).1, (C'.f 5).1, w'.1, (C'.f 2).1, (C'.f 1).1, (C'.f 3).1, (C'.f 4).1 ]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | exact absurd (by have hsub := Subtype.ext hxy; subst hsub; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not | (have := congrArg Fin.val (C'.inj (Subtype.ext hxy)); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact hc60'.symm | exact hc56'.symm | exact hw5'.symm | exact hw2' | exact hc12'.symm | exact hc13 | exact hc34'
              let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
              exact Or.inl (h_tr_of_hp (C'.f 0).1 (C'.f 0).2 hC'cd ⟨Q, fun i => by fin_cases i <;> first | exact (C'.f _).2 | exact w'.2, fun v hv => by
                by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                · exact ⟨3, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
                · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                    rw [hveq]; by_contra hnot
                    have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                    rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                  obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                  have htv : (C'.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩, rfl⟩)
            · by_cases hc14 : H'.Adj (C'.f 1) (C'.f 4)
              · let g : Fin 8 → V := ![ (C'.f 0).1, (C'.f 6).1, (C'.f 5).1, w'.1, (C'.f 2).1, (C'.f 3).1, (C'.f 4).1, (C'.f 1).1 ]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | exact absurd (by have hsub := Subtype.ext hxy; subst hsub; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not | (have := congrArg Fin.val (C'.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hc60'.symm | exact hc56'.symm | exact hw5'.symm | exact hw2' | exact hc23' | exact hc34' | exact hc14.symm
                let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
                exact Or.inl (h_tr_of_hp (C'.f 0).1 (C'.f 0).2 hC'cd ⟨Q, fun i => by fin_cases i <;> first | exact (C'.f _).2 | exact w'.2, fun v hv => by
                  by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                  · exact ⟨3, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
                  · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                      rw [hveq]; by_contra hnot
                      have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                      rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                    obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                    have htv : (C'.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩, rfl⟩)
              · by_cases hc16 : H'.Adj (C'.f 1) (C'.f 6)
                · let g : Fin 8 → V := ![ (C'.f 0).1, (C'.f 1).1, (C'.f 6).1, (C'.f 5).1, w'.1, (C'.f 2).1, (C'.f 3).1, (C'.f 4).1 ]
                  have hginj : Function.Injective g := fun x y hxy => by
                    fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                      first | rfl | exact absurd (by have hsub := Subtype.ext hxy; subst hsub; rw [← hveq]; exact C'.mem_verts.mpr ⟨_, rfl⟩) hw'_not | (have := congrArg Fin.val (C'.inj (Subtype.ext hxy)); dsimp at this; omega)
                  have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                    fin_cases t <;> first | exact hc01' | exact hc16 | exact hc56'.symm | exact hw5'.symm | exact hw2' | exact hc23' | exact hc34'
                  let Q : PathVec G 7 := ⟨g, hginj, hgadj⟩
                  exact Or.inl (h_tr_of_hp (C'.f 0).1 (C'.f 0).2 hC'cd ⟨Q, fun i => by fin_cases i <;> first | exact (C'.f _).2 | exact w'.2, fun v hv => by
                    by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                    · exact ⟨4, by dsimp [Q, g]; exact congrArg Subtype.val hvw.symm⟩
                    · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                        rw [hveq]; by_contra hnot
                        have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                        rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                      obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                      have htv : (C'.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
                · have hc15 : H'.Adj (C'.f 1) (C'.f 5) := by
                    by_contra hno15
                    have hsub1 : H'.neighborFinset (C'.f 1) ⊆ {C'.f 0, C'.f 2} := fun y hy => by
                      have h1y := (H'.mem_neighborFinset _ _).mp hy
                      by_cases hyC : y ∈ C'.verts
                      · obtain ⟨t, rfl⟩ := C'.mem_verts.mp hyC
                        fin_cases t
                        · simp
                        · exact absurd h1y (H'.loopless.irrefl _)
                        · simp
                        · exact absurd h1y hc13
                        · exact absurd h1y hc14
                        · exact absurd h1y hno15
                        · exact absurd h1y hc16
                      · have hyR : y ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hveq ▸ hyC⟩
                        rw [hw'_eq, Finset.mem_singleton] at hyR; exact absurd (hyR ▸ h1y.symm) hw1'
                    have hc := (Finset.card_le_card hsub1).trans Finset.card_le_two
                    rw [H'.card_neighborFinset_eq_degree] at hc; omega
                  refine h_conn4 (C'.f 0).1 (C'.f 1).1 (C'.f 5).1 (C'.f 4).1 (C'.f 0).2 (C'.f 1).2 (C'.f 5).2 (C'.f 4).2
                    (hC'cd.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp))
                    (h_conn_path4 _ _ _ _ hc01' hc15 hc45'.symm) (fun v hv => by
                      by_cases hvw : (⟨v, hv⟩ : (C1' : Set V)) = w'
                      · rw [show v = w'.1 from congrArg Subtype.val hvw]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw5'))))))
                      · have hvC' : (⟨v, hv⟩ : (C1' : Set V)) ∈ C'.verts := by
                          rw [hveq]; by_contra hnot
                          have hm : (⟨v, hv⟩ : (C1' : Set V)) ∈ R7 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
                          rw [hw'_eq, Finset.mem_singleton] at hm; exact hvw hm
                        obtain ⟨t, ht⟩ := C'.mem_verts.mp hvC'
                        rw [show v = (C'.f t).1 from congrArg Subtype.val ht.symm]
                        fin_cases t
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc12'.symm)))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc34'))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · exact Or.inr (Or.inr (Or.inl rfl))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc60')))))
          by_cases h1deg : 3 ≤ H'.degree (C7.f 1)
          · exact h_w25_side C7 hC7cd rfl hw2 hw5 hw0 hw1 hw6 h1deg
          · have h6deg : 3 ≤ H'.degree (C7.f 6) := by
              have h1_eq2 : (C7.f 1).1 = c ∨ (C7.f 1).1 = d := by
                by_contra hno; push Not at hno
                have := hmin_C1' (C7.f 1).1 (C7.f 1).2 hno.1 hno.2; rw [← hH'deg] at this; omega
              have h6_ne_0 : (C7.f 6).1 ≠ (C7.f 0).1 := fun h => by have := congrArg Fin.val (C7.inj (Subtype.ext h)); simp at this
              have h6_ne_1 : (C7.f 6).1 ≠ (C7.f 1).1 := fun h => by have := congrArg Fin.val (C7.inj (Subtype.ext h)); simp at this
              rw [hH'deg]; apply hmin_C1' _ (C7.f 6).2 <;> intro h
              · rcases hC7cd with h0c | h0d
                · exact h6_ne_0 (h.trans h0c.symm)
                · rcases h1_eq2 with h1c | h1d
                  · exact h6_ne_1 (h.trans h1c.symm)
                  · exact absurd (h0d.trans h1d.symm) (fun h' => by have := congrArg Fin.val (C7.inj (Subtype.ext h')); simp at this)
              · rcases hC7cd with h0c | h0d
                · rcases h1_eq2 with h1c | h1d
                  · exact absurd (h0c.trans h1c.symm) (fun h' => by have := congrArg Fin.val (C7.inj (Subtype.ext h')); simp at this)
                  · exact h6_ne_1 (h.trans h1d.symm)
                · exact h6_ne_0 (h.trans h0d.symm)
            let C7r : CycleVec H' 7 :=
              { hm := by omega
                f := fun t => C7.f ⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩
                inj := fun x y hxy => Fin.ext (by
                  have h := congrArg Fin.val (C7.inj hxy); dsimp at h
                  have hx := x.2; have hy := y.2; omega)
                adj := fun t => by
                  have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 ∨ t.1 = 6 := by have := t.2; omega
                  rcases hcases with ht | ht | ht | ht | ht | ht | ht
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 from Fin.ext (by simp [ht])]; exact hc60.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 from Fin.ext (by simp [ht])]; exact hc56.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 from Fin.ext (by simp [ht])]; exact hc45.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 from Fin.ext (by simp [ht])]; exact hc34.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 from Fin.ext (by simp [ht])]; exact hc23.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 from Fin.ext (by simp [ht])]; exact hc12.symm
                  · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 from Fin.ext (by simp [ht]),
                        show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 from Fin.ext (by simp [ht])]; exact hc01.symm }
            have hC7r_verts : C7r.verts = C7.verts := by
              ext z0; simp only [CycleVec.mem_verts]
              constructor
              · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
              · rintro ⟨i, hi⟩; exact ⟨⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩, by
                  dsimp [C7r]; have heq : (⟨(7 - (7 - i.1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = i := by fin_cases i <;> rfl
                  rw [heq]; exact hi⟩
            exact h_w25_side C7r (by simpa [C7r] using hC7cd) hC7r_verts (by simpa [C7r] using hw5) (by simpa [C7r] using hw2)
              (by simpa [C7r] using hw0) (by simpa [C7r] using hw6) (by simpa [C7r] using hw1) (by
                have h16 : C7r.f 1 = C7.f 6 := by simpa [C7r]
                rw [h16]; exact h6deg)
        · -- w' ~ C7.f 3, C7.f 5 ⇒ handle_w24 on C7.reverse!
          let C7r : CycleVec H' 7 :=
            { hm := by omega
              f := fun t => C7.f ⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩
              inj := fun x y hxy => Fin.ext (by
                have h := congrArg Fin.val (C7.inj hxy); dsimp at h
                have hx := x.2; have hy := y.2; omega)
              adj := fun t => by
                have hcases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 ∨ t.1 = 6 := by have := t.2; omega
                rcases hcases with ht | ht | ht | ht | ht | ht | ht
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 from Fin.ext (by simp [ht])]; exact hc60.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 6 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 from Fin.ext (by simp [ht])]; exact hc56.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 5 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 from Fin.ext (by simp [ht])]; exact hc45.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 4 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 from Fin.ext (by simp [ht])]; exact hc34.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 3 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 from Fin.ext (by simp [ht])]; exact hc23.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 2 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 from Fin.ext (by simp [ht])]; exact hc12.symm
                · rw [show (⟨(7 - t.1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 1 from Fin.ext (by simp [ht]),
                      show (⟨(7 - (t.1 + 1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 from Fin.ext (by simp [ht])]; exact hc01.symm }
          have hC7r_verts : C7r.verts = C7.verts := by
            ext z0; simp only [CycleVec.mem_verts]
            constructor
            · rintro ⟨i, hi⟩; exact ⟨_, hi⟩
            · rintro ⟨i, hi⟩; exact ⟨⟨(7 - i.1) % 7, Nat.mod_lt _ (by omega)⟩, by
                dsimp [C7r]; have heq : (⟨(7 - (7 - i.1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = i := by fin_cases i <;> rfl
                rw [heq]; exact hi⟩
          exact handle_w24 C7r (by simpa [C7r] using hC7cd) hC7r_verts (by simpa [C7r] using hw5) (by simpa [C7r] using hw3)
            (by simpa [C7r] using hw0) (by simpa [C7r] using hw6) (fun h => h_no_consec7 3 ⟨hw3, by simpa [C7r, nextIdx] using h⟩)
            (fun h => h_no_consec7 2 ⟨by simpa [C7r, nextIdx] using h, hw3⟩) (by simpa [C7r] using hw1)


set_option maxHeartbeats 1200000 in
private lemma m0_1_n12_twin_k6_noncyc
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k) (hk6eq : k = 6)
    (Q6 : PathVec (G.induce (C1' : Set V)) 6)
    (hQ6_no : ∀ y : (C1' : Set V), y ∉ Set.range Q6.f → ¬ (G.induce (C1' : Set V)).Adj (Q6.f 0) y ∧ ¬ (G.induce (C1' : Set V)).Adj (Q6.f 6) y)
    (h06_not : ¬ (G.induce (C1' : Set V)).Adj (Q6.f 0) (Q6.f 6))
    (hQ0cd : (Q6.f 0).1 = c ∨ (Q6.f 0).1 = d) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  let R6 := Finset.univ \ Finset.univ.image Q6.f
  have hR6card : R6.card = 1 := by
    have hc : (Finset.univ.image Q6.f).card = 7 := by rw [Finset.card_image_of_injective _ Q6.inj, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hH'card, hc]
  obtain ⟨w6, hw6_eq⟩ := Finset.card_eq_one.mp hR6card
  have hw6_not : w6 ∉ Set.range Q6.f := fun ⟨t, ht⟩ => by
    have hm : w6 ∈ R6 := hw6_eq ▸ Finset.mem_singleton_self w6
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)
  have hQ6surj : ∀ y : (C1' : Set V), y = w6 ∨ ∃ i : Fin 7, Q6.f i = y := fun y => by
    by_cases hy : y ∈ Set.range Q6.f
    · exact Or.inr hy
    · have hm : y ∈ R6 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact hy ⟨t, ht⟩⟩
      rw [hw6_eq, Finset.mem_singleton] at hm; exact Or.inl hm
  have hq01 : H'.Adj (Q6.f 0) (Q6.f 1) := Q6.adj 0
  have hq12 : H'.Adj (Q6.f 1) (Q6.f 2) := Q6.adj 1
  have hq23 : H'.Adj (Q6.f 2) (Q6.f 3) := Q6.adj 2
  have hq34 : H'.Adj (Q6.f 3) (Q6.f 4) := Q6.adj 3
  have hq45 : H'.Adj (Q6.f 4) (Q6.f 5) := Q6.adj 4
  have hq56 : H'.Adj (Q6.f 5) (Q6.f 6) := Q6.adj 5
  have hQ0_deg2 : H'.degree (Q6.f 0) = 2 := by
    rcases hQ0cd with h0c | h0d
    · rw [show Q6.f 0 = ⟨c, hcC⟩ from Subtype.ext h0c]; exact hc_eq2
    · rw [show Q6.f 0 = ⟨d, hdC⟩ from Subtype.ext h0d]; exact hd_eq2
  have hQ0_sub : H'.neighborFinset (Q6.f 0) ⊆ {Q6.f 1, Q6.f 2, Q6.f 3, Q6.f 4, Q6.f 5} := fun y hy => by
    have h0y := (H'.mem_neighborFinset _ _).mp hy
    rcases hQ6surj y with rfl | ⟨t, rfl⟩
    · exact absurd h0y (hQ6_no y hw6_not).1
    · fin_cases t
      · exact absurd h0y (H'.loopless.irrefl _)
      · simp
      · simp
      · simp
      · simp
      · simp
      · exact absurd h0y h06_not
  have hQ0_hit2345 : H'.Adj (Q6.f 0) (Q6.f 2) ∨ H'.Adj (Q6.f 0) (Q6.f 3) ∨
      H'.Adj (Q6.f 0) (Q6.f 4) ∨ H'.Adj (Q6.f 0) (Q6.f 5) := by
    by_contra hno; push Not at hno
    have hsub1 : H'.neighborFinset (Q6.f 0) ⊆ {Q6.f 1} := fun y hy => by
      have hy' := hQ0_sub hy; have h0y := (H'.mem_neighborFinset _ _).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y hno.1
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h0y hno.2.1
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd h0y hno.2.2.1
      rw [Finset.mem_singleton.mp hy4] at h0y; exact absurd h0y hno.2.2.2
    have hc := (Finset.card_le_card hsub1).trans (by simp : ({Q6.f 1} : Finset _).card ≤ 1)
    rw [H'.card_neighborFinset_eq_degree] at hc; omega
  have hw6_sub : H'.neighborFinset w6 ⊆ {Q6.f 1, Q6.f 2, Q6.f 3, Q6.f 4, Q6.f 5} := fun y hy => by
    have hwy := (H'.mem_neighborFinset w6 y).mp hy
    rcases hQ6surj y with rfl | ⟨t, rfl⟩
    · exact absurd hwy (H'.loopless.irrefl _)
    · fin_cases t
      · exact absurd hwy.symm (hQ6_no w6 hw6_not).1
      · simp
      · simp
      · simp
      · simp
      · simp
      · exact absurd hwy.symm (hQ6_no w6 hw6_not).2
  have hw6_234 : H'.Adj w6 (Q6.f 2) ∨ H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4) ∨ (H'.Adj w6 (Q6.f 1) ∧ H'.Adj w6 (Q6.f 5)) := by
    by_cases h2 : H'.Adj w6 (Q6.f 2); exact Or.inl h2
    by_cases h3 : H'.Adj w6 (Q6.f 3); exact Or.inr (Or.inl h3)
    by_cases h4 : H'.Adj w6 (Q6.f 4); exact Or.inr (Or.inr (Or.inl h4))
    have hsub15 : H'.neighborFinset w6 ⊆ {Q6.f 1, Q6.f 5} := fun y hy => by
      have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy h2
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy h3
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy h4
      rw [Finset.mem_singleton.mp hy4]; simp
    have h1 : H'.Adj w6 (Q6.f 1) := by
      by_contra hno1
      have hsub5 : H'.neighborFinset w6 ⊆ {Q6.f 5} := fun y hy => by
        have hy' := hsub15 hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
        rcases Finset.mem_insert.mp hy' with rfl | hy2; exact absurd hwy hno1; exact hy2
      have hc := (Finset.card_le_card hsub5).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
      rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
    have h5 : H'.Adj w6 (Q6.f 5) := by
      by_contra hno5
      have hsub1 : H'.neighborFinset w6 ⊆ {Q6.f 1} := fun y hy => by
        have hy' := hsub15 hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
        rcases Finset.mem_insert.mp hy' with rfl | hy2; simp
        rw [Finset.mem_singleton.mp hy2] at hwy; exact absurd hwy hno5
      have hc := (Finset.card_le_card hsub1).trans (by simp : ({Q6.f 1} : Finset _).card ≤ 1)
      rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
    exact Or.inr (Or.inr (Or.inr ⟨h1, h5⟩))
  have hw6_345 : H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4) ∨ H'.Adj w6 (Q6.f 5) := by
    by_cases h3 : H'.Adj w6 (Q6.f 3); exact Or.inl h3
    by_cases h4 : H'.Adj w6 (Q6.f 4); exact Or.inr (Or.inl h4)
    by_cases h5 : H'.Adj w6 (Q6.f 5); exact Or.inr (Or.inr h5)
    exfalso
    have hno12 : ¬ (H'.Adj w6 (Q6.f 1) ∧ H'.Adj w6 (Q6.f 2)) := fun ⟨h1, h2⟩ =>
      max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨1, by omega⟩ h1 h2
    have hsub12 : H'.neighborFinset w6 ⊆ {Q6.f 1, Q6.f 2} := fun y hy => by
      have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy h3
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy h4
      rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy h5
    by_cases h1 : H'.Adj w6 (Q6.f 1)
    · have hsub1 : H'.neighborFinset w6 ⊆ {Q6.f 1} := fun y hy => by
        have hy' := hsub12 hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
        rcases Finset.mem_insert.mp hy' with rfl | hy2; simp
        rw [Finset.mem_singleton.mp hy2] at hwy; exact absurd ⟨h1, hwy⟩ hno12
      have hc := (Finset.card_le_card hsub1).trans (by simp : ({Q6.f 1} : Finset _).card ≤ 1)
      rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
    · have hsub2 : H'.neighborFinset w6 ⊆ {Q6.f 2} := fun y hy => by
        have hy' := hsub12 hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
        rcases Finset.mem_insert.mp hy' with rfl | hy2; exact absurd hwy h1; exact hy2
      have hc := (Finset.card_le_card hsub2).trans (by simp : ({Q6.f 2} : Finset _).card ≤ 1)
      rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
  have hQ_dom : ∀ x0 x1 x2 x3 : (C1' : Set V),
      ((x0).1 = c ∨ (x0).1 = d) → IsConnectedSet G {x0.1, x1.1, x2.1, x3.1} →
      (H'.Adj w6 x0 ∨ H'.Adj w6 x1 ∨ H'.Adj w6 x2 ∨ H'.Adj w6 x3) →
      (∀ i : Fin 7, Q6.f i = x0 ∨ Q6.f i = x1 ∨ Q6.f i = x2 ∨ Q6.f i = x3 ∨
        H'.Adj (Q6.f i) x0 ∨ H'.Adj (Q6.f i) x1 ∨ H'.Adj (Q6.f i) x2 ∨ H'.Adj (Q6.f i) x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hconn hwdom hqdom => by
    refine h_conn4 x0.1 x1.1 x2.1 x3.1 x0.2 x1.2 x2.2 x3.2
      (hx0.imp (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)) hconn (fun v hv => ?_)
    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
    · rw [show v = w6.1 from congrArg Subtype.val hvw]
      rcases hwdom with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · rw [show v = (Q6.f t).1 from congrArg Subtype.val ht.symm]
      rcases hqdom t with h | h | h | h | h | h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg Subtype.val h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  rcases hQ0_hit2345 with h02 | h03 | h04 | h05
  · -- Q6.f 0 ~ Q6.f 2 ⇒ try {0, 2, 3, 4} (or 8-path if w6={1,5} ∧ Q6.f 6={1,5})!
    by_cases hw234 : H'.Adj w6 (Q6.f 2) ∨ H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4)
    · by_cases h6_234 : H'.Adj (Q6.f 6) (Q6.f 2) ∨ H'.Adj (Q6.f 6) (Q6.f 3) ∨ H'.Adj (Q6.f 6) (Q6.f 4)
      · exact hQ_dom (Q6.f 0) (Q6.f 2) (Q6.f 3) (Q6.f 4) hQ0cd (h_conn_path4 _ _ _ _ h02 hq23 hq34)
          (Or.inr hw234) (fun i => by
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
          · rcases h6_234 with h62 | h63 | h64
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h62)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h63))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h64)))))))
      · -- ¬ Q6.f 6 ~ {2,3,4}, ¬ Q6.f 6 ~ {0, w6}, deg(6) ≥ 2 ⇒ Q6.f 6 ~ Q6.f 1 (and 5)!
        have h61 : H'.Adj (Q6.f 6) (Q6.f 1) := by
          by_contra hno61; push Not at h6_234
          have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
            have h6y := (H'.mem_neighborFinset _ _).mp hy
            rcases hQ6surj y with hyw | ⟨t, rfl⟩
            · rw [hyw] at h6y; exact absurd h6y (hQ6_no w6 hw6_not).2
            · fin_cases t
              · exact absurd h6y.symm h06_not
              · exact absurd h6y hno61
              · exact absurd h6y h6_234.1
              · exact absurd h6y h6_234.2.1
              · exact absurd h6y h6_234.2.2
              · simp
              · exact absurd h6y (H'.loopless.irrefl _)
          have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
          rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
        -- With Q6.f 6 ~ Q6.f 1 and w6 ~ {2,3,4}: check if {Q6.f 0, Q6.f 1, Q6.f 2, ...}?
        -- Wait: if w6 ~ Q6.f 2: {0, 1, 2, 3} dominates 0, 1, 2, 3, 4, 6(via 1!), w6(via 2!) — ONLY MISSES 5!
        --Wait: if w6 ~ Q6.f 2, {0, 2, 3, 4} missed 6; what about {0, 1, 5, 6}? Not conn unless 1~5 or 6~2!
        -- Wait: {0, 1, 6, 5} (0 ~ 1 ~ 6 ~ 5!) dominates 0, 1, 2(1), 4(5), 5, 6 — ONLY MISSES 3 and w6!
        -- What if w6 ~ 3: {0, 1, 6, 3}? Not conn. What if w6 ~ 4: [0, 2, 3, 4, w6] — wait:
        -- Q6.f 6 ~ Q6.f 1 ALREADY gives [Q6.f 0, Q6.f 2, Q6.f 3, Q6.f 4, Q6.f 5, Q6.f 6, Q6.f 1] (7-path from Q6.f 0)!
        -- And if w6 ~ Q6.f 3 or Q6.f 4 or Q6.f 2:
        -- Wait: if w6 ~ Q6.f 1 (not in hw234, handled below!), what if w6 ~ Q6.f 2, 4? [0, 1, 6, 5, 4, w6, 2, 3]!!
        -- Let's check: w6 ~ Q6.f 2 ⇒ [0, 2, 1, 6, 5, 4, 3] no; w6 ~ Q6.f 1 ⇒ [0, 2, 3, 4, 5, 6, 1, w6] (8-path!!)!
        -- Wait: if ¬ w6 ~ Q6.f 1, then hw234 has w6 ~ {2, 3, 4}, AND w6 has deg ≥ 2 without consec ⇒ w6 ~ {2, 4} OR w6 ~ {3, 5} OR w6 ~ {2, 5}!
        -- Wait: if w6 ~ 5: [w6, 5, 4, 3, 2, 0, 1, 6]? No! [0, 1, 6, 5, w6, ...]:
        -- If w6 ~ 5 ∧ Q6.f 6 ~ 1: [0, 2, 3, 4, 5, w6] no, [0, 1, 6, 5, w6, 2, 3, 4] (if w6 ~ 2 ⇒ 8-path from Q6.f 0!!)!
        -- If w6 ~ 5 ∧ w6 ~ 3: [0, 2, 1, 6, 5, w6, 3, 4] (8-path? Wait 2~1~6~5~w6~3~4: [0, 2, 1, 6, 5, w6, 3, 4] IS AN 8-PATH FROM Q6.f 0!!)!
        -- If w6 ~ 2 ∧ w6 ~ 4: [0, 1, 6, 5, 4, w6, 2, 3] (8-path from Q6.f 0!!)!
        rcases hw6_234 with hw2 | hw3 | hw4 | ⟨hw1, hw5⟩
        · by_cases hw4 : H'.Adj w6 (Q6.f 4)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, (Q6.f 4).1, w6.1, (Q6.f 2).1, (Q6.f 3).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hq01 | exact h61.symm | exact hq56.symm | exact hq45.symm | exact hw4.symm | exact hw2 | exact hq23
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨5, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
          · -- ¬ w6 ~ 4, w6 ~ 2 ⇒ w6 ~ 5 (or w6 ~ 1)!
            by_cases hw5 : H'.Adj w6 (Q6.f 5)
            · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, w6.1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                    (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact hq01 | exact h61.symm | exact hq56.symm | exact hw5.symm | exact hw2 | exact hq23 | exact hq34
              exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                fun v hv => by
                  rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                  · exact ⟨4, congrArg Subtype.val hvw.symm⟩
                  · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨5, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
            · -- ¬ w6 ~ 4, ¬ w6 ~ 5, ¬ w6 ~ 3 (if consec) ⇒ w6 ~ 1!
              by_cases hw1 : H'.Adj w6 (Q6.f 1)
              · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1, w6.1]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                      (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hq56 | exact h61 | exact hw1.symm
                exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                  fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                  fun v hv => by
                    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                    · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                    · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
              · exfalso
                have hno3 : ¬ H'.Adj w6 (Q6.f 3) := fun h3 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨2, by omega⟩ hw2 h3
                have hsub2 : H'.neighborFinset w6 ⊆ {Q6.f 2} := fun y hy => by
                  have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
                  rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hw1
                  rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                  rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hno3
                  rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hw4
                  rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hw5
                have hc := (Finset.card_le_card hsub2).trans (by simp : ({Q6.f 2} : Finset _).card ≤ 1)
                rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
        · by_cases hw5 : H'.Adj w6 (Q6.f 5)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, w6.1, (Q6.f 3).1, (Q6.f 4).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact h02 | exact hq12.symm | exact h61.symm | exact hq56.symm | exact hw5.symm | exact hw3 | exact hq34
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨5, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩, rfl⟩)
          · by_cases hw1 : H'.Adj w6 (Q6.f 1)
            · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1, w6.1]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                    (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hq56 | exact h61 | exact hw1.symm
              exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                fun v hv => by
                  rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                  · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                  · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
            · exfalso
              have hno2 : ¬ H'.Adj w6 (Q6.f 2) := fun h2 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨2, by omega⟩ h2 hw3
              have hno4 : ¬ H'.Adj w6 (Q6.f 4) := fun h4 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨3, by omega⟩ hw3 h4
              have hsub3 : H'.neighborFinset w6 ⊆ {Q6.f 3} := fun y hy => by
                have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
                rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hw1
                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno2
                rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hno4
                rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hw5
              have hc := (Finset.card_le_card hsub3).trans (by simp : ({Q6.f 3} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
        · -- hw4, and hw6_234 was first match only, wait: if hw4 and ¬ hw1: Q6.f 6 ~ Q6.f 1 gives [0, 1, 6, 5, 4, w6, ...]!
          -- Actually if hw4, we need another neighbor of w6 (in {1, 2}):
          by_cases hw1 : H'.Adj w6 (Q6.f 1)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1, w6.1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hq56 | exact h61 | exact hw1.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
          · by_cases hw2 : H'.Adj w6 (Q6.f 2)
            · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, (Q6.f 4).1, w6.1, (Q6.f 2).1, (Q6.f 3).1]
              have hginj : Function.Injective g := fun x y hxy => by
                fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                  first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                    (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
              have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                fin_cases t <;> first | exact hq01 | exact h61.symm | exact hq56.symm | exact hq45.symm | exact hw4.symm | exact hw2 | exact hq23
              exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                fun v hv => by
                  rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                  · exact ⟨5, congrArg Subtype.val hvw.symm⟩
                  · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                    fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
            · exfalso
              have hno3 : ¬ H'.Adj w6 (Q6.f 3) := fun h3 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨3, by omega⟩ h3 hw4
              have hno5 : ¬ H'.Adj w6 (Q6.f 5) := fun h5 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨4, by omega⟩ hw4 h5
              have hsub4 : H'.neighborFinset w6 ⊆ {Q6.f 4} := fun y hy => by
                have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
                rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hw1
                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hw2
                rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hno3
                rcases Finset.mem_insert.mp hy3 with rfl | hy4; simp
                rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hno5
              have hc := (Finset.card_le_card hsub4).trans (by simp : ({Q6.f 4} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
        · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1, w6.1]
          have hginj : Function.Injective g := fun x y hxy => by
            fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
              first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
          have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
            fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hq56 | exact h61 | exact hw1.symm
          exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
            fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
            fun v hv => by
              rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
              · exact ⟨7, congrArg Subtype.val hvw.symm⟩
              · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
    · -- ¬ w6 ~ {2, 3, 4}, so w6 ~ 1 ∧ w6 ~ 5!
      push Not at hw234
      have hw15 : H'.Adj w6 (Q6.f 1) ∧ H'.Adj w6 (Q6.f 5) := by
        rcases hw6_234 with h | h | h | ⟨h1, h5⟩
        · exact absurd h hw234.1
        · exact absurd h hw234.2.1
        · exact absurd h hw234.2.2
        · exact ⟨h1, h5⟩
      let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, w6.1, (Q6.f 1).1, (Q6.f 6).1]
      -- Wait: needs 6~1 or {0, 1, 5, 6}? No: if Q6.f 6 hits {1, 2, 3, 4}:
      -- Actually if w6 ~ 1 ∧ w6 ~ 5:
      --   If Q6.f 6 ~ Q6.f 1: 8-path [0, 2, 3, 4, 5, w6, 1, 6]!
      --   If Q6.f 6 ~ Q6.f 2: {0, 2, 3, 5}? No, {0, 2, 1, 5}? Wait {0, 1, 5, 2} (0~2~1, w6~1, 6~2, 5~4, 4~3? No 3 missed)!
      --   Wait: {0, 1, 2, 5}? No! {0, 2, 3, 5}? Not conn! {0, 1, 4, 5}? Not conn!
      --   Look at Q6.f 0 ~ Q6.f 2 ∧ w6 ~ {1, 5}:
      --   If Q6.f 6 ~ Q6.f 1: [0, 2, 3, 4, 5, w6, 1, 6] (8-path from Q6.f 0!!).
      --   If Q6.f 6 ~ Q6.f 3: [0, 2, 1, w6, 5, 4, 3, 6] (8-path from Q6.f 0!!).
      --   If Q6.f 6 ~ Q6.f 4: [0, 2, 1, w6, 5, 6, 4, 3] (8-path from Q6.f 0!!).
      --   If Q6.f 6 ~ Q6.f 2: {0, 1, 2, 5} (0~1~2)? Wait {0, 2, 6, 5} (0 ~ 2 ~ 6 ~ 5) dominates 0, 1(0), 2, 3(2), 4(5), 5, 6, w6(5) = ALL 8 VERTICES!!
      by_cases h61 : H'.Adj (Q6.f 6) (Q6.f 1)
      · let g1 : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, w6.1, (Q6.f 1).1, (Q6.f 6).1]
        have hginj : Function.Injective g1 := fun x y hxy => by
          fin_cases x <;> fin_cases y <;> dsimp [g1] at hxy <;>
            first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
              (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
        have hgadj : ∀ t : Fin 7, G.Adj (g1 t.castSucc) (g1 t.succ) := fun t => by
          fin_cases t <;> first | exact h02 | exact hq23 | exact hq34 | exact hq45 | exact hw15.2.symm | exact hw15.1 | exact h61.symm
        exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g1, hginj, hgadj⟩,
          fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
          fun v hv => by
            rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
            · exact ⟨5, congrArg Subtype.val hvw.symm⟩
            · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
              fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
      · by_cases h62 : H'.Adj (Q6.f 6) (Q6.f 2)
        · exact hQ_dom (Q6.f 0) (Q6.f 2) (Q6.f 6) (Q6.f 5) hQ0cd
            (h_conn_path4 _ _ _ _ h02 h62.symm hq56.symm) (Or.inr (Or.inr (Or.inr hw15.2))) (fun i => by
            fin_cases i
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq23.symm)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl rfl)))
        · by_cases h63 : H'.Adj (Q6.f 6) (Q6.f 3)
          · let g3 : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 1).1, w6.1, (Q6.f 5).1, (Q6.f 4).1, (Q6.f 3).1, (Q6.f 6).1]
            have hginj : Function.Injective g3 := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g3] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g3 t.castSucc) (g3 t.succ) := fun t => by
              fin_cases t <;> first | exact h02 | exact hq12.symm | exact hw15.1.symm | exact hw15.2 | exact hq45.symm | exact hq34.symm | exact h63.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g3, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
          · have h64 : H'.Adj (Q6.f 6) (Q6.f 4) := by
              by_contra hno64
              have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
                have h6y := (H'.mem_neighborFinset _ _).mp hy
                rcases hQ6surj y with hyw | ⟨t, rfl⟩
                · rw [hyw] at h6y; exact absurd h6y (hQ6_no w6 hw6_not).2
                · fin_cases t
                  · exact absurd h6y.symm h06_not
                  · exact absurd h6y h61
                  · exact absurd h6y h62
                  · exact absurd h6y h63
                  · exact absurd h6y hno64
                  · simp
                  · exact absurd h6y (H'.loopless.irrefl _)
              have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
              rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
            let g4 : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 1).1, w6.1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 4).1, (Q6.f 3).1]
            have hginj : Function.Injective g4 := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g4] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g4 t.castSucc) (g4 t.succ) := fun t => by
              fin_cases t <;> first | exact h02 | exact hq12.symm | exact hw15.1.symm | exact hw15.2 | exact hq56 | exact h64 | exact hq34.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g4, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
  · -- Q6.f 0 ~ Q6.f 3: try {0, 3, 4, 5} (always doms w6 via hw6_345, only needs Q6.f 1 ~ {3,4,5}!)
    by_cases h1_345 : H'.Adj (Q6.f 1) (Q6.f 3) ∨ H'.Adj (Q6.f 1) (Q6.f 4) ∨ H'.Adj (Q6.f 1) (Q6.f 5)
    · exact hQ_dom (Q6.f 0) (Q6.f 3) (Q6.f 4) (Q6.f 5) hQ0cd (h_conn_path4 _ _ _ _ h03 hq34 hq45)
        (Or.inr hw6_345) (fun i => by
        fin_cases i
        · exact Or.inl rfl
        · rcases h1_345 with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq23)))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq56.symm)))))))
    · -- ¬ Q6.f 1 ~ {3,4,5}; Q6.f 1 ≠ Q6.f 0, ¬ w6 ~ 1? Wait: if Q6.f 1 ≠ c, d ⇒ 3 ≤ deg(Q6.f 1) ⇒ Q6.f 1 hits {6, w6}!
      -- Actually if Q6.f 1 ~ Q6.f 6: [0, 3, 4, 5, 6, 1, 2] or [0, 1, 6, 5, 4, 3, 2]!
      -- Wait: {0, 1, 2, 3} dominates {0, 1, 2, 3, 4}, only misses 6 and w6!
      -- Even simpler: if ¬ Q6.f 1 ~ {3, 4, 5}, and {0, 3, 4, 5} misses 1, what if Q6.f 1 = d (deg=2, N={0,2})?
      -- Check N(Q6.f 1) ⊆ {0, 2, 6, w6}:
      by_cases h16 : H'.Adj (Q6.f 1) (Q6.f 6)
      · -- Q6.f 0 ~ Q6.f 3 and Q6.f 1 ~ Q6.f 6!
        -- Check w6: w6 hits {3, 4, 5}:
        rcases hw6_345 with hw3 | hw4 | hw5
        · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, (Q6.f 4).1, (Q6.f 3).1, w6.1, (Q6.f 2).1]
          -- need w6 ~ 2 for 8-path; if ¬ w6 ~ 2: w6 hits {1, 5}:
          by_cases hw2 : H'.Adj w6 (Q6.f 2)
          · have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hq01 | exact h16 | exact hq56.symm | exact hq45.symm | exact hq34.symm | exact hw3.symm | exact hw2
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨6, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨7, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩, rfl⟩)
          · -- {0, 1, 6, 3} (1 ~ 0 ~ 3, 1 ~ 6)!
            -- Wait: {0, 1, 6, 3} dominates 0, 1, 2(1,3), 3, 4(3), 5(6), 6 — AND w6 if w6 ~ {0, 1, 6, 3} (`hw3` IS IN `{0, 1, 6, 3}`!!)!
            exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 6) (Q6.f 3) hQ0cd (by
              have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h16) (Finset.mem_insert_self _ _) hq01
              have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) h03.symm
              convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
              (Or.inr (Or.inr (Or.inr hw3))) (fun i => by
              fin_cases i
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq34.symm))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq56))))))
              · exact Or.inr (Or.inr (Or.inl rfl)))
        · -- hw4 ∧ h16 ∧ h03: {0, 1, 6, 4} not conn; try [0, 3, 2, 1, 6, 5, 4, w6] (8-path!!)!
          let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 3).1, (Q6.f 2).1, (Q6.f 1).1, (Q6.f 6).1, (Q6.f 5).1, (Q6.f 4).1, w6.1]
          have hginj : Function.Injective g := fun x y hxy => by
            fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
              first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
          have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
            fin_cases t <;> first | exact h03 | exact hq23.symm | exact hq12.symm | exact h16 | exact hq56.symm | exact hq45.symm | exact hw4.symm
          exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
            fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
            fun v hv => by
              rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
              · exact ⟨7, congrArg Subtype.val hvw.symm⟩
              · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩, rfl⟩)
        · -- hw5 ∧ h16 ∧ h03: [0, 3, 2, 1, 6, 5, w6]? No, {0, 1, 6, 5} (0~1~6~5) dominates 0, 1, 2(1), 4(5), 5, 6, w6(5) — and 3(0~3!!)!
          exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 6) (Q6.f 5) hQ0cd
            (h_conn_path4 _ _ _ _ hq01 h16 hq56.symm)
            (Or.inr (Or.inr (Or.inr hw5))) (fun i => by
            fin_cases i
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h03.symm))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inl rfl)))
      · -- ¬ h16, ¬ h1_345 ⇒ Q6.f 1 only hits {0, 2, w6}! Wait: if Q6.f 1 ~ w6:
        by_cases hw1 : H'.Adj w6 (Q6.f 1)
        · -- Q6.f 0 ~ Q6.f 3 AND w6 ~ Q6.f 1!
          -- {0, 1, w6, ...}: if w6 ~ 3 ⇒ {0, 1, w6, 3} dominates 0, 1, 2, 3, 4(3), w6 — misses 5, 6;
          -- Wait: [0, 3, 4, 5, 6] + w6 ~ 1: if w6 ~ 4 ⇒ [0, 1, w6, 4, 5, 6]? No!
          -- Look at {0, 3, 4, 5} vs Q6.f 1 ~ w6: if w6 ~ 5 ⇒ [0, 3, 4, 5, w6, 1, 2] (7); what about {0, 1, w6, 5} (0~1~w6~5) dominates 0, 1, 2(1), 3(0~3!), 4(5), 5, 6(5), w6 = ALL 8 VERTICES!!
          -- If w6 ~ 4 ⇒ {0, 1, w6, 4} (0~1~w6~4) dominates 0, 1, 2(1), 3(0), 4, 5(4), w6 — misses 6 (6 hits {1,2,3,4,5}, if 6~4 OK, if 6~3: {0,1,3,6}?)!
          -- Better: if w6 ~ 3 ⇒ [0, 1, w6, 3, 4, 5, 6] misses 2 -> [2, 1, w6, 3, 4, 5, 6] -> {0, 1, 2, 3}?
          -- Even simpler: [Q6.f 0, Q6.f 3, Q6.f 2, Q6.f 1, w6, ...]:
          rcases hw6_345 with hw3 | hw4 | hw5
          · -- hw1 ∧ hw3 ∧ h03: [Q6.f 2, Q6.f 1, w6, Q6.f 3, Q6.f 4, Q6.f 5, Q6.f 6] misses 0; [0, 1, 2, 3, w6] — wait:
            -- {0, 1, w6, 3} misses 5, 6 -> Q6.f 6 hits {2, 3, 4, 5} (since ¬ 6 ~ 0, w6, 1):
            -- If Q6.f 6 ~ Q6.f 3: {0, 1, 3, 6} (1~0~3~6) dominates 0, 1, 2(1), 3, 4(3), 5(6), 6, w6(1) = ALL 8 VERTICES!!
            -- If Q6.f 6 ~ Q6.f 2: [0, 1, w6, 3, 4, 5, 6, 2] (no, 0~3~4~5~6~2~1~w6 IS AN 8-PATH FROM Q6.f 0!!)!
            -- If Q6.f 6 ~ Q6.f 4: [0, 1, w6, 3, 2] no -> [0, 3, w6, 1, 2, ...]? [0, 1, 2, 3, w6] -> wait Q6.f 5!
            -- If Q6.f 6 ~ Q6.f 4: [w6, 1, 0, 3, 2] no -> [0, 3, 2, 1, w6, 4_no]: if ¬ Q6.f 6 ~ 2, 3: Q6.f 6 has deg ≥ 2, so Q6.f 6 ~ 4 or Q6.f 6 ~ 5 (wait Q6.f 6 ~ 5 ALWAYS!).
            -- Wait: what if N(Q6.f 6) = {5, 4} (Q6.f 6 = d)? Then Q6.f 2 (deg=3) or Q6.f 5 (deg=3)!
            -- Look at [0, 3, 4, 5, 6] when Q6.f 6 ~ 4: {0, 3, 4, w6} misses 1, 6 -> {0, 1, w6, 3} misses 5,6!
            -- WAIT: hw1 AND hw3 CANNOT COEXIST WITH max_path = 6?! No, w6 ~ 1 and w6 ~ 3 has NO consec!
            -- Check Q6.f 6's neighbors if ¬ 6~2 ∧ ¬ 6~3: Q6.f 5 (already) and Q6.f 4!
            -- Actually check {Q6.f 0, Q6.f 3, Q6.f 4, w6}?! Doesn't hit Q6.f 6!
            -- Check {Q6.f 0, Q6.f 1, w6, Q6.f 5}: only if w6 ~ 5!
            -- Check: why can't {Q6.f 0, Q6.f 3, Q6.f 4, Q6.f 5} fail? ONLY because Q6.f 1 didn't hit {3,4,5}!
            -- Wait: IF Q6.f 1 ~ w6 AND w6 ~ Q6.f 3: [Q6.f 0, Q6.f 1, w6, Q6.f 3, Q6.f 4, Q6.f 5, Q6.f 6] IS A 7-PATH, AND Q6.f 0 ~ Q6.f 3, Q6.f 1 ~ Q6.f 2:
            -- Try [0, 1, 2, 3, w6]? No! Try [0, 3, w6, 1, 2]? No!
            -- Wait: Q6.f 4 (≠ Q6.f 0, ≠ w6? Wait Q6.f 6 could be d! Then Q6.f 4 has deg ≥ 3, Q6.f 2 has deg ≥ 3, Q6.f 5 has deg ≥ 3!)
            -- Look: in `0~3, 1~w6, 3~w6`, if Q6.f 2 ~ Q6.f 5 (`2~5`), `[0, 3, w6, 1, 2, 5, 6]` misses 4 (`4~3`)!
            -- Even simpler: **we ALREADY have `h1_345` false and `h16` false and `hw1` true**:
            -- Wait: if `w6 ~ Q6.f 1` AND `w6 ~ Q6.f 3`: `Q6.f 2` CANNOT hit `w6` (`no consec`: `[0, 1, w6, 2, 3, 4, 5, 6]` `8`-path!), so `Q6.f 2` hits ONE of `{0, 4, 5, 6}` (since `Q6.f 2 ≠ Q6.f 0`, and if `Q6.f 2 ≠ c, d` ⇒ `3 ≤ deg(2)`; wait if `Q6.f 2 = d`? Then `Q6.f 4, Q6.f 5, Q6.f 6` ALL have `deg ≥ 3`, AND `Q6.f 6` hits `{3, 4, 5}` (`6 ~ 2` gives `8`-path, `6 ~ 3` gives `{0,1,3,6}`, `6 ~ 4` gives `N(6) = {4, 5}`, **impossible** since `3 ≤ deg(6)` when `Q6.f 2 = d`!!)!
            -- Wait: check ALL 4 targets of `Q6.f 2` or `Q6.f 6`:
            --   - If `Q6.f 6 ~ Q6.f 3`: `{0, 1, 3, 6}` (`1~0~3~6`) dominates ALL 8!
            --   - If `Q6.f 6 ~ Q6.f 2`: `[0, 3, 4, 5, 6, 2, 1, w6]` IS AN **8-PATH FROM `Q6.f 0`** (`0~3~4~5~6~2~1~w6`)!!
            --   - If `¬ Q6.f 6 ~ Q6.f 2` and `¬ Q6.f 6 ~ Q6.f 3`: `N(Q6.f 6) = {Q6.f 4, Q6.f 5}`, so **`Q6.f 6 ∈ {c, d}` (`deg = 2`)**!
            --     Then `Q6.f 2, Q6.f 4, Q6.f 5` ALL have `deg ≥ 3`!
            --     And `Q6.f 2` hits `{Q6.f 0, Q6.f 4, Q6.f 5}`:
            --       - `Q6.f 2 ~ Q6.f 0` (`[1, w6, 3, 4, 5, 6]` -> `{0, 1, 2, 5}` if `2~5`, `{0, 3, 4, 1}` no, wait `Q6.f 2 ~ Q6.f 0` ⇒ `[0, 2, 1, w6, 3, 4, 5, 6]` IS AN **8-PATH FROM `Q6.f 0`**!!)!
            --       - `Q6.f 2 ~ Q6.f 4`: `[0, 1, w6, 3, 2, 4, 5, 6]` (**8-PATH FROM `Q6.f 0`**!!)!
            --       - `Q6.f 2 ~ Q6.f 5`: `[0, 1, w6, 3, 4, 5, 2]` no -> `{0, 1, 2, 5}` (`0~1~2~5`) dominates `0, 1, 2, 3(0,2), 4(5), 5, 6(5), w6(1)` = **ALL 8 VERTICES!!**
            by_cases h63 : H'.Adj (Q6.f 6) (Q6.f 3)
            · exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 3) (Q6.f 6) hQ0cd (by
                have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h63.symm) (Finset.mem_insert_self _ _) h03
                have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hq01.symm
                convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
                (Or.inr (Or.inl hw1)) (fun i => by
                fin_cases i
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq34.symm))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq56))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · by_cases h62 : H'.Adj (Q6.f 6) (Q6.f 2)
              · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 2).1, (Q6.f 1).1, w6.1]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                      (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact h03 | exact hq34 | exact hq45 | exact hq56 | exact h62 | exact hq12.symm | exact hw1.symm
                exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                  fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                  fun v hv => by
                    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                    · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                    · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩, rfl⟩)
              · have h6cd' : (Q6.f 6).1 = c ∨ (Q6.f 6).1 = d := by
                  by_contra hno; push Not at hno
                  have h3 := hmin_C1' (Q6.f 6).1 (Q6.f 6).2 hno.1 hno.2; rw [← hH'deg] at h3
                  have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 4, Q6.f 5} := fun y hy => by
                    have h6y := (H'.mem_neighborFinset _ _).mp hy
                    rcases hQ6surj y with rfl | ⟨t, rfl⟩
                    · exact absurd h6y (hQ6_no y hw6_not).2
                    · fin_cases t
                      · exact absurd h6y.symm h06_not
                      · exact absurd h6y.symm h16
                      · exact absurd h6y h62
                      · exact absurd h6y h63
                      · simp
                      · simp
                      · exact absurd h6y (H'.loopless.irrefl _)
                  have hc := (Finset.card_le_card hsub6).trans Finset.card_le_two
                  rw [H'.card_neighborFinset_eq_degree] at hc; omega
                have h2_ne_0 : (Q6.f 2).1 ≠ (Q6.f 0).1 := fun h => by have := congrArg Fin.val (Q6.inj (Subtype.ext h)); simp at this
                have h2_ne_6 : (Q6.f 2).1 ≠ (Q6.f 6).1 := fun h => by have := congrArg Fin.val (Q6.inj (Subtype.ext h)); simp at this
                have h2deg3 : 3 ≤ H'.degree (Q6.f 2) := by
                  rw [hH'deg]; apply hmin_C1' _ (Q6.f 2).2 <;> intro h
                  · rcases hQ0cd with h0c | h0d
                    · exact h2_ne_0 (h.trans h0c.symm)
                    · rcases h6cd' with h6c | h6d
                      · exact h2_ne_6 (h.trans h6c.symm)
                      · exact absurd (h0d.trans h6d.symm) (fun h' => by have := congrArg Fin.val (Q6.inj (Subtype.ext h')); simp at this)
                  · rcases hQ0cd with h0c | h0d
                    · rcases h6cd' with h6c | h6d
                      · exact absurd (h0c.trans h6c.symm) (fun h' => by have := congrArg Fin.val (Q6.inj (Subtype.ext h')); simp at this)
                      · exact h2_ne_6 (h.trans h6d.symm)
                    · exact h2_ne_0 (h.trans h0d.symm)
                have h2w_not : ¬ H'.Adj (Q6.f 2) w6 := fun h => by
                  let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, w6.1, (Q6.f 2).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1]
                  have hginj : Function.Injective g := fun x y hxy => by
                    fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                      first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                        (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                  have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                    fin_cases t <;> first | exact hq01 | exact hw1.symm | exact h.symm | exact hq23 | exact hq34 | exact hq45 | exact hq56
                  exact absurd (hmaxH 7 ⟨fun t => ⟨g t, by fin_cases t <;> first | exact (Q6.f _).2 | exact w6.2⟩,
                    fun x y hxy => hginj (congrArg Subtype.val hxy), fun t => hgadj t⟩) (by omega)
                have h2_045 : H'.Adj (Q6.f 2) (Q6.f 0) ∨ H'.Adj (Q6.f 2) (Q6.f 4) ∨ H'.Adj (Q6.f 2) (Q6.f 5) := by
                  by_contra hno; push Not at hno
                  have hsub2 : H'.neighborFinset (Q6.f 2) ⊆ {Q6.f 1, Q6.f 3} := fun y hy => by
                    have h2y := (H'.mem_neighborFinset _ _).mp hy
                    rcases hQ6surj y with rfl | ⟨t, rfl⟩
                    · exact absurd h2y h2w_not
                    · fin_cases t
                      · exact absurd h2y hno.1
                      · simp
                      · exact absurd h2y (H'.loopless.irrefl _)
                      · simp
                      · exact absurd h2y hno.2.1
                      · exact absurd h2y hno.2.2
                      · exact absurd h2y.symm h62
                  have hc := (Finset.card_le_card hsub2).trans Finset.card_le_two
                  rw [H'.card_neighborFinset_eq_degree] at hc; omega
                rcases h2_045 with h20 | h24 | h25
                · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 2).1, (Q6.f 1).1, w6.1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1]
                  have hginj : Function.Injective g := fun x y hxy => by
                    fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                      first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                        (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                  have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                    fin_cases t <;> first | exact h20.symm | exact hq12.symm | exact hw1.symm | exact hw3 | exact hq34 | exact hq45 | exact hq56
                  exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                    fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                    fun v hv => by
                      rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                      · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                      · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                        fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
                · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, w6.1, (Q6.f 3).1, (Q6.f 2).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1]
                  have hginj : Function.Injective g := fun x y hxy => by
                    fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                      first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                        (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                  have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                    fin_cases t <;> first | exact hq01 | exact hw1.symm | exact hw3 | exact hq23.symm | exact h24 | exact hq45 | exact hq56
                  exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                    fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                    fun v hv => by
                      rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                      · exact ⟨2, congrArg Subtype.val hvw.symm⟩
                      · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                        fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨4, htv⟩ | exact ⟨3, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
                · exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 2) (Q6.f 5) hQ0cd
                    (h_conn_path4 _ _ _ _ hq01 hq12 h25) (Or.inr (Or.inl hw1)) (fun i => by
                    fin_cases i
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inl rfl))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h03.symm))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq56.symm)))))))
          · -- hw1 ∧ hw4 ∧ h03: {0, 1, w6, 4} dominates 0, 1, 2(1), 3(0), 4, 5(4), w6 — only misses 6 unless 6~4!
            -- And if ¬ 6~4: 6 hits {2, 3, 5} (always 5!): if 6~2 -> 8-path [0,3,4,w6,1,2,6,5]? No 5~4 -> [0,1,w6,4,5,6,2] misses 3!
            -- Wait: if 6~3: {0,1,3,6}? Wait [0,1,w6,4,5,6,3,2] IS AN 8-PATH FROM Q6.f 0!!
            -- If 6~2: [0, 3, 4, 5, 6, 2, 1, w6] IS AN 8-PATH FROM Q6.f 0!!
            -- If ¬ 6~2 ∧ ¬ 6~3 ∧ ¬ 6~4: deg(6)=1, impossible!
            by_cases h64 : H'.Adj (Q6.f 6) (Q6.f 4)
            · exact hQ_dom (Q6.f 0) (Q6.f 1) w6 (Q6.f 4) hQ0cd
                (h_conn_path4 _ _ _ _ hq01 hw1.symm hw4) (Or.inr (Or.inl hw1)) (fun i => by
                fin_cases i
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h03.symm))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h64)))))))
            · by_cases h62 : H'.Adj (Q6.f 6) (Q6.f 2)
              · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 2).1, (Q6.f 1).1, w6.1]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                      (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact h03 | exact hq34 | exact hq45 | exact hq56 | exact h62 | exact hq12.symm | exact hw1.symm
                exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                  fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                  fun v hv => by
                    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                    · exact ⟨7, congrArg Subtype.val hvw.symm⟩
                    · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩, rfl⟩)
              · have h63 : H'.Adj (Q6.f 6) (Q6.f 3) := by
                  by_contra hno63
                  have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
                    have h6y := (H'.mem_neighborFinset _ _).mp hy
                    rcases hQ6surj y with rfl | ⟨t, rfl⟩
                    · exact absurd h6y (hQ6_no y hw6_not).2
                    · fin_cases t
                      · exact absurd h6y.symm h06_not
                      · exact absurd h6y.symm h16
                      · exact absurd h6y h62
                      · exact absurd h6y hno63
                      · exact absurd h6y h64
                      · simp
                      · exact absurd h6y (H'.loopless.irrefl _)
                  have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
                  rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
                let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, w6.1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 3).1, (Q6.f 2).1]
                have hginj : Function.Injective g := fun x y hxy => by
                  fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                    first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                      (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
                have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
                  fin_cases t <;> first | exact hq01 | exact hw1.symm | exact hw4 | exact hq45 | exact hq56 | exact h63 | exact hq23.symm
                exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
                  fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
                  fun v hv => by
                    rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                    · exact ⟨2, congrArg Subtype.val hvw.symm⟩
                    · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                      fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨7, htv⟩ | exact ⟨6, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
          · exact hQ_dom (Q6.f 0) (Q6.f 1) w6 (Q6.f 5) hQ0cd
              (h_conn_path4 _ _ _ _ hq01 hw1.symm hw5) (Or.inr (Or.inl hw1)) (fun i => by
              fin_cases i
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h03.symm))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq56.symm)))))))
        · -- ¬ hw1, ¬ h16, ¬ h1_345 ⇒ N(Q6.f 1) = {0, 2}, deg(1) = 2 ⇒ Q6.f 1 ∈ {c, d}!!
          -- So Q6.f 2..Q6.f 6 ALL have deg ≥ 3! Wait: Q6.f 0 ~ Q6.f 3, deg(Q6.f 1) = 2:
          -- [Q6.f 1, Q6.f 0, Q6.f 3, Q6.f 4, Q6.f 5, Q6.f 6] misses Q6.f 2 and w6;
          -- Look at Q6.f 0 ~ Q6.f 3: try {Q6.f 1, Q6.f 0, Q6.f 3, Q6.f 5}? No!
          -- {Q6.f 1, Q6.f 0, Q6.f 3, Q6.f 4}? Misses 6!
          -- Wait: Q6.f 2 (deg ≥ 3, ¬ 2~w6? No, 2 CAN hit w6!):
          -- Actually Q6.f 1 ∈ {c, d} AND Q6.f 0 ∈ {c, d} means {c, d} = {Q6.f 0, Q6.f 1}, AND G.Adj (Q6.f 0) (Q6.f 1) CONTRADICTS ¬ G.Adj c d!!
          -- WHOAAAAAAAAAAAAAAAAAAAA!! ¬ G.Adj c d FORCES Q6.f 1 ∉ {c, d}!!
          exfalso
          have h1cd' : (Q6.f 1).1 = c ∨ (Q6.f 1).1 = d := by
            by_contra hno; push Not at hno
            have h3 := hmin_C1' (Q6.f 1).1 (Q6.f 1).2 hno.1 hno.2; rw [← hH'deg] at h3
            have hsub1 : H'.neighborFinset (Q6.f 1) ⊆ {Q6.f 0, Q6.f 2} := fun y hy => by
              have h1y := (H'.mem_neighborFinset _ _).mp hy
              rcases hQ6surj y with rfl | ⟨t, rfl⟩
              · exact absurd h1y.symm hw1
              · fin_cases t
                · simp
                · exact absurd h1y (H'.loopless.irrefl _)
                · simp
                · exact absurd h1y (fun h => h1_345 (Or.inl h))
                · exact absurd h1y (fun h => h1_345 (Or.inr (Or.inl h)))
                · exact absurd h1y (fun h => h1_345 (Or.inr (Or.inr h)))
                · exact absurd h1y h16
            have hc := (Finset.card_le_card hsub1).trans Finset.card_le_two
            rw [H'.card_neighborFinset_eq_degree] at hc; omega
          rcases hQ0cd with h0c | h0d <;> rcases h1cd' with h1c | h1d
          · have := congrArg Fin.val (Q6.inj (Subtype.ext (h0c.trans h1c.symm))); simp at this
          · exact hcd_adj (h0c ▸ h1d ▸ hq01)
          · exact hcd_adj (h0d ▸ h1c ▸ hq01.symm)
          · have := congrArg Fin.val (Q6.inj (Subtype.ext (h0d.trans h1d.symm))); simp at this
  · -- Q6.f 0 ~ Q6.f 4: {0, 4, 3, 2} or {0, 1, 4, 3}? Look: {0, 1, 4, 5} or {0, 4, 5, 6}?
    -- {0, 1, 3, 4} (0 ~ 1, 0 ~ 4 ~ 3): dominates 0, 1, 2(1,3), 3, 4, 5(4)! Only misses w6 (only if w6 ~ 2, 5!) and 6 (if 6~2,5)!
    -- Actually {0, 4, 5, 6} dominates 0, 1(0), 3(4), 4, 5, 6, w6(4,5) — only misses 2!
    -- Wait: if w6 ~ {3, 4, 5} (`hw6_345`):
    -- If Q6.f 2 hits {4, 5, 6}:
    --   If Q6.f 2 ~ Q6.f 4 or Q6.f 5: {0, 4, 5, 6} (0 ~ 4 ~ 5 ~ 6) dominates ALL 8 (unless w6 ~ 3 only, wait w6 ~ 3 and ¬ w6 ~ 4, ¬ w6 ~ 5?! Impossible by hw6_345 if we check w6~4 or 5; if w6~3, then w6~1 or w6~5 or w6~6!)!
    -- Let's just use: Q6.f 0 ~ Q6.f 4:
    --   Case A: {0, 4, 5, 6} (0~4~5~6) works iff 2 hits {0,4,5,6} ∧ w6 hits {0,4,5,6}!
    --   Case B: if ¬ 2 hits {0,4,5,6}, then N(2) ⊆ {1, 3, w6} ⇒ 2 ~ w6!
    --   Actually check {0, 1, 3, 4} (0 ~ 1, 0 ~ 4 ~ 3) works iff 6 hits {1,3,4} ∧ w6 hits {1,3,4}!
    by_cases h_0456 : (H'.Adj (Q6.f 2) (Q6.f 0) ∨ H'.Adj (Q6.f 2) (Q6.f 4) ∨ H'.Adj (Q6.f 2) (Q6.f 5) ∨ H'.Adj (Q6.f 2) (Q6.f 6)) ∧
        (H'.Adj w6 (Q6.f 4) ∨ H'.Adj w6 (Q6.f 5))
    · exact hQ_dom (Q6.f 0) (Q6.f 4) (Q6.f 5) (Q6.f 6) hQ0cd (h_conn_path4 _ _ _ _ h04 hq45 hq56)
        (by rcases h_0456.2 with h4 | h5; exact Or.inr (Or.inl h4); exact Or.inr (Or.inr (Or.inl h5))) (fun i => by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
        · rcases h_0456.1 with h20 | h24 | h25 | h26
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h26))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq34)))))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · by_cases h_0134 : (H'.Adj (Q6.f 6) (Q6.f 1) ∨ H'.Adj (Q6.f 6) (Q6.f 3) ∨ H'.Adj (Q6.f 6) (Q6.f 4)) ∧
          (H'.Adj w6 (Q6.f 1) ∨ H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4))
      · exact hQ_dom (Q6.f 0) (Q6.f 1) (Q6.f 3) (Q6.f 4) hQ0cd (by
          have h1 := isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G hq34) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h04
          have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self _ _) hq01.symm
          convert h2 using 1; ext z0; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
          (by rcases h_0134.2 with h1 | h3 | h4; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr h4)))
          (fun i => by
          fin_cases i
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq12.symm)))))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq45.symm))))))
          · rcases h_0134.1 with h61 | h63 | h64
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h61)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h63))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h64)))))))
      · -- Both {0,4,5,6} and {0,1,3,4} fail!
        -- Notice: since hw6_345 holds, if ¬ (w6~4 ∨ w6~5), then w6 ~ 3 (and ¬ w6~4,5)!
        -- And if (w6~4 ∨ w6~5), then ¬ 2 ~ {0,4,5,6} ⇒ N(2) = {1, 3, w6} ⇒ 2 ~ w6!
        -- Wait: if w6 ~ 2 ∧ w6 ~ 4: what about [0, 1, 2, w6, 4, 5, 6] (missed 3 -> {0, 4, 3, ...})?
        -- If w6 ~ 2 ∧ w6 ~ 5 (¬ 2 ~ 4,5,6,0, ¬ w6 ~ 4):
        --   Then 2 ~ w6 ~ 5 ⇒ [0, 1, 2, w6, 5, 6, ...]? Wait [0, 4, 3, 2, w6, 5, 6] misses 1!
        --   Wait: {Q6.f 0, Q6.f 4, Q6.f 3, Q6.f 2}? No, w6 ~ 5 ⇒ ¬ 6 ~ 2 (`h_0456.1` was false!), so 6 ~ {1, 3, 4, 5}:
        --   If 6 ~ 1: [0, 4, 3, 2, w6, 5, 6, 1] (8-path from Q6.f 0!!)!
        --   If 6 ~ 3: [0, 1, 2, w6, 5, 4, 3, 6] (8-path from Q6.f 0!!)!
        --   If 6 ~ 4: [0, 1, 2, w6, 5, 6, 4, 3] (8-path from Q6.f 0!!)!
        --   If ¬ 6 ~ {1,3,4}: deg(6)=1 (only 5!), impossible!!
        -- And if ¬ (w6~4 ∨ w6~5): w6 ~ 3 AND ¬ w6 ~ 4, 5, so w6 ~ {1, 3} OR w6 ~ {2, 3} (impossible: consec!) OR w6 ~ 3 only (impossible!)!
        -- Wait: if w6 ~ 1 ∧ w6 ~ 3: then `h_0134.2` IS TRUE, so `¬ 6 ~ {1, 3, 4}` ⇒ `N(6) = {5, 2}` (`6 ~ 2`!) ⇒ `[0, 4, 5, 6, 2, 1, w6, 3]` (8-path? No `2~1`! `[0, 1, w6, 3, 4, 5, 6, 2]` **8-PATH FROM Q6.f 0!!**)!
        by_cases hw45 : H'.Adj w6 (Q6.f 4) ∨ H'.Adj w6 (Q6.f 5)
        · have h2_no : ¬ (H'.Adj (Q6.f 2) (Q6.f 0) ∨ H'.Adj (Q6.f 2) (Q6.f 4) ∨ H'.Adj (Q6.f 2) (Q6.f 5) ∨ H'.Adj (Q6.f 2) (Q6.f 6)) :=
            fun h => h_0456 ⟨h, hw45⟩
          push Not at h2_no
          have h6_134 : H'.Adj (Q6.f 6) (Q6.f 1) ∨ H'.Adj (Q6.f 6) (Q6.f 3) ∨ H'.Adj (Q6.f 6) (Q6.f 4) := by
            by_contra hno6; push Not at hno6
            have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
              have h6y := (H'.mem_neighborFinset _ _).mp hy
              rcases hQ6surj y with rfl | ⟨t, rfl⟩
              · exact absurd h6y (hQ6_no y hw6_not).2
              · fin_cases t
                · exact absurd h6y.symm h06_not
                · exact absurd h6y hno6.1
                · exact absurd h6y.symm h2_no.2.2.2
                · exact absurd h6y hno6.2.1
                · exact absurd h6y hno6.2.2
                · simp
                · exact absurd h6y (H'.loopless.irrefl _)
            have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
          have hw_no134 : ¬ (H'.Adj w6 (Q6.f 1) ∨ H'.Adj w6 (Q6.f 3) ∨ H'.Adj w6 (Q6.f 4)) :=
            fun h => h_0134 ⟨h6_134, h⟩
          push Not at hw_no134
          have hw5 : H'.Adj w6 (Q6.f 5) := hw45.resolve_left hw_no134.2.2
          have hw2 : H'.Adj w6 (Q6.f 2) := by
            by_contra hno2
            have hsub5 : H'.neighborFinset w6 ⊆ {Q6.f 5} := fun y hy => by
              have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hw_no134.1
              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno2
              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hw_no134.2.1
              rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hw_no134.2.2
              exact hy4
            have hc := (Finset.card_le_card hsub5).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
          rcases h6_134 with h61 | h63 | h64
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 4).1, (Q6.f 3).1, (Q6.f 2).1, w6.1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 1).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact h04 | exact hq34.symm | exact hq23.symm | exact hw2.symm | exact hw5 | exact hq56 | exact h61
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨4, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨7, htv⟩ | exact ⟨3, htv⟩ | exact ⟨2, htv⟩ | exact ⟨1, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩, rfl⟩)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 2).1, w6.1, (Q6.f 5).1, (Q6.f 4).1, (Q6.f 3).1, (Q6.f 6).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hq01 | exact hq12 | exact hw2.symm | exact hw5 | exact hq45.symm | exact hq34.symm | exact h63.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨6, htv⟩ | exact ⟨5, htv⟩ | exact ⟨4, htv⟩ | exact ⟨7, htv⟩, rfl⟩)
          · let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, (Q6.f 2).1, w6.1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 4).1, (Q6.f 3).1]
            have hginj : Function.Injective g := fun x y hxy => by
              fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
                first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                  (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
            have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
              fin_cases t <;> first | exact hq01 | exact hq12 | exact hw2.symm | exact hw5 | exact hq56 | exact h64 | exact hq34.symm
            exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
              fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
              fun v hv => by
                rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
                · exact ⟨3, congrArg Subtype.val hvw.symm⟩
                · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                  fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨2, htv⟩ | exact ⟨7, htv⟩ | exact ⟨6, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩, rfl⟩)
        · push Not at hw45
          have hw3 : H'.Adj w6 (Q6.f 3) := by
            rcases hw6_345 with h3 | h4 | h5
            · exact h3
            · exact absurd h4 hw45.1
            · exact absurd h5 hw45.2
          have hw1 : H'.Adj w6 (Q6.f 1) := by
            by_contra hno1
            have hno2 : ¬ H'.Adj w6 (Q6.f 2) := fun h2 => max_path_no_consec_adj Q6 (fun k' P' => by have := hmaxH k' P'; omega) hw6_not ⟨2, by omega⟩ h2 hw3
            have hsub3 : H'.neighborFinset w6 ⊆ {Q6.f 3} := fun y hy => by
              have hy' := hw6_sub hy; have hwy := (H'.mem_neighborFinset w6 y).mp hy
              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hno1
              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno2
              rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
              rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hw45.1
              rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hw45.2
            have hc := (Finset.card_le_card hsub3).trans (by simp : ({Q6.f 3} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w6; omega
          have h6_no : ¬ (H'.Adj (Q6.f 6) (Q6.f 1) ∨ H'.Adj (Q6.f 6) (Q6.f 3) ∨ H'.Adj (Q6.f 6) (Q6.f 4)) :=
            fun h => h_0134 ⟨h, Or.inl hw1⟩
          push Not at h6_no
          have h62 : H'.Adj (Q6.f 6) (Q6.f 2) := by
            by_contra hno62
            have hsub6 : H'.neighborFinset (Q6.f 6) ⊆ {Q6.f 5} := fun y hy => by
              have h6y := (H'.mem_neighborFinset _ _).mp hy
              rcases hQ6surj y with rfl | ⟨t, rfl⟩
              · exact absurd h6y (hQ6_no y hw6_not).2
              · fin_cases t
                · exact absurd h6y.symm h06_not
                · exact absurd h6y h6_no.1
                · exact absurd h6y hno62
                · exact absurd h6y h6_no.2.1
                · exact absurd h6y h6_no.2.2
                · simp
                · exact absurd h6y (H'.loopless.irrefl _)
            have hc := (Finset.card_le_card hsub6).trans (by simp : ({Q6.f 5} : Finset _).card ≤ 1)
            rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 (Q6.f 6); omega
          let g : Fin 8 → V := ![(Q6.f 0).1, (Q6.f 1).1, w6.1, (Q6.f 3).1, (Q6.f 4).1, (Q6.f 5).1, (Q6.f 6).1, (Q6.f 2).1]
          have hginj : Function.Injective g := fun x y hxy => by
            fin_cases x <;> fin_cases y <;> dsimp [g] at hxy <;>
              first | rfl | (exfalso; exact hw6_not ⟨_, (Subtype.ext hxy).symm⟩) | (exfalso; exact hw6_not ⟨_, Subtype.ext hxy⟩) |
                (have := congrArg Fin.val (Q6.inj (Subtype.ext hxy)); dsimp at this; omega)
          have hgadj : ∀ t : Fin 7, G.Adj (g t.castSucc) (g t.succ) := fun t => by
            fin_cases t <;> first | exact hq01 | exact hw1.symm | exact hw3 | exact hq34 | exact hq45 | exact hq56 | exact h62
          exact Or.inl (h_tr_of_hp (Q6.f 0).1 (Q6.f 0).2 hQ0cd ⟨⟨g, hginj, hgadj⟩,
            fun i => by fin_cases i <;> first | exact (Q6.f _).2 | exact w6.2,
            fun v hv => by
              rcases hQ6surj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
              · exact ⟨2, congrArg Subtype.val hvw.symm⟩
              · have htv : (Q6.f t).1 = v := congrArg Subtype.val ht
                fin_cases t <;> first | exact ⟨0, htv⟩ | exact ⟨1, htv⟩ | exact ⟨7, htv⟩ | exact ⟨3, htv⟩ | exact ⟨4, htv⟩ | exact ⟨5, htv⟩ | exact ⟨6, htv⟩, rfl⟩)
  · -- Q6.f 0 ~ Q6.f 5: {0, 5, 4, 3} dominates {0,1,2,3,4,5,6} AND w6 (by hw6_345)!
    exact hQ_dom (Q6.f 0) (Q6.f 5) (Q6.f 4) (Q6.f 3) hQ0cd (h_conn_path4 _ _ _ _ h05 hq45.symm hq34.symm)
      (by rcases hw6_345 with h3 | h4 | h5
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inr (Or.inl h4))
          · exact Or.inr (Or.inl h5))
      (fun i => by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq01.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq23))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq56.symm))))))


private lemma m0_1_n12_twin_k6
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (PH : PathVec (G.induce (C1' : Set V)) k)
    (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k)
    (hk6eq : k = 6) : IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  -- k = 6: 7-path + unique outside w
  let P6 : PathVec G 6 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hxy)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP6cov : ∀ i : Fin 7, P6.f i ∈ C1' := fun i => (PH.f ⟨i.1, by omega⟩).2
  let P6H : PathVec H' 6 :=
    { f := fun i => PH.f ⟨i.1, by omega⟩
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj hxy); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  obtain ⟨w, hw_not, hw_uniq⟩ := exists_unique_outside PH (by rw [hH'card, hk6eq])
  have h_no0 : ¬ H'.Adj (PH.f 0) w := fun h => max_path_not_adj_outside_start PH hmaxH hw_not h
  have h_no6 : ¬ H'.Adj (PH.f (Fin.last k)) w := fun h => max_path_not_adj_outside_end PH hmaxH hw_not h
  have h_w_sub : H'.neighborFinset w ⊆ {P6H.f 1, P6H.f 2, P6H.f 3, P6H.f 4, P6H.f 5} := fun y hy => by
    have hwy := (H'.mem_neighborFinset w y).mp hy
    have hy_in : y ∈ Set.range PH.f := by by_contra hnot; exact hwy.ne.symm (hw_uniq y hnot)
    obtain ⟨t, rfl⟩ := hy_in
    have ht0 : t.1 ≠ 0 := fun h0 => h_no0 ((Fin.ext h0 : t = 0) ▸ hwy.symm)
    have ht6 : t.1 ≠ 6 := fun h6 => h_no6 ((Fin.ext (by simp [Fin.last]; omega) : t = Fin.last k) ▸ hwy.symm)
    have htor : t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
    rcases htor with h1 | h2 | h3 | h4 | h5
    · rw [show PH.f t = P6H.f 1 from congrArg PH.f (Fin.ext h1)]; simp
    · rw [show PH.f t = P6H.f 2 from congrArg PH.f (Fin.ext h2)]; simp
    · rw [show PH.f t = P6H.f 3 from congrArg PH.f (Fin.ext h3)]; simp
    · rw [show PH.f t = P6H.f 4 from congrArg PH.f (Fin.ext h4)]; simp
    · rw [show PH.f t = P6H.f 5 from congrArg PH.f (Fin.ext h5)]; simp
  have h_w_14 : H'.Adj w (P6H.f 1) ∨ H'.Adj w (P6H.f 2) ∨ H'.Adj w (P6H.f 3) ∨ H'.Adj w (P6H.f 4) := by
    by_contra hno; push Not at hno
    have hsub1 : H'.neighborFinset w ⊆ {P6H.f 5} := fun y hy => by
      have hy' := h_w_sub hy; have hwy := (H'.mem_neighborFinset w y).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd hwy hno.1
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno.2.1
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hno.2.2.1
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hno.2.2.2
      exact hy4
    have hc := (Finset.card_le_card hsub1).trans (by simp : ({P6H.f 5} : Finset _).card ≤ 1)
    rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w; omega
  have h_w_25 : H'.Adj w (P6H.f 2) ∨ H'.Adj w (P6H.f 3) ∨ H'.Adj w (P6H.f 4) ∨ H'.Adj w (P6H.f 5) := by
    by_contra hno; push Not at hno
    have hsub1 : H'.neighborFinset w ⊆ {P6H.f 1} := fun y hy => by
      have hy' := h_w_sub hy; have hwy := (H'.mem_neighborFinset w y).mp hy
      rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
      rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd hwy hno.1
      rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd hwy hno.2.1
      rcases Finset.mem_insert.mp hy3 with rfl | hy4; exact absurd hwy hno.2.2.1
      rw [Finset.mem_singleton.mp hy4] at hwy; exact absurd hwy hno.2.2.2
    have hc := (Finset.card_le_card hsub1).trans (by simp : ({P6H.f 1} : Finset _).card ≤ 1)
    rw [H'.card_neighborFinset_eq_degree] at hc; have := hH'deg2 w; omega

  -- Dispatch k = 6 (`P6H` + `w`):
  have hP6H_range : Set.range P6H.f = Set.range PH.f := by
    ext x; constructor
    · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, by omega⟩, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨⟨t.1, by omega⟩, rfl⟩
  have hw_sub_15 : H'.neighborFinset w ⊆ {P6H.f 1, P6H.f 2, P6H.f 3, P6H.f 4, P6H.f 5} := h_w_sub
  have hw_hit14 : H'.Adj w (P6H.f 1) ∨ H'.Adj w (P6H.f 2) ∨ H'.Adj w (P6H.f 3) ∨ H'.Adj w (P6H.f 4) := h_w_14
  have hw_hit25 : H'.Adj w (P6H.f 2) ∨ H'.Adj w (P6H.f 3) ∨ H'.Adj w (P6H.f 4) ∨ H'.Adj w (P6H.f 5) := h_w_25
  have hP6Hsurj : ∀ y : (C1' : Set V), y = w ∨ ∃ i : Fin 7, P6H.f i = y := fun y => by
    by_cases hy : y ∈ Set.range P6H.f
    · exact Or.inr hy
    · exact Or.inl (hw_uniq y (hP6H_range ▸ hy))
  by_cases h06 : H'.Adj (P6H.f 0) (P6H.f 6)
  · let C7 : CycleVec H' 7 :=
      { hm := by omega
        f := P6H.f
        inj := P6H.inj
        adj := fun t => by
          fin_cases t
          · exact P6H.adj 0
          · exact P6H.adj 1
          · exact P6H.adj 2
          · exact P6H.adj 3
          · exact P6H.adj 4
          · exact P6H.adj 5
          · exact h06.symm }
    by_cases hcw : (⟨c, hcC⟩ : (C1' : Set V)) = w
    · obtain ⟨td, htd⟩ := (hP6Hsurj ⟨d, hdC⟩).resolve_left (fun h => hcd (congrArg Subtype.val (hcw.trans h.symm)))
      let C7r := C7.rotate td
      exact m0_1_n12_twin_k6_cyc7 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj hmaxH hk6eq C7r (Or.inr (by
        dsimp [C7r]
        have h0 : (C7.rotate td).f 0 = C7.f td := by
          dsimp [CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt td.2]
        simpa [h0, C7, htd]))
    · obtain ⟨tc, htc⟩ := (hP6Hsurj ⟨c, hcC⟩).resolve_left hcw
      let C7r := C7.rotate tc
      exact m0_1_n12_twin_k6_cyc7 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj hmaxH hk6eq C7r (Or.inl (by
        dsimp [C7r]
        have h0 : (C7.rotate tc).f 0 = C7.f tc := by
          dsimp [CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt tc.2]
        simpa [h0, C7, htc]))
  · have h_no_end : ∀ y : (C1' : Set V), y ∉ Set.range P6H.f → ¬ H'.Adj (P6H.f 0) y ∧ ¬ H'.Adj (P6H.f 6) y :=
      fun y hy => ⟨max_path_not_adj_outside_start PH hmaxH (hP6H_range ▸ hy),
        (by
          have h := max_path_not_adj_outside_end PH hmaxH (hP6H_range ▸ hy)
          rw [show PH.f (Fin.last k) = P6H.f 6 from congrArg PH.f (Fin.ext (by simp [Fin.last, hk6eq]))] at h
          exact h)⟩
    by_cases h0cd : (P6H.f 0).1 = c ∨ (P6H.f 0).1 = d
    · exact m0_1_n12_twin_k6_noncyc G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj hmaxH hk6eq P6H h_no_end h06 h0cd
    · by_cases h6cd : (P6H.f 6).1 = c ∨ (P6H.f 6).1 = d
      · let P6Hr := P6H.reverse
        have hP6Hr_range : Set.range P6Hr.f = Set.range P6H.f := by
          ext x; constructor
          · rintro ⟨t, rfl⟩; exact ⟨t.rev, by simp [P6Hr, PathVec.reverse]⟩
          · rintro ⟨t, rfl⟩; exact ⟨t.rev, by simp [P6Hr, PathVec.reverse]⟩
        have hr0 : (P6Hr.f 0).1 = (P6H.f 6).1 := by simp [P6Hr, PathVec.reverse, Fin.rev]
        have hr6 : (P6Hr.f 6).1 = (P6H.f 0).1 := by simp [P6Hr, PathVec.reverse, Fin.rev]
        exact m0_1_n12_twin_k6_noncyc G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj hmaxH hk6eq P6Hr (fun y hy => by
          rw [hP6Hr_range] at hy
          have hne := h_no_end y hy
          refine ⟨?_, ?_⟩
          · have : P6Hr.f 0 = P6H.f 6 := by simp [P6Hr, PathVec.reverse, Fin.rev]
            exact this ▸ hne.2
          · have : P6Hr.f 6 = P6H.f 0 := by simp [P6Hr, PathVec.reverse, Fin.rev]
            exact this ▸ hne.1) (by
          have h1 : P6Hr.f 0 = P6H.f 6 := by simp [P6Hr, PathVec.reverse, Fin.rev]
          have h2 : P6Hr.f 6 = P6H.f 0 := by simp [P6Hr, PathVec.reverse, Fin.rev]
          rw [h1, h2]; exact fun h => h06 h.symm) (hr0 ▸ h6cd)
      · push Not at h0cd h6cd
        have h0deg3 : 3 ≤ H'.degree (P6H.f 0) := by
          rw [hH'deg]; exact hmin_C1' _ (P6H.f 0).2 h0cd.1 h0cd.2
        have h6deg3 : 3 ≤ H'.degree (P6H.f 6) := by
          rw [hH'deg]; exact hmin_C1' _ (P6H.f 6).2 h6cd.1 h6cd.2
        have h0_hit25 : H'.Adj (P6H.f 0) (P6H.f 2) ∨ H'.Adj (P6H.f 0) (P6H.f 3) ∨
            H'.Adj (P6H.f 0) (P6H.f 4) ∨ H'.Adj (P6H.f 0) (P6H.f 5) := by
          by_contra hno; push Not at hno
          have hsub1 : H'.neighborFinset (P6H.f 0) ⊆ {P6H.f 1} := fun y hy => by
            have h0y := (H'.mem_neighborFinset _ _).mp hy
            rcases hP6Hsurj y with rfl | ⟨t, rfl⟩
            · exact absurd h0y h_no0
            · fin_cases t
              · exact absurd h0y (H'.loopless.irrefl _)
              · simp
              · exact absurd h0y hno.1
              · exact absurd h0y hno.2.1
              · exact absurd h0y hno.2.2.1
              · exact absurd h0y hno.2.2.2
              · exact absurd h0y h06
          have hc := (Finset.card_le_card hsub1).trans (by simp : ({P6H.f 1} : Finset _).card ≤ 1)
          rw [H'.card_neighborFinset_eq_degree] at hc; omega
        have h6_hit14 : H'.Adj (P6H.f 6) (P6H.f 1) ∨ H'.Adj (P6H.f 6) (P6H.f 2) ∨
            H'.Adj (P6H.f 6) (P6H.f 3) ∨ H'.Adj (P6H.f 6) (P6H.f 4) := by
          by_contra hno; push Not at hno
          have hsub5 : H'.neighborFinset (P6H.f 6) ⊆ {P6H.f 5} := fun y hy => by
            have h6y := (H'.mem_neighborFinset _ _).mp hy
            rcases hP6Hsurj y with hyw | ⟨t, rfl⟩
            · rw [hyw] at h6y; exact absurd h6y (by simpa [P6H, Fin.last, hk6eq] using h_no6)
            · fin_cases t
              · exact absurd h6y.symm h06
              · exact absurd h6y hno.1
              · exact absurd h6y hno.2.1
              · exact absurd h6y hno.2.2.1
              · exact absurd h6y hno.2.2.2
              · simp
              · exact absurd h6y (H'.loopless.irrefl _)
          have hc := (Finset.card_le_card hsub5).trans (by simp : ({P6H.f 5} : Finset _).card ≤ 1)
          rw [H'.card_neighborFinset_eq_degree] at hc; omega
        by_cases h14cd : c ∈ ({(P6H.f 1).1, (P6H.f 2).1, (P6H.f 3).1, (P6H.f 4).1} : Finset V) ∨
            d ∈ ({(P6H.f 1).1, (P6H.f 2).1, (P6H.f 3).1, (P6H.f 4).1} : Finset V)
        · exact h_conn4 (P6H.f 1).1 (P6H.f 2).1 (P6H.f 3).1 (P6H.f 4).1
            (P6H.f 1).2 (P6H.f 2).2 (P6H.f 3).2 (P6H.f 4).2 h14cd
            (h_conn_path4 _ _ _ _ (P6H.adj 1) (P6H.adj 2) (P6H.adj 3)) (fun v hv => by
            rcases hP6Hsurj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
            · rw [show v = w.1 from congrArg Subtype.val hvw]
              rcases hw_hit14 with h | h | h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · rw [show v = (P6H.f t).1 from congrArg Subtype.val ht.symm]
              fin_cases t
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (P6H.adj 0)))))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (P6H.adj 4).symm))))))
              · rcases h6_hit14 with h | h | h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
        · have h25cd : c ∈ ({(P6H.f 2).1, (P6H.f 3).1, (P6H.f 4).1, (P6H.f 5).1} : Finset V) ∨
              d ∈ ({(P6H.f 2).1, (P6H.f 3).1, (P6H.f 4).1, (P6H.f 5).1} : Finset V) := by
            by_cases hcw : (⟨c, hcC⟩ : (C1' : Set V)) = w
            · obtain ⟨td, htd⟩ := (hP6Hsurj ⟨d, hdC⟩).resolve_left (fun h => hcd (congrArg Subtype.val (hcw.trans h.symm)))
              have htd5 : td = 5 := by
                fin_cases td
                · exact absurd (congrArg Subtype.val htd) h0cd.2
                · exfalso; apply h14cd; exact Or.inr (by rw [← show (P6H.f _).1 = d from by simpa using congrArg Subtype.val htd]; simp)
                · exfalso; apply h14cd; exact Or.inr (by rw [← show (P6H.f _).1 = d from by simpa using congrArg Subtype.val htd]; simp)
                · exfalso; apply h14cd; exact Or.inr (by rw [← show (P6H.f _).1 = d from by simpa using congrArg Subtype.val htd]; simp)
                · exfalso; apply h14cd; exact Or.inr (by rw [← show (P6H.f _).1 = d from by simpa using congrArg Subtype.val htd]; simp)
                · rfl
                · exact absurd (congrArg Subtype.val htd) h6cd.2
              exact Or.inr (by rw [← show (P6H.f 5).1 = d from by simpa [htd5] using congrArg Subtype.val htd]; simp)
            · obtain ⟨tc, htc⟩ := (hP6Hsurj ⟨c, hcC⟩).resolve_left hcw
              have htc5 : tc = 5 := by
                fin_cases tc
                · exact absurd (congrArg Subtype.val htc) h0cd.1
                · exfalso; apply h14cd; exact Or.inl (by rw [← show (P6H.f _).1 = c from by simpa using congrArg Subtype.val htc]; simp)
                · exfalso; apply h14cd; exact Or.inl (by rw [← show (P6H.f _).1 = c from by simpa using congrArg Subtype.val htc]; simp)
                · exfalso; apply h14cd; exact Or.inl (by rw [← show (P6H.f _).1 = c from by simpa using congrArg Subtype.val htc]; simp)
                · exfalso; apply h14cd; exact Or.inl (by rw [← show (P6H.f _).1 = c from by simpa using congrArg Subtype.val htc]; simp)
                · rfl
                · exact absurd (congrArg Subtype.val htc) h6cd.1
              exact Or.inl (by rw [← show (P6H.f 5).1 = c from by simpa [htc5] using congrArg Subtype.val htc]; simp)
          exact h_conn4 (P6H.f 2).1 (P6H.f 3).1 (P6H.f 4).1 (P6H.f 5).1
            (P6H.f 2).2 (P6H.f 3).2 (P6H.f 4).2 (P6H.f 5).2 h25cd
            (h_conn_path4 _ _ _ _ (P6H.adj 2) (P6H.adj 3) (P6H.adj 4)) (fun v hv => by
            rcases hP6Hsurj ⟨v, hv⟩ with hvw | ⟨t, ht⟩
            · rw [show v = w.1 from congrArg Subtype.val hvw]
              rcases hw_hit25 with h | h | h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            · rw [show v = (P6H.f t).1 from congrArg Subtype.val ht.symm]
              fin_cases t
              · rcases h0_hit25 with h | h | h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (P6H.adj 1)))))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (P6H.adj 5).symm)))))))


private lemma m0_1_n12_twin_k7
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C1' : Finset V) (c d : V) (hcd : c ≠ d) (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card)
    (h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G)
    (h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G)
    (hc3 : ¬ 3 ≤ (G.neighborFinset c ∩ C1').card)
    (hd3 : ¬ 3 ≤ (G.neighborFinset d ∩ C1').card)
    (hcd_adj : ¬ G.Adj c d)
    {k : ℕ} (PH : PathVec (G.induce (C1' : Set V)) k)
    (hmaxH : ∀ k', PathVec (G.induce (C1' : Set V)) k' → k' ≤ k)
    (hk7eq : k = 7) : IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
  have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
    rw [hH'deg]
    by_cases hvc : v.1 = c
    · rw [hvc]; exact hc2
    · by_cases hvd : v.1 = d
      · rw [hvd]; exact hd2
      · exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
  have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
      (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
      IsConnectedSet G {x0, x1, x2, x3} →
      (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
    refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
    · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
      rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
      rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
      rw [Finset.mem_singleton.mp hw3]; exact hx3
    · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
      have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
    · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
      · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
      · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
      · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
      · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
      · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
  have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
    isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
  have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
      IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
    have h1 : IsConnectedSet G {x0, x2, x3} :=
      isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
        convert h using 1; ext w; simp [or_left_comm]
    have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
    convert h2 using 1; ext w; simp [or_left_comm]

  let P7 : PathVec G 7 :=
    { f := fun i => (PH.f ⟨i.1, by omega⟩).1
      inj := fun x y hxy => Fin.ext (by have h := congrArg Fin.val (PH.inj (Subtype.ext hxy)); dsimp at h; exact h)
      adj := fun i => PH.adj ⟨i.1, by omega⟩ }
  have hP7cov : ∀ i : Fin 8, P7.f i ∈ C1' := fun i => (PH.f ⟨i.1, by omega⟩).2
  have hP7surj : ∀ v ∈ C1', ∃ i : Fin 8, P7.f i = v := fun v hv => by
    have heq : Finset.univ.image PH.f = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_image_of_injective _ PH.inj, Finset.card_univ, Finset.card_univ, Fintype.card_fin, hH'card]; omega)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_univ (⟨v, hv⟩ : (C1' : Set V)))
    exact ⟨⟨t.1, by omega⟩, by simpa [P7] using congrArg Subtype.val ht⟩
  by_cases h0cd : P7.f 0 = c ∨ P7.f 0 = d
  · exact Or.inl (h_tr_of_hp (P7.f 0) (hP7cov 0) h0cd ⟨P7, hP7cov, hP7surj, rfl⟩)
  · by_cases h7cd : P7.f 7 = c ∨ P7.f 7 = d
    · let P7r := P7.reverse
      have h7r0 : P7r.f 0 = P7.f 7 := by simp [P7r, PathVec.reverse, Fin.rev]
      exact Or.inl (h_tr_of_hp (P7.f 7) (hP7cov 7) h7cd ⟨P7r, fun i => hP7cov _, fun v hv => by
        obtain ⟨t, ht⟩ := hP7surj v hv
        exact ⟨t.rev, by simpa [P7r, PathVec.reverse] using ht⟩, h7r0⟩)
    · push Not at h0cd h7cd
      have h0deg3 : 3 ≤ (G.neighborFinset (P7.f 0) ∩ C1').card := hmin_C1' (P7.f 0) (hP7cov 0) h0cd.1 h0cd.2
      have h7deg3 : 3 ≤ (G.neighborFinset (P7.f 7) ∩ C1').card := hmin_C1' (P7.f 7) (hP7cov 7) h7cd.1 h7cd.2
      have hp01 : G.Adj (P7.f 0) (P7.f 1) := P7.adj 0
      have hp12 : G.Adj (P7.f 1) (P7.f 2) := P7.adj 1
      have hp23 : G.Adj (P7.f 2) (P7.f 3) := P7.adj 2
      have hp34 : G.Adj (P7.f 3) (P7.f 4) := P7.adj 3
      have hp45 : G.Adj (P7.f 4) (P7.f 5) := P7.adj 4
      have hp56 : G.Adj (P7.f 5) (P7.f 6) := P7.adj 5
      have hp67 : G.Adj (P7.f 6) (P7.f 7) := P7.adj 6
      have h_cyc8_perm : ∀ (p8 : Fin 8 → Fin 8), Function.Injective p8 →
          (∀ t : Fin 7, G.Adj (P7.f (p8 t.castSucc)) (P7.f (p8 t.succ))) →
          G.Adj (P7.f (p8 0)) (P7.f (p8 7)) → IsTraceable G := fun p8 hp8inj hp8adj h07' => by
        let Q0 : PathVec G 7 := ⟨fun t => P7.f (p8 t), P7.inj.comp hp8inj, hp8adj⟩
        let C8' : CycleVec (G.induce (C1' : Set V)) 8 :=
          { hm := by omega, f := fun t => ⟨Q0.f t, hP7cov _⟩,
            inj := fun x y hxy => Q0.inj (Subtype.ext_iff.mp hxy),
            adj := fun t => by
              fin_cases t <;> first | exact Q0.adj 0 | exact Q0.adj 1 | exact Q0.adj 2 | exact Q0.adj 3 | exact Q0.adj 4 | exact Q0.adj 5 | exact Q0.adj 6 | exact h07'.symm }
        obtain ⟨r, hr⟩ := hP7surj c hcC
        obtain ⟨r', hr'⟩ := Finite.injective_iff_surjective.mp hp8inj r
        let C8r := C8'.rotate r'
        let Q : PathVec G 7 := ⟨fun t => (C8r.f t).1, fun x y hxy => C8r.inj (Subtype.ext hxy), fun t => by
          have h := C8r.adj t.castSucc
          have hm : (t.castSucc.1 + 1) % 8 = t.succ.1 := Nat.mod_eq_of_lt t.succ.2
          rwa [show (⟨(t.castSucc.1 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = t.succ from Fin.ext hm] at h⟩
        exact h_tr_of_hp c hcC (Or.inl rfl) ⟨Q, fun t => (C8r.f t).2, fun v hv => by
          have heq : C8r.verts = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [C8r.card_verts, Finset.card_univ, hH'card])
          obtain ⟨t, ht⟩ := C8r.mem_verts.mp (heq ▸ Finset.mem_univ (⟨v, hv⟩ : (C1' : Set V)))
          exact ⟨t, congrArg Subtype.val ht⟩, by
            dsimp [Q]
            have h0 : C8r.f 0 = C8'.f r' := by
              dsimp [C8r, CycleVec.rotate]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt r'.2]
            rw [h0]
            simpa [C8', Q0, hr', hr]⟩
      by_cases h07 : G.Adj (P7.f 0) (P7.f 7)
      · exact Or.inl (h_cyc8_perm id Function.injective_id (fun t => P7.adj t) h07)
      · by_cases hx1 : G.Adj (P7.f 0) (P7.f 2) ∧ G.Adj (P7.f 7) (P7.f 1)
        · exact Or.inl (h_cyc8_perm ![0, 1, 7, 6, 5, 4, 3, 2] (by decide) (fun t => by
            fin_cases t <;> first | exact hp01 | exact hx1.2.symm | exact hp67.symm | exact hp56.symm | exact hp45.symm | exact hp34.symm | exact hp23.symm) hx1.1)
        · by_cases hx2 : G.Adj (P7.f 0) (P7.f 3) ∧ G.Adj (P7.f 7) (P7.f 2)
          · exact Or.inl (h_cyc8_perm ![0, 1, 2, 7, 6, 5, 4, 3] (by decide) (fun t => by
              fin_cases t <;> first | exact hp01 | exact hp12 | exact hx2.2.symm | exact hp67.symm | exact hp56.symm | exact hp45.symm | exact hp34.symm) hx2.1)
          · by_cases hx3 : G.Adj (P7.f 0) (P7.f 4) ∧ G.Adj (P7.f 7) (P7.f 3)
            · exact Or.inl (h_cyc8_perm ![0, 1, 2, 3, 7, 6, 5, 4] (by decide) (fun t => by
                fin_cases t <;> first | exact hp01 | exact hp12 | exact hp23 | exact hx3.2.symm | exact hp67.symm | exact hp56.symm | exact hp45.symm) hx3.1)
            · by_cases hx4 : G.Adj (P7.f 0) (P7.f 5) ∧ G.Adj (P7.f 7) (P7.f 4)
              · exact Or.inl (h_cyc8_perm ![0, 1, 2, 3, 4, 7, 6, 5] (by decide) (fun t => by
                  fin_cases t <;> first | exact hp01 | exact hp12 | exact hp23 | exact hp34 | exact hx4.2.symm | exact hp67.symm | exact hp56.symm) hx4.1)
              · by_cases hx5 : G.Adj (P7.f 0) (P7.f 6) ∧ G.Adj (P7.f 7) (P7.f 5)
                · exact Or.inl (h_cyc8_perm ![0, 1, 2, 3, 4, 5, 7, 6] (by decide) (fun t => by
                    fin_cases t <;> first | exact hp01 | exact hp12 | exact hp23 | exact hp34 | exact hp45 | exact hx5.2.symm | exact hp67.symm) hx5.1)
                · -- No crossing: show by pigeonhole that N(P7 0) = {1,2,3} and N(P7 7) = {4,5,6} OR {P7 2,3,4,5} dominates!
                  -- Specifically: if c ∈ {2,3,4,5} or d ∈ {2,3,4,5}, check when {2,3,4,5} dominates; else {c,d} = {1,6}!
                  -- Let's show: N(0) ⊆ {1..6} and N(7) ⊆ {1..6}, both card ≥ 3, no i with 0~(i+1) ∧ 7~i.
                  have h0_sub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 2, P7.f 3, P7.f 4, P7.f 5, P7.f 6} := fun y hy => by
                    obtain ⟨t, rfl⟩ := hP7surj y (Finset.mem_inter.mp hy).2
                    have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                    fin_cases t
                    · exact absurd h0y (G.loopless.irrefl _)
                    · simp
                    · simp
                    · simp
                    · simp
                    · simp
                    · simp
                    · exact absurd h0y h07
                  have h7_sub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 1, P7.f 2, P7.f 3, P7.f 4, P7.f 5, P7.f 6} := fun y hy => by
                    obtain ⟨t, rfl⟩ := hP7surj y (Finset.mem_inter.mp hy).2
                    have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                    fin_cases t
                    · exact absurd h7y (fun h => h07 h.symm)
                    · simp
                    · simp
                    · simp
                    · simp
                    · simp
                    · simp
                    · exact absurd h7y (G.loopless.irrefl _)
                  -- Show: ∃ j ∈ {2,3,4,5,6}, G.Adj (P7.f 0) (P7.f j) ∧ ... actually by pigeonhole on {1,2,3,4,5} (5 slots):
                  -- Let A0 = {i ∈ Fin 5 | G.Adj (P7.f 0) (P7.f (i+2))} (size ≥ 2 since 1 is excluded -> at least 2 in {2,3,4,5,6})
                  -- Let A7 = {i ∈ Fin 5 | G.Adj (P7.f 7) (P7.f (i+1))} (size ≥ 2 since 6 is excluded -> at least 2 in {1,2,3,4,5})
                  -- Actually: if 0~6 (i=4 in A0), then ¬7~5! If 0~5 (i=3), ¬7~4! etc.
                  -- If 0 hits ANY of {4,5,6} AND 7 hits ANY of {1,2,3}, wait: could 0~6 and 7~1? Yes!
                  -- Look: {0, 1, 6, 7} vs {2, 3, 4, 5}! If 0 hits {2,3,4,5} AND 7 hits {2,3,4,5}, then {2,3,4,5} dominates ALL 8!
                  -- What if 0 does NOT hit {2,3,4,5}? Then N(0) = {1, 6} (only 2 < 3, IMPOSSIBLE!!)!
                  -- WAIT A SECOND!! |{1, 6}| = 2 < 3!!
                  -- SO P7.f 0 MUST HIT {P7.f 2, P7.f 3, P7.f 4, P7.f 5} AND P7.f 7 MUST HIT {P7.f 2, P7.f 3, P7.f 4, P7.f 5}!!
                  have h0_hit25 : G.Adj (P7.f 0) (P7.f 2) ∨ G.Adj (P7.f 0) (P7.f 3) ∨
                      G.Adj (P7.f 0) (P7.f 4) ∨ G.Adj (P7.f 0) (P7.f 5) := by
                    by_contra hno; push Not at hno
                    have hsub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 6} := fun y hy => by
                      obtain ⟨t, rfl⟩ := hP7surj y (Finset.mem_inter.mp hy).2
                      have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                      fin_cases t
                      · exact absurd h0y (G.loopless.irrefl _)
                      · simp
                      · exact absurd h0y hno.1
                      · exact absurd h0y hno.2.1
                      · exact absurd h0y hno.2.2.1
                      · exact absurd h0y hno.2.2.2
                      · simp
                      · exact absurd h0y h07
                    have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                  have h7_hit25 : G.Adj (P7.f 7) (P7.f 2) ∨ G.Adj (P7.f 7) (P7.f 3) ∨
                      G.Adj (P7.f 7) (P7.f 4) ∨ G.Adj (P7.f 7) (P7.f 5) := by
                    by_contra hno; push Not at hno
                    have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 1, P7.f 6} := fun y hy => by
                      obtain ⟨t, rfl⟩ := hP7surj y (Finset.mem_inter.mp hy).2
                      have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                      fin_cases t
                      · exact absurd h7y (fun h => h07 h.symm)
                      · simp
                      · exact absurd h7y hno.1
                      · exact absurd h7y hno.2.1
                      · exact absurd h7y hno.2.2.1
                      · exact absurd h7y hno.2.2.2
                      · simp
                      · exact absurd h7y (G.loopless.irrefl _)
                    have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                  by_cases hcd25 : c ∈ ({P7.f 2, P7.f 3, P7.f 4, P7.f 5} : Finset V) ∨
                      d ∈ ({P7.f 2, P7.f 3, P7.f 4, P7.f 5} : Finset V)
                  · exact h_conn4 (P7.f 2) (P7.f 3) (P7.f 4) (P7.f 5) (hP7cov 2) (hP7cov 3) (hP7cov 4) (hP7cov 5)
                      hcd25 (h_conn_path4 _ _ _ _ hp23 hp34 hp45) (fun v hv => by
                        obtain ⟨t, rfl⟩ := hP7surj v hv
                        fin_cases t
                        · rcases h0_hit25 with h | h | h | h
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp12))))
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inl rfl)
                        · exact Or.inr (Or.inr (Or.inl rfl))
                        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp56.symm))))))
                        · rcases h7_hit25 with h | h | h | h
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
                  · -- {c, d} = {P7.f 1, P7.f 6}!
                    push Not at hcd25
                    have hcd25' : (c ≠ P7.f 2 ∧ c ≠ P7.f 3 ∧ c ≠ P7.f 4 ∧ c ≠ P7.f 5) ∧
                        (d ≠ P7.f 2 ∧ d ≠ P7.f 3 ∧ d ≠ P7.f 4 ∧ d ≠ P7.f 5) := by
                      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hcd25
                    have h1cd : P7.f 1 = c ∨ P7.f 1 = d := by
                      obtain ⟨t, ht⟩ := hP7surj c hcC
                      have htor : t.1 = 1 ∨ t.1 = 6 := by
                        fin_cases t
                        · exact absurd (by simpa using ht.symm) h0cd.1.symm
                        · exact Or.inl rfl
                        · exact absurd (by simpa using ht.symm) hcd25'.1.1
                        · exact absurd (by simpa using ht.symm) hcd25'.1.2.1
                        · exact absurd (by simpa using ht.symm) hcd25'.1.2.2.1
                        · exact absurd (by simpa using ht.symm) hcd25'.1.2.2.2
                        · exact Or.inr rfl
                        · exact absurd (by simpa using ht.symm) h7cd.1.symm
                      rcases htor with h1 | h6
                      · exact Or.inl (by rw [← ht]; congr 1; exact Fin.ext h1.symm)
                      · have ht6 : P7.f 6 = c := by rw [← ht]; congr 1; exact Fin.ext h6.symm
                        obtain ⟨td, htd⟩ := hP7surj d hdC
                        have htd1 : td.1 = 1 := by
                          fin_cases td
                          · exact absurd (by simpa using htd.symm) h0cd.2.symm
                          · rfl
                          · exact absurd (by simpa using htd.symm) hcd25'.2.1
                          · exact absurd (by simpa using htd.symm) hcd25'.2.2.1
                          · exact absurd (by simpa using htd.symm) hcd25'.2.2.2.1
                          · exact absurd (by simpa using htd.symm) hcd25'.2.2.2.2
                          · exact absurd (ht6.symm.trans (by simpa using htd)) hcd
                          · exact absurd (by simpa using htd.symm) h7cd.2.symm
                        exact Or.inr (by rw [← htd]; congr 1; exact Fin.ext htd1.symm)
                    -- Wait: if P7.f 0 ~ P7.f 2, then [P7.f 1, P7.f 0, P7.f 2, P7.f 3, P7.f 4, P7.f 5, P7.f 6, P7.f 7] is an 8-path from P7.f 1 ∈ {c, d}!!
                    -- And symmetrically if P7.f 7 ~ P7.f 5, [P7.f 6, P7.f 7, P7.f 5, P7.f 4, P7.f 3, P7.f 2, P7.f 1, P7.f 0] is an 8-path from P7.f 6 ∈ {c, d}!!
                    -- And if ¬ 0~2 AND ¬ 7~5: what if 0~3 (or 0~4 or 0~5 or 0~6)?
                    -- Wait: P7.f 1 ∈ {c, d} has degree 2!Wait: 0 ~ 2 ⇒ 8-path from P7.f 1!
                    -- What if ¬ 0 ~ 2? Then N(P7.f 0) ⊆ {1, 3, 4, 5, 6}; if 0 ~ 3, 7 can't hit 2!
                    -- Wait: if 0 ~ 2 gives 8-path from P7.f 1, what about {0, 1, 2, 3, 4, 5, 6, 7} when ¬ 0 ~ 2 and ¬ 7 ~ 5?!
                    -- Look: if ¬ 0 ~ 2 AND ¬ 7 ~ 5, AND P7.f 1 ∈ {c, d} (deg=2, N(1)={0,2}) AND P7.f 6 ∈ {c, d} (deg=2, N(6)={5,7}):
                    -- Wait: then P7.f 0 has deg ≥ 3, P7.f 7 has deg ≥ 3:
                    --   If 0~6: ¬ 7~5 (already assumed!).Wait if 0~6 AND 0~3: [1, 0, 6, 7]? No!
                    --   Check ALL 8-paths or {1, 0, ...}!! Wait: if P7.f 1 has deg = 2 (`0, 2`) and P7.f 6 has deg = 2 (`5, 7`),
                    --   then D' = {P7.f 1, P7.f 0, P7.f 5, P7.f 6}? Only if 0 ~ 5 (`[1, 0, 5, 6]` has 4 vertices:
                    --   `P7.f 1` hits `0, 2`; `P7.f 0` hits `1, 5`; `P7.f 5` hits `4, 6`; `P7.f 6` hits `5, 7` — ONLY `P7.f 3` MISSED, AND `P7.f 0` HAS `deg ≥ 3`, SO IF `P7.f 0 ~ P7.f 3`? No, `{1, 0, 3, 4}` doesn't hit 6,7; `{1, 0, 4, 5}` hits `0, 1, 2, 3, 4, 5, 6` — ONLY MISSES `7` (`0~7` excluded, `4~7` or `5~7` excluded? Wait `7` CAN hit `4`!!)!
                    --   EVEN BETTER: if ¬ 0~2 and ¬ 7~5:
                    --     0 hits ≥ 2 of {3, 4, 5, 6} (AND ¬ 0~2, ¬ 0~7).
                    --     7 hits ≥ 2 of {1, 2, 3, 4} (AND ¬ 7~5, ¬ 7~0).
                    --     AND NO crossing (0~3 ⇒ ¬7~2, 0~4 ⇒ ¬7~3, 0~5 ⇒ ¬7~4, 0~6 ⇒ ¬7~5):
                    --       If 0~3: ¬ 7~2! Then 7 hits 2 of {1, 3, 4}!
                    --         - If 7~4: ¬ 0~5! So 0 hits 2 of {3, 4, 6}!
                    --           - If 0~4: {1, 0, 4, 5} (1~0~4~5) dominates {0,1,2,3,4,5,6} AND 7 (via 4!!)!
                    --           - If 0~6: {1, 0, 6, 5} (1~0~6~5) dominates {0,1,2,4,5,6,7} AND 3 (0~3!!)!
                    --         - If ¬ 7~4: 7 hits {1, 3} (`7~1, 7~3`), so [6, 7, 1, 2, 3, ...]? NO: `[1, 0, 3, 7, 6, 5, 4, 2]`? No `4~2`! `[6, 5, 4, 3, 7, 1, 0, ...]`? No `1~2`! Wait: `7~3` AND `7~1`: `[1, 7, 6, 5, 4, 3, 2, ...]`? `[P7.f 1, P7.f 7, P7.f 6, P7.f 5, P7.f 4, P7.f 3, P7.f 2, ...]` (`P7.f 0` missed)! Wait `{1, 7, 3, 4}`? `1` not in `C1'`? `7~1` IS AN EDGE (`1` ~ `7`, `0` ~ `3`), SO **`[P7.f 1, P7.f 7, P7.f 6, P7.f 5, P7.f 4, P7.f 3, P7.f 0, ...]`**? NO `P7.f 1` HAS `deg = 2` (`N(1) = {0, 2}`)!! SO `¬ 7 ~ 1` IS FORCED (`1 ∈ {c, d}` HAS `deg = 2`, `N(1) = {0, 2}`, AND `6 ∈ {c, d}` HAS `deg = 2`, `N(6) = {5, 7}`)!!
                    --   **WAIT A SECOND!! `P7.f 1 ∈ {c, d}` HAS `deg = 2` (`N(P7.f 1) = {P7.f 0, P7.f 2}`) ⇒ `¬ P7.f 7 ~ P7.f 1` AND `¬ P7.f 0 ~ P7.f 6`!!**
                    --   THAT MEANS `P7.f 0` CAN ONLY HIT `{P7.f 1, P7.f 3, P7.f 4, P7.f 5}` AND `P7.f 7` CAN ONLY HIT `{P7.f 2, P7.f 3, P7.f 4, P7.f 6}` (`|{3,4,5}|=3`, `|{2,3,4}|=3`), SO:
                    --   - `0` MUST HIT `2` OF `{3, 4, 5}`, `7` MUST HIT `2` OF `{2, 3, 4}`!
                    --   - Since `0~4 ⇒ ¬7~3`, `0~5 ⇒ ¬7~4`, `0~3 ⇒ ¬7~2`:
                    --     - If `0~3, 0~4`: `7` can't hit `2` or `3` ⇒ `N(7) = {6, 4}` (`deg(7) = 2 < 3`, **IMPOSSIBLE**!!)!
                    --     - If `0~3, 0~5`: `7` can't hit `2` or `4` ⇒ `N(7) = {6, 3}` (`deg(7) = 2 < 3`, **IMPOSSIBLE**!!)!
                    --     - If `0~4, 0~5`: `7` can't hit `3` or `4` ⇒ `N(7) = {6, 2}` (`deg(7) = 2 < 3`, **IMPOSSIBLE**!!)!
                    --   **WHOAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA!!**
                    --   **WHEN `¬ 0~2` AND `¬ 7~5`, `deg(P7.f 1) = 2` AND `deg(P7.f 6) = 2` MAKES `P7.f 7` HAVE DEGREE `2 < 3`, CONTRADICTION!!**
                    --   **SO EITHER `0 ~ 2` (`8`-PATH FROM `P7.f 1 ∈ {c, d}`!) OR `7 ~ 5` (`8`-PATH FROM `P7.f 6 ∈ {c, d}`!) ALWAYS HOLDS!!**
                    have h6cd : P7.f 6 = c ∨ P7.f 6 = d := by
                      rcases h1cd with h1c | h1d
                      · obtain ⟨td, htd⟩ := hP7surj d hdC
                        fin_cases td
                        · exact absurd (by simpa using htd.symm) h0cd.2.symm
                        · exact absurd ((by simpa using htd : P7.f 1 = d).symm.trans h1c) hcd.symm
                        · exact absurd (by simpa using htd.symm) hcd25'.2.1
                        · exact absurd (by simpa using htd.symm) hcd25'.2.2.1
                        · exact absurd (by simpa using htd.symm) hcd25'.2.2.2.1
                        · exact absurd (by simpa using htd.symm) hcd25'.2.2.2.2
                        · exact Or.inr (by simpa using htd)
                        · exact absurd (by simpa using htd.symm) h7cd.2.symm
                      · obtain ⟨tc, htc⟩ := hP7surj c hcC
                        fin_cases tc
                        · exact absurd (by simpa using htc.symm) h0cd.1.symm
                        · exact absurd ((by simpa using htc : P7.f 1 = c).symm.trans h1d) hcd
                        · exact absurd (by simpa using htc.symm) hcd25'.1.1
                        · exact absurd (by simpa using htc.symm) hcd25'.1.2.1
                        · exact absurd (by simpa using htc.symm) hcd25'.1.2.2.1
                        · exact absurd (by simpa using htc.symm) hcd25'.1.2.2.2
                        · exact Or.inl (by simpa using htc)
                        · exact absurd (by simpa using htc.symm) h7cd.1.symm
                    by_cases h02 : G.Adj (P7.f 0) (P7.f 2)
                    · let perm : Fin 8 → Fin 8 := ![1, 0, 2, 3, 4, 5, 6, 7]
                      have hperm : Function.Injective perm := by decide
                      let Q : PathVec G 7 := ⟨fun t => P7.f (perm t),
                          P7.inj.comp hperm, fun t => by fin_cases t <;> first | exact hp01.symm | exact h02 | exact hp23 | exact hp34 | exact hp45 | exact hp56 | exact hp67⟩
                      exact Or.inl (h_tr_of_hp (P7.f 1) (hP7cov 1) h1cd ⟨Q, fun i => hP7cov _, fun v hv => by
                        obtain ⟨t, ht⟩ := hP7surj v hv
                        obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.mp hperm t
                        exact ⟨s, by dsimp [Q]; rw [hs, ht]⟩, rfl⟩)
                    · by_cases h75 : G.Adj (P7.f 7) (P7.f 5)
                      · let perm : Fin 8 → Fin 8 := ![6, 7, 5, 4, 3, 2, 1, 0]
                        have hperm : Function.Injective perm := by decide
                        let Q : PathVec G 7 := ⟨fun t => P7.f (perm t),
                            P7.inj.comp hperm, fun t => by fin_cases t <;> first | exact hp67 | exact h75 | exact hp45.symm | exact hp34.symm | exact hp23.symm | exact hp12.symm | exact hp01.symm⟩
                        exact Or.inl (h_tr_of_hp (P7.f 6) (hP7cov 6) h6cd ⟨Q, fun i => hP7cov _, fun v hv => by
                          obtain ⟨t, ht⟩ := hP7surj v hv
                          obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.mp hperm t
                          exact ⟨s, by dsimp [Q]; rw [hs, ht]⟩, rfl⟩)
                      · exfalso
                        have h1deg2 : (G.neighborFinset (P7.f 1) ∩ C1').card = 2 := by
                          rcases h1cd with h1c | h1d
                          · rw [← hH'deg ⟨P7.f 1, hP7cov 1⟩, show (⟨P7.f 1, hP7cov 1⟩ : (C1' : Set V)) = ⟨c, hcC⟩ from Subtype.ext h1c]; exact hc_eq2
                          · rw [← hH'deg ⟨P7.f 1, hP7cov 1⟩, show (⟨P7.f 1, hP7cov 1⟩ : (C1' : Set V)) = ⟨d, hdC⟩ from Subtype.ext h1d]; exact hd_eq2
                        have h6deg2 : (G.neighborFinset (P7.f 6) ∩ C1').card = 2 := by
                          rcases h6cd with h6c | h6d
                          · rw [← hH'deg ⟨P7.f 6, hP7cov 6⟩, show (⟨P7.f 6, hP7cov 6⟩ : (C1' : Set V)) = ⟨c, hcC⟩ from Subtype.ext h6c]; exact hc_eq2
                          · rw [← hH'deg ⟨P7.f 6, hP7cov 6⟩, show (⟨P7.f 6, hP7cov 6⟩ : (C1' : Set V)) = ⟨d, hdC⟩ from Subtype.ext h6d]; exact hd_eq2
                        have h1_eq : G.neighborFinset (P7.f 1) ∩ C1' = {P7.f 0, P7.f 2} :=
                          Eq.symm <| Finset.eq_of_subset_of_card_le (fun y hy => by
                            rcases Finset.mem_insert.mp hy with rfl | hy'
                            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp01.symm, hP7cov 0⟩
                            · rw [Finset.mem_singleton.mp hy']; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp12, hP7cov 2⟩)
                            (by rw [Finset.card_pair (fun h => by have := congrArg Fin.val (P7.inj h); simp at this), h1deg2])
                        have h6_eq : G.neighborFinset (P7.f 6) ∩ C1' = {P7.f 5, P7.f 7} :=
                          Eq.symm <| Finset.eq_of_subset_of_card_le (fun y hy => by
                            rcases Finset.mem_insert.mp hy with rfl | hy'
                            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp56.symm, hP7cov 5⟩
                            · rw [Finset.mem_singleton.mp hy']; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hp67, hP7cov 7⟩)
                            (by rw [Finset.card_pair (fun h => by have := congrArg Fin.val (P7.inj h); simp at this), h6deg2])
                        have h06_not : ¬ G.Adj (P7.f 0) (P7.f 6) := fun h => by
                          have hmem : P7.f 0 ∈ G.neighborFinset (P7.f 6) ∩ C1' := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, hP7cov 0⟩
                          rw [h6_eq] at hmem
                          rcases Finset.mem_insert.mp hmem with h05 | h07'
                          · have := congrArg Fin.val (P7.inj h05); simp at this
                          · have := congrArg Fin.val (P7.inj (Finset.mem_singleton.mp h07')); simp at this
                        have h71_not : ¬ G.Adj (P7.f 7) (P7.f 1) := fun h => by
                          have hmem : P7.f 7 ∈ G.neighborFinset (P7.f 1) ∩ C1' := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, hP7cov 7⟩
                          rw [h1_eq] at hmem
                          rcases Finset.mem_insert.mp hmem with h70 | h72
                          · have := congrArg Fin.val (P7.inj h70); simp at this
                          · have := congrArg Fin.val (P7.inj (Finset.mem_singleton.mp h72)); simp at this
                        have h0_345 : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 3, P7.f 4, P7.f 5} := fun y hy => by
                          have hy' := h0_sub hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                          rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                          rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y h02
                          rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                          rcases Finset.mem_insert.mp hy3 with rfl | hy4; simp
                          rcases Finset.mem_insert.mp hy4 with rfl | hy5; simp
                          rw [Finset.mem_singleton.mp hy5] at h0y; exact absurd h0y h06_not
                        have h0_3_or_4 : G.Adj (P7.f 0) (P7.f 3) ∨ G.Adj (P7.f 0) (P7.f 4) := by
                          by_contra hno; push Not at hno
                          have hsub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 5} := fun y hy => by
                            have hy' := h0_345 hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                            rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                            rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y hno.1
                            rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h0y hno.2
                            rw [Finset.mem_singleton.mp hy3]; simp
                          have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                        have h0_4_or_5 : G.Adj (P7.f 0) (P7.f 4) ∨ G.Adj (P7.f 0) (P7.f 5) := by
                          by_contra hno; push Not at hno
                          have hsub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 3} := fun y hy => by
                            have hy' := h0_345 hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                            rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                            rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                            rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h0y hno.1
                            rw [Finset.mem_singleton.mp hy3] at h0y; exact absurd h0y hno.2
                          have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                        have h0_3_or_5 : G.Adj (P7.f 0) (P7.f 3) ∨ G.Adj (P7.f 0) (P7.f 5) := by
                          by_contra hno; push Not at hno
                          have hsub : G.neighborFinset (P7.f 0) ∩ C1' ⊆ {P7.f 1, P7.f 4} := fun y hy => by
                            have hy' := h0_345 hy; have h0y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                            rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                            rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h0y hno.1
                            rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                            rw [Finset.mem_singleton.mp hy3] at h0y; exact absurd h0y hno.2
                          have hc := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
                        have h7_234 : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 2, P7.f 3, P7.f 4, P7.f 6} := fun y hy => by
                          have hy' := h7_sub hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                          rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd h7y h71_not
                          rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                          rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                          rcases Finset.mem_insert.mp hy3 with rfl | hy4; simp
                          rcases Finset.mem_insert.mp hy4 with rfl | hy5; exact absurd h7y h75
                          rw [Finset.mem_singleton.mp hy5]; simp
                        -- At least two of {0~3, 0~4, 0~5} hold, so at most one of {7~2, 7~3, 7~4} holds!
                        have h7_le2 : (G.neighborFinset (P7.f 7) ∩ C1').card ≤ 2 := by
                          rcases h0_3_or_4 with h03 | h04 <;> rcases h0_4_or_5 with h04' | h05
                          · have h72 : ¬ G.Adj (P7.f 7) (P7.f 2) := fun h => hx2 ⟨h03, h⟩
                            have h73 : ¬ G.Adj (P7.f 7) (P7.f 3) := fun h => hx3 ⟨h04', h⟩
                            have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 4, P7.f 6} := fun y hy => by
                              have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd h7y h72
                              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h7y h73
                              rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                              rw [Finset.mem_singleton.mp hy3]; simp
                            exact (Finset.card_le_card hsub).trans Finset.card_le_two
                          · have h72 : ¬ G.Adj (P7.f 7) (P7.f 2) := fun h => hx2 ⟨h03, h⟩
                            have h74 : ¬ G.Adj (P7.f 7) (P7.f 4) := fun h => hx4 ⟨h05, h⟩
                            have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 3, P7.f 6} := fun y hy => by
                              have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                              rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd h7y h72
                              rcases Finset.mem_insert.mp hy1 with rfl | hy2; simp
                              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h7y h74
                              rw [Finset.mem_singleton.mp hy3]; simp
                            exact (Finset.card_le_card hsub).trans Finset.card_le_two
                          · rcases h0_3_or_5 with h03 | h05
                            · have h72 : ¬ G.Adj (P7.f 7) (P7.f 2) := fun h => hx2 ⟨h03, h⟩
                              have h73 : ¬ G.Adj (P7.f 7) (P7.f 3) := fun h => hx3 ⟨h04, h⟩
                              have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 4, P7.f 6} := fun y hy => by
                                have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                                rcases Finset.mem_insert.mp hy' with rfl | hy1; exact absurd h7y h72
                                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h7y h73
                                rcases Finset.mem_insert.mp hy2 with rfl | hy3; simp
                                rw [Finset.mem_singleton.mp hy3]; simp
                              exact (Finset.card_le_card hsub).trans Finset.card_le_two
                            · have h73 : ¬ G.Adj (P7.f 7) (P7.f 3) := fun h => hx3 ⟨h04, h⟩
                              have h74 : ¬ G.Adj (P7.f 7) (P7.f 4) := fun h => hx4 ⟨h05, h⟩
                              have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 2, P7.f 6} := fun y hy => by
                                have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                                rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                                rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h7y h73
                                rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h7y h74
                                rw [Finset.mem_singleton.mp hy3]; simp
                              exact (Finset.card_le_card hsub).trans Finset.card_le_two
                          · have h73 : ¬ G.Adj (P7.f 7) (P7.f 3) := fun h => hx3 ⟨h04, h⟩
                            have h74 : ¬ G.Adj (P7.f 7) (P7.f 4) := fun h => hx4 ⟨h05, h⟩
                            have hsub : G.neighborFinset (P7.f 7) ∩ C1' ⊆ {P7.f 2, P7.f 6} := fun y hy => by
                              have hy' := h7_234 hy; have h7y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1
                              rcases Finset.mem_insert.mp hy' with rfl | hy1; simp
                              rcases Finset.mem_insert.mp hy1 with rfl | hy2; exact absurd h7y h73
                              rcases Finset.mem_insert.mp hy2 with rfl | hy3; exact absurd h7y h74
                              rw [Finset.mem_singleton.mp hy3]; simp
                            exact (Finset.card_le_card hsub).trans Finset.card_le_two
                        omega



private lemma m0_1_n12_twin (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z u a b c d : V) (hdz1 : G.degree z = 1)
    (huz : G.Adj u z) (hua : G.Adj u a) (hub : G.Adj u b) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbd : G.Adj b d) (hcd : c ≠ d)
    (C1' : Finset V) (hC1'card : C1'.card = 8) (hC1'conn : IsConnectedSet G C1')
    (hcC : c ∈ C1') (hdC : d ∈ C1')
    (hdisj_z : z ∉ C1') (hdisj_u : u ∉ C1') (hdisj_a : a ∉ C1') (hdisj_b : b ∉ C1')
    (hn12 : Fintype.card V = 12)
    (hcover : Finset.univ.erase u = insert z (insert a (insert b C1')))
    (hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card)
    (hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card) (hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  have hNz_eq : G.neighborFinset z = {u} := by
    rw [← G.card_neighborFinset_eq_degree] at hdz1
    exact Eq.symm (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset z u).mpr huz.symm)) (by rw [Finset.card_singleton]; omega))
  have haz : a ≠ z := fun h => by
    have hbu : b ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z b).mpr (h ▸ hab)
    exact hub.ne.symm (Finset.mem_singleton.mp hbu)
  have hbz : b ≠ z := fun h => by
    have hau : a ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z a).mpr (h ▸ hab.symm)
    exact hua.ne.symm (Finset.mem_singleton.mp hau)
  have huz_ne : u ≠ z := huz.ne
  have hzu_ne : z ≠ u := huz_ne.symm
  have h_ls6_of_D' : ∀ D' ⊆ C1', D'.card ≤ 4 → (c ∈ D' ∨ d ∈ D') →
      IsConnectedSet G D' → (∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v) → (6 : ℝ) ≤ Ls G := by
    intro D' hD'sub hD'card hcd_mem hD'conn hD'dom
    have hD_build : ∀ x₀ : V, x₀ ∈ D' → G.Adj a x₀ ∨ G.Adj b x₀ →
        ∀ D_mid : Finset V, D_mid = {u, a} ∨ D_mid = {u, b} →
        ((D_mid = {u, a} ∧ G.Adj a x₀) ∨ (D_mid = {u, b} ∧ G.Adj b x₀)) → (6 : ℝ) ≤ Ls G := by
      intro x₀ hx₀ _ D_mid _ hspec
      let D := insert u (insert (if D_mid = {u, a} then a else b) D')
      have hDsub : D ⊆ Finset.univ := Finset.subset_univ _
      have hDconn : IsConnectedSet G D := by
        rcases hspec with ⟨hmid, hax⟩ | ⟨hmid, hbx⟩
        · have heq : D = insert u (insert a D') := by simp [D, hmid]
          rw [heq]
          exact isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD'conn hx₀ hax) (Finset.mem_insert_self a _) hua
        · have hne : ¬ (D_mid = {u, a}) := fun h => by
            rw [hmid] at h
            have ha_in : a ∈ ({u, b} : Finset V) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
            rcases Finset.mem_insert.mp ha_in with hau | hab'
            · exact hua.ne.symm hau
            · exact hab.ne (Finset.mem_singleton.mp hab')
          have heq : D = insert u (insert b D') := by simp [D, hne]
          rw [heq]
          exact isConnectedSet_insert_of_adj G (isConnectedSet_insert_of_adj G hD'conn hx₀ hbx) (Finset.mem_insert_self b _) hub
      have hDcard : D.card ≤ 6 := by
        dsimp [D]
        have h1 := Finset.card_insert_le u (insert (if D_mid = {u, a} then a else b) D')
        have h2 := Finset.card_insert_le (if D_mid = {u, a} then a else b) D'
        omega
      have hDdom : ∀ v : V, ∃ y ∈ D, y ∈ closedN G v := fun v => by
        by_cases hvu : v = u
        · exact ⟨u, Finset.mem_insert_self u _, by rw [hvu]; exact Finset.mem_insert_self u _⟩
        · have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
          rw [hcover] at hv_mem
          rcases Finset.mem_insert.mp hv_mem with rfl | hv1
          · exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huz.symm)⟩
          · rcases Finset.mem_insert.mp hv1 with rfl | hv2
            · exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hua.symm)⟩
            · rcases Finset.mem_insert.mp hv2 with rfl | hvC1'
              · exact ⟨u, Finset.mem_insert_self u _, Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hub.symm)⟩
              · obtain ⟨x, hxD', hxcl⟩ := hD'dom v hvC1'
                exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxD'), hxcl⟩
      have hL := ls_ge_of_cds G D hDconn hDdom
      have h6 : (6 : ℝ) ≤ ((Fintype.card V - D.card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 6 ≤ Fintype.card V - D.card)
      exact h6.trans hL
    rcases hcd_mem with hcD' | hdD'
    · exact hD_build c hcD' (Or.inl hac) {u, a} (Or.inl rfl) (Or.inl ⟨rfl, hac⟩)
    · exact hD_build d hdD' (Or.inr hbd) {u, b} (Or.inr rfl) (Or.inr ⟨rfl, hbd⟩)
  have h_tr_of_hp : ∀ x₀ ∈ C1', (x₀ = c ∨ x₀ = d) →
      (∃ P : PathVec G 7, (∀ i, P.f i ∈ C1') ∧ (∀ v ∈ C1', ∃ i, P.f i = v) ∧ P.f 0 = x₀) →
      IsTraceable G := by
    intro x₀ _ hx₀cd ⟨P, hPcov, hPsurj, hP0⟩
    have hfull : (Finset.univ.erase u).card = 11 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn12]
    have hpre : ∀ y1 y2 : V, y1 ∈ Finset.univ → y2 ∈ Finset.univ →
        y1 ≠ u → y1 ≠ y2 → y1 ∉ C1' → y2 ∉ C1' → G.Adj u y2 → G.Adj y2 y1 → G.Adj y1 x₀ →
        ∀ y3 : V, y3 ∈ Finset.univ → y3 ≠ u → y3 ≠ y1 → y3 ≠ y2 → y3 ∉ C1' → G.Adj u y3 →
        IsTraceable G := by
      intro y1 y2 _ _ hy1u hy12 hy1C hy2C huy2 hy21 hy1x y3 _ hy3u hy31 hy32 hy3C huy3
      let pre : Fin 4 → V := ![y3, u, y2, y1]
      have hpre_inj : Function.Injective pre := fun i j hij => by
        fin_cases i <;> fin_cases j <;> dsimp [pre] at hij <;>
          first | rfl | exact absurd hij hy3u | exact absurd hij hy32 | exact absurd hij hy31 |
            exact absurd hij.symm hy3u | exact absurd hij huy2.ne | exact absurd hij hy1u.symm |
            exact absurd hij.symm hy32 | exact absurd hij.symm huy2.ne | exact absurd hij hy12.symm |
            exact absurd hij.symm hy31 | exact absurd hij hy1u | exact absurd hij hy12
      have hpre_notC : ∀ i : Fin 4, pre i ∉ C1' := fun i => by
        fin_cases i <;> dsimp [pre] <;> first | exact hy3C | exact hdisj_u | exact hy2C | exact hy1C
      let g : Fin 12 → V := fun t => if h : t.1 < 4 then pre ⟨t.1, h⟩ else P.f ⟨t.1 - 4, by omega⟩
      have hginj : Function.Injective g := fun t1 t2 ht => by
        dsimp only [g] at ht
        by_cases h1 : t1.1 < 4 <;> by_cases h2 : t2.1 < 4
        · rw [dif_pos h1, dif_pos h2] at ht
          have := congrArg Fin.val (hpre_inj ht); dsimp at this; exact Fin.ext this
        · rw [dif_pos h1, dif_neg h2] at ht
          exact absurd (ht ▸ hPcov ⟨t2.1 - 4, by omega⟩) (hpre_notC ⟨t1.1, h1⟩)
        · rw [dif_neg h1, dif_pos h2] at ht
          exact absurd (ht.symm ▸ hPcov ⟨t1.1 - 4, by omega⟩) (hpre_notC ⟨t2.1, h2⟩)
        · rw [dif_neg h1, dif_neg h2] at ht
          have := congrArg Fin.val (P.inj ht); dsimp at this; exact Fin.ext (by omega)
      have hgadj : ∀ t : Fin 11, G.Adj (g t.castSucc) (g t.succ) := fun t => by
        dsimp only [g]; simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases ht3 : t.1 < 3
        · rw [dif_pos (by omega), dif_pos (by omega)]
          have ht3_cases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 := by omega
          rcases ht3_cases with h0 | h1 | h2
          · rw [show (⟨t.1, by omega⟩ : Fin 4) = 0 from Fin.ext h0, show (⟨t.1 + 1, by omega⟩ : Fin 4) = 1 from Fin.ext (by dsimp; omega)]
            exact huy3.symm
          · rw [show (⟨t.1, by omega⟩ : Fin 4) = 1 from Fin.ext h1, show (⟨t.1 + 1, by omega⟩ : Fin 4) = 2 from Fin.ext (by dsimp; omega)]
            exact huy2
          · rw [show (⟨t.1, by omega⟩ : Fin 4) = 2 from Fin.ext h2, show (⟨t.1 + 1, by omega⟩ : Fin 4) = 3 from Fin.ext (by dsimp; omega)]
            exact hy21
        · by_cases ht3eq : t.1 = 3
          · rw [dif_pos (by omega), dif_neg (by omega)]
            rw [show (⟨t.1, by omega⟩ : Fin 4) = 3 from Fin.ext ht3eq,
                show (⟨t.1 + 1 - 4, by omega⟩ : Fin 8) = 0 from Fin.ext (by dsimp; omega), hP0]
            exact hy1x
          · rw [dif_neg (by omega), dif_neg (by omega)]
            have h := P.adj ⟨t.1 - 4, by omega⟩
            have heq : (⟨t.1 + 1 - 4, by omega⟩ : Fin 8) = (⟨t.1 - 4, by omega⟩ : Fin 7).succ := Fin.ext (by dsimp; omega)
            rw [heq]; exact h
      let Pfull : PathVec G 11 := ⟨g, hginj, hgadj⟩
      exact ⟨Pfull.f 0, Pfull.f (Fin.last 11), PathVec.toWalkAux _ Pfull.f Pfull.adj, Pfull.isHamiltonian_of_card_eq (by rw [hn12])⟩
    rcases hx₀cd with rfl | rfl
    · exact hpre a b (Finset.mem_univ _) (Finset.mem_univ _) hua.ne.symm hab.ne hdisj_a hdisj_b hub hab.symm hac
        z (Finset.mem_univ _) huz.ne.symm haz.symm hbz.symm hdisj_z huz
    · exact hpre b a (Finset.mem_univ _) (Finset.mem_univ _) hub.ne.symm hab.ne.symm hdisj_b hdisj_a hua hab hbd
        z (Finset.mem_univ _) huz.ne.symm hbz.symm haz.symm hdisj_z huz
  haveI : Nonempty (C1' : Set V) := Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega : 0 < C1'.card))
  let H' := G.induce (C1' : Set V)
  have hH'conn : H'.Connected := induce_connected_of_isConnectedSet hC1'conn
  have hH'card : Fintype.card (C1' : Set V) = 8 := by simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1'card]
  have hH'deg : ∀ v : (C1' : Set V), H'.degree v = (G.neighborFinset v.1 ∩ C1').card :=
    induce_degree_eq_card_inter C1'
  have h_kw3_close : ∀ (r₀ : V) (hr₀C : r₀ ∈ C1'), (r₀ = c ∨ r₀ = d) →
      (∀ v : (C1' : Set V), v ≠ ⟨r₀, hr₀C⟩ → ¬ H'.Adj ⟨r₀, hr₀C⟩ v → 3 ≤ H'.degree v) →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
    intro r₀ hr₀C hr₀cd hmin_out
    have hH'r2 : 2 ≤ H'.degree ⟨r₀, hr₀C⟩ := by
      rw [hH'deg]; rcases hr₀cd with rfl | rfl; exact hc2; exact hd2
    obtain ⟨Tfin, hsp, htree, hdeg, hbd⟩ :=
      kw3_leaf_bound_root_tree' H' hH'conn ⟨r₀, hr₀C⟩ (d := 2) (by omega) hH'r2 hmin_out
    have hL4 : 4 ≤ (leafFinset Tfin).card := by
      rcases hbd with h1 | ⟨h2, h3⟩
      · rw [hH'card] at h1; omega
      · rw [hH'card] at h2; omega
    let D' : Finset V := C1' \ (leafFinset Tfin).image Subtype.val
    have hD'sub : D' ⊆ C1' := Finset.sdiff_subset
    have hD'card : D'.card ≤ 4 := by
      have hsub_L : (leafFinset Tfin).image Subtype.val ⊆ C1' := fun x hx => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
      have hc_img : ((leafFinset Tfin).image Subtype.val).card = (leafFinset Tfin).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      rw [Finset.card_sdiff_of_subset hsub_L, hc_img, hC1'card]; omega
    have hr₀_not_leaf : ⟨r₀, hr₀C⟩ ∉ leafFinset Tfin := fun h => by
      have hdeg1 := (Finset.mem_filter.mp h).2
      have : Tfin.degree ⟨r₀, hr₀C⟩ = 1 := hdeg1
      omega
    have hr₀D' : r₀ ∈ D' := Finset.mem_sdiff.mpr ⟨hr₀C, fun h => by
      obtain ⟨y, hyL, hyval⟩ := Finset.mem_image.mp h
      have hy_eq : y = ⟨r₀, hr₀C⟩ := Subtype.ext hyval
      exact hr₀_not_leaf (hy_eq ▸ hyL)⟩
    have hTverts : Tfin.verts.toFinset = Finset.univ := by ext x; simp [hsp x]
    have hD'conn : IsConnectedSet G D' := by
      have h_int_conn : IsConnectedSet H' (Finset.univ \ leafFinset Tfin) :=
        internal_conn_of_tree Tfin Finset.univ hTverts htree
          ⟨⟨r₀, hr₀C⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₀_not_leaf⟩⟩
      have h_eq : D' = (Finset.univ \ leafFinset Tfin).image Subtype.val := by
        ext x; simp only [D', Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxC, hxnot⟩
          exact ⟨⟨x, hxC⟩, fun h => hxnot ⟨⟨x, hxC⟩, h, rfl⟩, rfl⟩
        · rintro ⟨y, hynot, rfl⟩
          exact ⟨y.2, fun ⟨z, hzL, hzval⟩ => hynot ((Subtype.ext hzval : z = y) ▸ hzL)⟩
      rw [h_eq]
      refine ⟨⟨r₀, Finset.mem_image.mpr ⟨⟨r₀, hr₀C⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₀_not_leaf⟩, rfl⟩⟩,
        fun x hx y hy => ?_⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w, hw⟩ := h_int_conn.2 x' hx' y' hy'
      have lift_w : ∀ {s t : (C1' : Set V)} (q : H'.Walk s t),
          (∀ z0 ∈ q.support, z0 ∈ Finset.univ \ leafFinset Tfin) →
          ReachIn G ((Finset.univ \ leafFinset Tfin).image Subtype.val) s.1 t.1 := by
        intro s t q
        induction q with
        | nil => intro hs; exact rIn_refl G _ (Finset.mem_image.mpr ⟨_, hs _ (Walk.start_mem_support _), rfl⟩)
        | @cons _ s2 _ hadj rest ih =>
          intro hs
          exact rIn_trans G _ (rIn_step G _ (Finset.mem_image.mpr ⟨_, hs _ (by simp), rfl⟩)
            (Finset.mem_image.mpr ⟨s2, hs s2 (List.mem_cons_of_mem _ (Walk.start_mem_support rest)), rfl⟩) hadj)
            (ih (fun z0 hz0 => hs z0 (List.mem_cons_of_mem _ hz0)))
      exact lift_w w hw
    have hD'dom : ∀ v ∈ C1', ∃ x ∈ D', x ∈ closedN G v := fun v hv => by
      have h_int_dom := internal_dom_of_tree Finset.univ Tfin hTverts htree
        (by rw [Finset.card_univ, hH'card]; omega) ⟨v, hv⟩ (Finset.mem_univ _)
      obtain ⟨y, hy_int, hy_cl⟩ := h_int_dom
      have hyD' : y.1 ∈ D' := Finset.mem_sdiff.mpr ⟨y.2, fun h => by
        obtain ⟨z0, hz0L, hz0val⟩ := Finset.mem_image.mp h
        exact (Finset.mem_sdiff.mp hy_int).2 ((Subtype.ext hz0val : z0 = y) ▸ hz0L)⟩
      refine ⟨y.1, hyD', ?_⟩
      rcases Finset.mem_insert.mp hy_cl with hvy | hvy_adj
      · rw [Subtype.ext_iff.mp hvy]; exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v y.1).mpr ((H'.mem_neighborFinset ⟨v, hv⟩ y).mp hvy_adj))
    exact Or.inr (h_ls6_of_D' D' hD'sub hD'card
      (hr₀cd.imp (fun h => by rw [← h]; exact hr₀D') (fun h => by rw [← h]; exact hr₀D')) hD'conn hD'dom)
  by_cases hcd_adj : G.Adj c d
  · exact h_kw3_close c hcC (Or.inl rfl) (fun v hne hnot => by
      rw [hH'deg]
      by_cases hvc : v.1 = c
      · exact absurd (Subtype.ext hvc) hne
      · by_cases hvd : v.1 = d
        · exfalso; apply hnot; change G.Adj c v.1; rw [hvd]; exact hcd_adj
        · exact hmin_C1' v.1 v.2 hvc hvd)
  · by_cases hc3 : 3 ≤ (G.neighborFinset c ∩ C1').card
    · exact h_kw3_close d hdC (Or.inr rfl) (fun v hne _ => by
        rw [hH'deg]
        by_cases hvc : v.1 = c
        · rw [hvc]; exact hc3
        · by_cases hvd : v.1 = d
          · exact absurd (Subtype.ext hvd) hne
          · exact hmin_C1' v.1 v.2 hvc hvd)
    · by_cases hd3 : 3 ≤ (G.neighborFinset d ∩ C1').card
      · exact h_kw3_close c hcC (Or.inl rfl) (fun v hne _ => by
          rw [hH'deg]
          by_cases hvc : v.1 = c
          · exact absurd (Subtype.ext hvc) hne
          · by_cases hvd : v.1 = d
            · rw [hvd]; exact hd3
            · exact hmin_C1' v.1 v.2 hvc hvd)
      · -- Remaining: deg_{C1'}(c) = 2, deg_{C1'}(d) = 2, ¬ G.Adj c d.
        have hc_eq2 : H'.degree ⟨c, hcC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
        have hd_eq2 : H'.degree ⟨d, hdC⟩ = 2 := by rw [hH'deg]; dsimp only; omega
        have hH'deg2 : ∀ v : (C1' : Set V), 2 ≤ H'.degree v := fun v => by
          rw [hH'deg]
          by_cases hvc : v.1 = c; rw [hvc]; exact hc2
          by_cases hvd : v.1 = d; rw [hvd]; exact hd2
          exact (hmin_C1' v.1 v.2 hvc hvd).trans' (by omega)
        obtain ⟨k, PH, hmaxH⟩ := exists_max_pathVec H'
        have hk_le : k ≤ 7 := by
          have := Fintype.card_le_of_injective PH.f PH.inj; simp only [Fintype.card_fin, hH'card] at this; omega
        have hk4 : 4 ≤ k := by
          by_contra hlt
          have hnf : k + 1 ≠ Fintype.card (C1' : Set V) := by rw [hH'card]; omega
          obtain ⟨hk2', hsum⟩ := max_path_deg_sum_le H' hH'conn PH hmaxH hnf
          have := hH'deg2 (PH.f 0); have := hH'deg2 (PH.f (Fin.last k)); omega
        have h_conn4 : ∀ x0 x1 x2 x3 : V, x0 ∈ C1' → x1 ∈ C1' → x2 ∈ C1' → x3 ∈ C1' →
            (c ∈ ({x0, x1, x2, x3} : Finset V) ∨ d ∈ ({x0, x1, x2, x3} : Finset V)) →
            IsConnectedSet G {x0, x1, x2, x3} →
            (∀ v ∈ C1', v = x0 ∨ v = x1 ∨ v = x2 ∨ v = x3 ∨ G.Adj v x0 ∨ G.Adj v x1 ∨ G.Adj v x2 ∨ G.Adj v x3) →
            IsTraceable G ∨ (6 : ℝ) ≤ Ls G := fun x0 x1 x2 x3 hx0 hx1 hx2 hx3 hcdm hconn hdom => by
          refine Or.inr (h_ls6_of_D' {x0, x1, x2, x3} (fun w hw => ?_) ?_ hcdm hconn (fun v hv => ?_))
          · rcases Finset.mem_insert.mp hw with rfl | hw1; exact hx0
            rcases Finset.mem_insert.mp hw1 with rfl | hw2; exact hx1
            rcases Finset.mem_insert.mp hw2 with rfl | hw3; exact hx2
            rw [Finset.mem_singleton.mp hw3]; exact hx3
          · have := Finset.card_insert_le x0 {x1, x2, x3}; have := Finset.card_insert_le x1 {x2, x3}
            have := Finset.card_insert_le x2 {x3}; rw [Finset.card_singleton] at *; omega
          · rcases hdom v hv with h | h | h | h | h0 | h1 | h2 | h3
            · exact ⟨x0, by simp, h ▸ Finset.mem_insert_self _ _⟩
            · exact ⟨x1, by simp, h ▸ Finset.mem_insert_self _ _⟩
            · exact ⟨x2, by simp, h ▸ Finset.mem_insert_self _ _⟩
            · exact ⟨x3, by simp, h ▸ Finset.mem_insert_self _ _⟩
            · exact ⟨x0, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x0).mpr h0)⟩
            · exact ⟨x1, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x1).mpr h1)⟩
            · exact ⟨x2, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x2).mpr h2)⟩
            · exact ⟨x3, by simp, Finset.mem_insert_of_mem ((G.mem_neighborFinset v x3).mpr h3)⟩
        have h_conn_path4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x1 x2 → G.Adj x2 x3 →
            IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h12 h23 =>
          isConnectedSet_insert_of_adj G (isConnectedSet_triple_of_adj G h12 h23) (Finset.mem_insert_self x1 _) h01
        have h_conn_star4 : ∀ x0 x1 x2 x3 : V, G.Adj x0 x1 → G.Adj x0 x2 → G.Adj x0 x3 →
            IsConnectedSet G {x0, x1, x2, x3} := fun x0 x1 x2 x3 h01 h02 h03 => by
          have h1 : IsConnectedSet G {x0, x2, x3} :=
            isConnectedSet_insert_of_adj G (isConnectedSet_pair_of_adj G h03) (Finset.mem_insert_self x0 _) h02.symm |> fun h => by
              convert h using 1; ext w; simp [or_comm, or_left_comm]
          have h2 := isConnectedSet_insert_of_adj G h1 (Finset.mem_insert_self x0 _) h01.symm
          convert h2 using 1; ext w; simp [or_comm, or_left_comm]
        by_cases hk4eq : k = 4
        · exact m0_1_n12_twin_k4 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj PH hmaxH hk4eq
        · by_cases hk5eq : k = 5
          · exact m0_1_n12_twin_k5 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj PH hmaxH hk5eq
          · by_cases hk6eq : k = 6
            · exact m0_1_n12_twin_k6 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj PH hmaxH hk6eq
            · have hk7eq : k = 7 := by omega
              exact m0_1_n12_twin_k7 G C1' c d hcd hcC hdC hC1'card hC1'conn hmin_C1' hc2 hd2 h_ls6_of_D' h_tr_of_hp hc3 hd3 hcd_adj PH hmaxH hk7eq

/- ## Section 6: Exported Cut-Vertex Closure (`delZ_s3_9to13_cut`) -/

/-- **Cut-vertex closure (assembled core of `delZ_s3_9to13_cut`)**:
For a connected `G` with a unique exceptional low-degree vertex `z`
(`G.degree z < 3`, all others `≥ 3`) and `6 ≤ n`, if *either*
* `z` is a cut vertex (`¬ IsConnectedSet G (Finset.univ.erase z)`), or
* some `u ≠ z` is a cut vertex whose `z`-component complement
  `(Finset.univ.erase u) \ delComp G u z` is disconnected and nonempty,
then `IsTraceable G ∨ (6 : ℝ) ≤ Ls G` (in fact the right disjunct holds).

This exports the two fully-assembled cut sub-cases (`delZ_cut_at_z`,
`delZ_cut_multi_comp`). The remaining case for the full `9 ≤ n ≤ 13` closure —
`u ≠ z` with `(Finset.univ.erase u) \ delComp G u z` connected (the "`m0 = 1`"
two-component closure, driven by `c0_dichotomy`, `c1_dichotomy_ge2`,
`kw3_m0_1_n13`, `kw3_m0_1_high_deg_u`, `kw3_m0_1_n11_n12_deg5`,
`kw3_m0_1_n12_k2_reduce`, `m0_1_n12_twin`) — is not yet dispatched here. -/
theorem delZ_s3_9to13_cut [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn6 : 6 ≤ Fintype.card V)
    (hcut : (¬ IsConnectedSet G (Finset.univ.erase z)) ∨
            ∃ u : V, u ≠ z ∧ ¬ IsConnectedSet G ((Finset.univ.erase u) \ delComp G u z) ∧
              ((Finset.univ.erase u) \ delComp G u z).Nonempty) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  right
  rcases hcut with hcutz | ⟨u, huz, hnc, hne⟩
  · exact delZ_cut_at_z G hConn z hrest hdz hn6 hcutz
  · exact delZ_cut_multi_comp G hConn z hrest u huz hn6 hnc hne

/-- Under `Ls G < 6`, the cut configurations above are impossible, so `G` is traceable. -/
theorem delZ_s3_9to13_cut_traceable_of_ls_lt6 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn6 : 6 ≤ Fintype.card V)
    (hcut : (¬ IsConnectedSet G (Finset.univ.erase z)) ∨
            ∃ u : V, u ≠ z ∧ ¬ IsConnectedSet G ((Finset.univ.erase u) \ delComp G u z) ∧
              ((Finset.univ.erase u) \ delComp G u z).Nonempty)
    (hLs : Ls G < 6) : IsTraceable G := by
  rcases delZ_s3_9to13_cut G hConn z hrest hdz hn6 hcut with hT | h6
  · exact hT
  · linarith

/-- **m0=1, n=12, `deg u = 3` dispatch** (k2-reduction + twin split). Extracts `a, b` from
`N(u) = {z, a, b}`; non-twin → `kw3_m0_1_n12_k2_reduce`; twin (`a ~ b`, both `|N∩C1| = 2`)
extracts `c, d` (`N(a)∩C1 = {b,c}`, `N(b)∩C1 = {a,d}`) and splits:
`c = d` (triangle) → `hTwin_tri`; `c ≠ d` with `C1' := C1\{a,b}` connected → `m0_1_n12_twin`;
`c ≠ d` with `C1'` disconnected → `twin_bridge_ls6`. -/
private lemma m0_1_n12_deg3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz1 : G.degree z = 1) (u : V) (huz : G.Adj u z) (hn12 : Fintype.card V = 12)
    (hdu3 : G.degree u = 3)
    (hTwin_tri : ∀ (a b c : V), G.Adj a b → G.Adj a c → G.Adj b c →
      G.neighborFinset u = {z, a, b} → G.degree z = 1 →
      G.degree a = 3 → G.degree b = 3 → c ≠ u → ¬ IsTraceable G → (6 : ℝ) ≤ Ls G) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  have hNu3 : (G.neighborFinset u).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hdu3]
  have hzNu : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr huz
  have hNuErase2 : ((G.neighborFinset u).erase z).card = 2 := by
    rw [Finset.card_erase_of_mem hzNu, hNu3]
  obtain ⟨a, b, hab_ne, hNab⟩ := Finset.card_eq_two.mp hNuErase2
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp
    (Finset.mem_erase.mp (hNab ▸ (by simp : a ∈ ({a, b} : Finset V)))).2
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp
    (Finset.mem_erase.mp (hNab ▸ (by simp : b ∈ ({a, b} : Finset V)))).2
  have hNu_eq : G.neighborFinset u = {z, a, b} := by
    rw [← Finset.insert_erase hzNu, hNab]
  let C1 := (Finset.univ.erase u).erase z
  have haz : a ≠ z := (Finset.mem_erase.mp (hNab ▸ (by simp : a ∈ ({a, b} : Finset V)))).1
  have hbz : b ≠ z := (Finset.mem_erase.mp (hNab ▸ (by simp : b ∈ ({a, b} : Finset V)))).1
  have haC1 : a ∈ C1 := by
    dsimp [C1]
    exact Finset.mem_erase.mpr ⟨haz, Finset.mem_erase.mpr ⟨hua.ne.symm, Finset.mem_univ a⟩⟩
  have hbC1 : b ∈ C1 := by
    dsimp [C1]
    exact Finset.mem_erase.mpr ⟨hbz, Finset.mem_erase.mpr ⟨hub.ne.symm, Finset.mem_univ b⟩⟩
  by_cases htwin : G.Adj a b ∧ (G.neighborFinset a ∩ C1).card = 2 ∧ (G.neighborFinset b ∩ C1).card = 2
  · have hab : G.Adj a b := htwin.1
    have hNacard2 : (G.neighborFinset a ∩ C1).card = 2 := htwin.2.1
    have hNbcard2 : (G.neighborFinset b ∩ C1).card = 2 := htwin.2.2
    have hbNaC1 : b ∈ G.neighborFinset a ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, hbC1⟩
    have hErase1a : ((G.neighborFinset a ∩ C1).erase b).card = 1 := by
      rw [Finset.card_erase_of_mem hbNaC1, hNacard2]
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hErase1a
    have hc_mem_erase : c ∈ (G.neighborFinset a ∩ C1).erase b := hc_eq ▸ (by simp : c ∈ ({c} : Finset V))
    have hc_ne_b : c ≠ b := (Finset.mem_erase.mp hc_mem_erase).1
    have hc_mem : c ∈ G.neighborFinset a ∩ C1 := (Finset.mem_erase.mp hc_mem_erase).2
    have hcNa : c ∈ G.neighborFinset a := (Finset.mem_inter.mp hc_mem).1
    have hcC1 : c ∈ C1 := (Finset.mem_inter.mp hc_mem).2
    have hac : G.Adj a c := (G.mem_neighborFinset a c).mp hcNa
    have haNbC1 : a ∈ G.neighborFinset b ∩ C1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, haC1⟩
    have hErase1b : ((G.neighborFinset b ∩ C1).erase a).card = 1 := by
      rw [Finset.card_erase_of_mem haNbC1, hNbcard2]
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hErase1b
    have hd_mem_erase : d ∈ (G.neighborFinset b ∩ C1).erase a := hd_eq ▸ (by simp : d ∈ ({d} : Finset V))
    have hd_mem : d ∈ G.neighborFinset b ∩ C1 := (Finset.mem_erase.mp hd_mem_erase).2
    have hdNb : d ∈ G.neighborFinset b := (Finset.mem_inter.mp hd_mem).1
    have hdC1 : d ∈ C1 := (Finset.mem_inter.mp hd_mem).2
    have hbd : G.Adj b d := (G.mem_neighborFinset b d).mp hdNb
    by_cases hcd : c = d
    · by_cases htr : IsTraceable G
      · exact Or.inl htr
      · have hNz : G.neighborFinset z = {u} := by
          rw [← G.card_neighborFinset_eq_degree] at hdz1
          exact Eq.symm (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset z u).mpr huz.symm))
            (by rw [Finset.card_singleton]; omega))
        have hc_ne_u : c ≠ u := by
          dsimp [C1] at hcC1
          have hcU : c ∈ Finset.univ.erase u := (Finset.mem_erase.mp hcC1).2
          exact (Finset.mem_erase.mp hcU).1
        have hda3 : G.degree a = 3 := by
          have hdeg_ge3 : 3 ≤ G.degree a := hrest a haz
          have hsub : G.neighborFinset a ⊆ insert u (G.neighborFinset a ∩ C1) := by
            intro w hw
            by_cases hwu : w = u
            · exact Finset.mem_insert.mpr (Or.inl hwu)
            · have hwz : w ≠ z := by
                intro hwz
                have haz_adj : G.Adj a z := by
                  have hz_Na : z ∈ G.neighborFinset a := by simpa [hwz] using hw
                  exact (G.mem_neighborFinset a z).mp hz_Na
                have ha_u : a = u := Finset.mem_singleton.mp
                  (hNz ▸ (G.mem_neighborFinset z a).mpr haz_adj.symm)
                exact hua.ne ha_u.symm
              have hwC1 : w ∈ C1 := by
                dsimp [C1]
                exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw, hwC1⟩))
          have hu_notin : u ∉ G.neighborFinset a ∩ C1 := by
            intro h
            have huC1 : u ∈ C1 := (Finset.mem_inter.mp h).2
            dsimp [C1] at huC1
            have huU : u ∈ Finset.univ.erase u := (Finset.mem_erase.mp huC1).2
            exact (Finset.mem_erase.mp huU).1 rfl
          have hdeg_le3 : G.degree a ≤ 3 := by
            have hcard := Finset.card_le_card hsub
            have hcard_ins : (insert u (G.neighborFinset a ∩ C1)).card = 3 := by
              rw [Finset.card_insert_of_notMem hu_notin, hNacard2]
            rw [← G.card_neighborFinset_eq_degree]
            rw [hcard_ins] at hcard
            exact hcard
          omega
        have hdb3 : G.degree b = 3 := by
          have hdeg_ge3 : 3 ≤ G.degree b := hrest b hbz
          have hsub : G.neighborFinset b ⊆ insert u (G.neighborFinset b ∩ C1) := by
            intro w hw
            by_cases hwu : w = u
            · exact Finset.mem_insert.mpr (Or.inl hwu)
            · have hwz : w ≠ z := by
                intro hwz
                have hbz_adj : G.Adj b z := by
                  have hz_Nb : z ∈ G.neighborFinset b := by simpa [hwz] using hw
                  exact (G.mem_neighborFinset b z).mp hz_Nb
                have hb_u : b = u := Finset.mem_singleton.mp
                  (hNz ▸ (G.mem_neighborFinset z b).mpr hbz_adj.symm)
                exact hub.ne hb_u.symm
              have hwC1 : w ∈ C1 := by
                dsimp [C1]
                exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw, hwC1⟩))
          have hu_notin : u ∉ G.neighborFinset b ∩ C1 := by
            intro h
            have huC1 : u ∈ C1 := (Finset.mem_inter.mp h).2
            dsimp [C1] at huC1
            have huU : u ∈ Finset.univ.erase u := (Finset.mem_erase.mp huC1).2
            exact (Finset.mem_erase.mp huU).1 rfl
          have hdeg_le3 : G.degree b ≤ 3 := by
            have hcard := Finset.card_le_card hsub
            have hcard_ins : (insert u (G.neighborFinset b ∩ C1)).card = 3 := by
              rw [Finset.card_insert_of_notMem hu_notin, hNbcard2]
            rw [← G.card_neighborFinset_eq_degree]
            rw [hcard_ins] at hcard
            exact hcard
          omega
        exact Or.inr (hTwin_tri a b c hab hac (hcd.symm ▸ hbd) hNu_eq hdz1 hda3 hdb3 hc_ne_u htr)
    · let C1' := (C1.erase a).erase b
      have hd_ne_a : d ≠ a := (Finset.mem_erase.mp hd_mem_erase).1
      by_cases hC1'conn : IsConnectedSet G C1'
      · -- C1' connected: derive the m0_1_n12_twin premises and call it.
        have hC1card10 : C1.card = 10 := by
          dsimp [C1]
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_univ z⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hn12]
        have hC1'card : C1'.card = 8 := by
          dsimp [C1']
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, hbC1⟩),
            Finset.card_erase_of_mem haC1, hC1card10]
        have hcC : c ∈ C1' := by
          dsimp [C1']
          exact Finset.mem_erase.mpr ⟨hc_ne_b, Finset.mem_erase.mpr ⟨hac.ne.symm, hcC1⟩⟩
        have hdC : d ∈ C1' := by
          dsimp [C1']
          exact Finset.mem_erase.mpr ⟨hbd.ne.symm, Finset.mem_erase.mpr ⟨hd_ne_a, hdC1⟩⟩
        have hzC1_not : z ∉ C1 := by
          dsimp [C1]; intro hz; exact (Finset.mem_erase.mp hz).1 rfl
        have huC1_not : u ∉ C1 := by
          dsimp [C1]; intro hu; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 rfl
        have hdisj_z : z ∉ C1' := fun hz => hzC1_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        have hdisj_u : u ∉ C1' := fun hu => huC1_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
        have hdisj_a : a ∉ C1' := fun ha => (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha)).1 rfl
        have hdisj_b : b ∉ C1' := fun hb => (Finset.mem_erase.mp hb).1 rfl
        have hC1_recover : C1 = insert a (insert b C1') := by
          have hb_in : b ∈ C1.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbC1⟩
          have h1 : insert b C1' = C1.erase a := by
            dsimp [C1']; exact Finset.insert_erase hb_in
          rw [h1]
          exact (Finset.insert_erase haC1).symm
        have hcover : Finset.univ.erase u = insert z (insert a (insert b C1')) := by
          have hzU : z ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huz.ne.symm, Finset.mem_univ z⟩
          have htmp : Finset.univ.erase u = insert z C1 := by
            simpa [C1] using (Finset.insert_erase hzU).symm
          rw [htmp, hC1_recover]
        have hNz_eq : G.neighborFinset z = {u} := by
          rw [← G.card_neighborFinset_eq_degree] at hdz1
          exact Eq.symm (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset z u).mpr huz.symm))
            (by rw [Finset.card_singleton]; omega))
        have hNaC1_eq : G.neighborFinset a ∩ C1 = {b, c} := by
          apply Eq.symm
          refine Finset.eq_of_subset_of_card_le ?subset ?card
          · intro x hx
            rcases Finset.mem_insert.mp hx with hxb | hxc
            · simpa [hxb] using hbNaC1
            · simpa [Finset.mem_singleton.mp hxc] using hc_mem
          · rw [Finset.card_pair hc_ne_b.symm, hNacard2]
        have hNbC1_eq : G.neighborFinset b ∩ C1 = {a, d} := by
          apply Eq.symm
          refine Finset.eq_of_subset_of_card_le ?subset_b ?card_b
          · intro x hx
            rcases Finset.mem_insert.mp hx with hxa | hxd
            · simpa [hxa] using haNbC1
            · simpa [Finset.mem_singleton.mp hxd] using hd_mem
          · rw [Finset.card_pair hd_ne_a.symm, hNbcard2]
        have hNa_sub : G.neighborFinset a ⊆ {u, b, c} := by
          intro w hw
          have haw : G.Adj a w := (G.mem_neighborFinset a w).mp hw
          by_cases hwu : w = u
          · rw [hwu]; simp
          · have hwz : w ≠ z := by
              intro hwz0
              have hz_a : G.Adj z a := hwz0 ▸ haw.symm
              have ha_in : a ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z a).mpr hz_a
              exact hua.ne.symm (Finset.mem_singleton.mp ha_in)
            have hwC1 : w ∈ C1 := by
              dsimp [C1]
              exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
            have hw_bc : w ∈ ({b, c} : Finset V) := hNaC1_eq ▸ Finset.mem_inter.mpr ⟨hw, hwC1⟩
            rcases Finset.mem_insert.mp hw_bc with hwb | hwc
            · rw [hwb]; simp
            · rw [Finset.mem_singleton.mp hwc]; simp
        have hNb_sub : G.neighborFinset b ⊆ {u, a, d} := by
          intro w hw
          have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
          by_cases hwu : w = u
          · rw [hwu]; simp
          · have hwz : w ≠ z := by
              intro hwz0
              have hz_b : G.Adj z b := hwz0 ▸ hbw.symm
              have hb_in : b ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z b).mpr hz_b
              exact hub.ne.symm (Finset.mem_singleton.mp hb_in)
            have hwC1 : w ∈ C1 := by
              dsimp [C1]
              exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩
            have hw_ad : w ∈ ({a, d} : Finset V) := hNbC1_eq ▸ Finset.mem_inter.mpr ⟨hw, hwC1⟩
            rcases Finset.mem_insert.mp hw_ad with hwa | hwd
            · rw [hwa]; simp
            · rw [Finset.mem_singleton.mp hwd]; simp
        have hmin_C1' : ∀ v ∈ C1', v ≠ c → v ≠ d → 3 ≤ (G.neighborFinset v ∩ C1').card := by
          intro v hvC1' hvc hvd
          have hvC1 : v ∈ C1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvC1')
          have hvz : v ≠ z := by dsimp [C1] at hvC1; exact (Finset.mem_erase.mp hvC1).1
          have hvu : v ≠ u := by dsimp [C1] at hvC1; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hvC1).2).1
          have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hvC1')).1
          have hvb : v ≠ b := (Finset.mem_erase.mp hvC1').1
          have hNv_sub : G.neighborFinset v ⊆ C1' := by
            intro w hw
            have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
            have hwu : w ≠ u := by
              intro hwu0
              have hvu_adj : G.Adj v u := hwu0 ▸ hvw
              have hvNu : v ∈ ({z, a, b} : Finset V) := hNu_eq ▸ (G.mem_neighborFinset u v).mpr hvu_adj.symm
              rcases Finset.mem_insert.mp hvNu with hvz' | hvab
              · exact hvz hvz'
              · rcases Finset.mem_insert.mp hvab with hva' | hvb'
                · exact hva hva'
                · exact hvb (Finset.mem_singleton.mp hvb')
            have hwz : w ≠ z := by
              intro hwz0
              have hvz_adj : G.Adj v z := hwz0 ▸ hvw
              have hv_in : v ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z v).mpr hvz_adj.symm
              exact hvu (Finset.mem_singleton.mp hv_in)
            have hwa : w ≠ a := by
              intro hwa0
              have hva_adj : G.Adj v a := hwa0 ▸ hvw
              have hvNa : v ∈ ({u, b, c} : Finset V) := hNa_sub ((G.mem_neighborFinset a v).mpr hva_adj.symm)
              rcases Finset.mem_insert.mp hvNa with hvu' | hvbc
              · exact hvu hvu'
              · rcases Finset.mem_insert.mp hvbc with hvb' | hvc'
                · exact hvb hvb'
                · exact hvc (Finset.mem_singleton.mp hvc')
            have hwb : w ≠ b := by
              intro hwb0
              have hvb_adj : G.Adj v b := hwb0 ▸ hvw
              have hvNb : v ∈ ({u, a, d} : Finset V) := hNb_sub ((G.mem_neighborFinset b v).mpr hvb_adj.symm)
              rcases Finset.mem_insert.mp hvNb with hvu' | hvad
              · exact hvu hvu'
              · rcases Finset.mem_insert.mp hvad with hva' | hvd'
                · exact hva hva'
                · exact hvd (Finset.mem_singleton.mp hvd')
            dsimp [C1']
            exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa,
              Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩⟩
          have hdeg_card : 3 ≤ (G.neighborFinset v).card := by
            rw [G.card_neighborFinset_eq_degree]
            exact hrest v hvz
          have hNv_eq : G.neighborFinset v ∩ C1' = G.neighborFinset v := Finset.inter_eq_left.mpr hNv_sub
          rwa [hNv_eq]
        have hc2 : 2 ≤ (G.neighborFinset c ∩ C1').card := by
          have hcz : c ≠ z := by dsimp [C1] at hcC1; exact (Finset.mem_erase.mp hcC1).1
          have hcu : c ≠ u := by dsimp [C1] at hcC1; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hcC1).2).1
          have hca : c ≠ a := hac.ne.symm
          have hNc_sub : G.neighborFinset c ⊆ insert a C1' := by
            intro w hw
            have hcw : G.Adj c w := (G.mem_neighborFinset c w).mp hw
            by_cases hwa : w = a
            · rw [hwa]; exact Finset.mem_insert_self a C1'
            · have hwu : w ≠ u := by
                intro hwu0
                have hcu_adj : G.Adj c u := hwu0 ▸ hcw
                have hcNu : c ∈ ({z, a, b} : Finset V) := hNu_eq ▸ (G.mem_neighborFinset u c).mpr hcu_adj.symm
                rcases Finset.mem_insert.mp hcNu with hcz' | hcab
                · exact hcz hcz'
                · rcases Finset.mem_insert.mp hcab with hca' | hcb'
                  · exact hca hca'
                  · exact hc_ne_b (Finset.mem_singleton.mp hcb')
              have hwz : w ≠ z := by
                intro hwz0
                have hcz_adj : G.Adj c z := hwz0 ▸ hcw
                have hc_in : c ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z c).mpr hcz_adj.symm
                exact hcu (Finset.mem_singleton.mp hc_in)
              have hwb : w ≠ b := by
                intro hwb0
                have hcb_adj : G.Adj c b := hwb0 ▸ hcw
                have hcNb : c ∈ ({u, a, d} : Finset V) := hNb_sub ((G.mem_neighborFinset b c).mpr hcb_adj.symm)
                rcases Finset.mem_insert.mp hcNb with hcu' | hcad
                · exact hcu hcu'
                · rcases Finset.mem_insert.mp hcad with hca' | hcd'
                  · exact hca hca'
                  · exact hcd (Finset.mem_singleton.mp hcd')
              have hwC1' : w ∈ C1' := by
                dsimp [C1']
                exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa,
                  Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩⟩
              exact Finset.mem_insert_of_mem hwC1'
          have hNc_eq : G.neighborFinset c = insert a (G.neighborFinset c ∩ C1') := by
            ext w; constructor
            · intro hw
              rcases Finset.mem_insert.mp (hNc_sub hw) with hwa | hwC1'
              · rw [hwa]; exact Finset.mem_insert_self a _
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw, hwC1'⟩)
            · intro hw
              rcases Finset.mem_insert.mp hw with hwa | hwinter
              · rw [hwa]; exact (G.mem_neighborFinset c a).mpr hac.symm
              · exact (Finset.mem_inter.mp hwinter).1
          have ha_not_inter : a ∉ G.neighborFinset c ∩ C1' := fun h => hdisj_a (Finset.mem_inter.mp h).2
          have hcardc : (G.neighborFinset c).card = (G.neighborFinset c ∩ C1').card + 1 := by
            have h1 : (G.neighborFinset c).card = (insert a (G.neighborFinset c ∩ C1')).card := congrArg Finset.card hNc_eq
            rw [h1, Finset.card_insert_of_notMem ha_not_inter]
          have hdegc_card : 3 ≤ (G.neighborFinset c).card := by
            rw [G.card_neighborFinset_eq_degree]; exact hrest c hcz
          omega
        have hd2 : 2 ≤ (G.neighborFinset d ∩ C1').card := by
          have hdz_ : d ≠ z := by dsimp [C1] at hdC1; exact (Finset.mem_erase.mp hdC1).1
          have hdu_ : d ≠ u := by dsimp [C1] at hdC1; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hdC1).2).1
          have hdb : d ≠ b := hbd.ne.symm
          have hNd_sub : G.neighborFinset d ⊆ insert b C1' := by
            intro w hw
            have hdw : G.Adj d w := (G.mem_neighborFinset d w).mp hw
            by_cases hwb : w = b
            · rw [hwb]; exact Finset.mem_insert_self b C1'
            · have hwu : w ≠ u := by
                intro hwu0
                have hdu_adj : G.Adj d u := hwu0 ▸ hdw
                have hdNu : d ∈ ({z, a, b} : Finset V) := hNu_eq ▸ (G.mem_neighborFinset u d).mpr hdu_adj.symm
                rcases Finset.mem_insert.mp hdNu with hdz' | hdab
                · exact hdz_ hdz'
                · rcases Finset.mem_insert.mp hdab with hda' | hdb'
                  · exact hd_ne_a hda'
                  · exact hdb (Finset.mem_singleton.mp hdb')
              have hwz : w ≠ z := by
                intro hwz0
                have hdz_adj : G.Adj d z := hwz0 ▸ hdw
                have hd_in : d ∈ ({u} : Finset V) := hNz_eq ▸ (G.mem_neighborFinset z d).mpr hdz_adj.symm
                exact hdu_ (Finset.mem_singleton.mp hd_in)
              have hwa : w ≠ a := by
                intro hwa0
                have hda_adj : G.Adj d a := hwa0 ▸ hdw
                have hdNa : d ∈ ({u, b, c} : Finset V) := hNa_sub ((G.mem_neighborFinset a d).mpr hda_adj.symm)
                rcases Finset.mem_insert.mp hdNa with hdu' | hdbc
                · exact hdu_ hdu'
                · rcases Finset.mem_insert.mp hdbc with hdb' | hdc'
                  · exact hdb hdb'
                  · exact hcd ((Finset.mem_singleton.mp hdc').symm)
              have hwC1' : w ∈ C1' := by
                dsimp [C1']
                exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa,
                  Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩⟩⟩⟩
              exact Finset.mem_insert_of_mem hwC1'
          have hNd_eq : G.neighborFinset d = insert b (G.neighborFinset d ∩ C1') := by
            ext w; constructor
            · intro hw
              rcases Finset.mem_insert.mp (hNd_sub hw) with hwb | hwC1'
              · rw [hwb]; exact Finset.mem_insert_self b _
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hw, hwC1'⟩)
            · intro hw
              rcases Finset.mem_insert.mp hw with hwb | hwinter
              · rw [hwb]; exact (G.mem_neighborFinset d b).mpr hbd.symm
              · exact (Finset.mem_inter.mp hwinter).1
          have hb_not_inter : b ∉ G.neighborFinset d ∩ C1' := fun h => hdisj_b (Finset.mem_inter.mp h).2
          have hcardd : (G.neighborFinset d).card = (G.neighborFinset d ∩ C1').card + 1 := by
            have h1 : (G.neighborFinset d).card = (insert b (G.neighborFinset d ∩ C1')).card := congrArg Finset.card hNd_eq
            rw [h1, Finset.card_insert_of_notMem hb_not_inter]
          have hdegd_card : 3 ≤ (G.neighborFinset d).card := by
            rw [G.card_neighborFinset_eq_degree]; exact hrest d hdz_
          omega
        exact m0_1_n12_twin G hConn z u a b c d hdz1 huz hua hub hab hac hbd hcd C1'
          hC1'card hC1'conn hcC hdC hdisj_z hdisj_u hdisj_a hdisj_b hn12 hcover hmin_C1' hc2 hd2
      · exact Or.inr (twin_bridge_ls6 G hConn z hrest hdz1 hn12 u a b c d huz hua hub hab hac hbd hcd
          hc_ne_b hd_ne_a hNu_eq haC1 hbC1 hcC1 hdC1 hNacard2 hNbcard2 C1' (by dsimp [C1', C1]) hC1'conn)
  · exact Or.inr (kw3_m0_1_n12_k2_reduce G hConn z hrest hdz1 u huz hn12 hdu3 a b hab_ne hNu_eq htwin)

/-- **Cell (B) dichotomy glue**: `c0_dichotomy`'s `CompCDS_k C0 3 ∨ (CompCDS_k C0 2 ∧ HamPath C0)`
with `c1_dichotomy_ge2`'s `CompCDS_k C1 3 ∧ (HamPath C1 ∨ CompCDS_k C1 4)` forces either
`6 ≤ Ls G` (`3+3`, `3+4`, `2+4`) or traceability (`HamPath C0 ∧ HamPath C1`). -/
lemma delZ_s3_cellB_glue (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (C0 C1 : Finset V) (hdisj : Disjoint C0 C1)
    (hcover : Finset.univ.erase u = C0 ∪ C1)
    (hC0 : CompCDS_k G C0 u 3 ∨ (CompCDS_k G C0 u 2 ∧ HasHamPathFromNu G C0 u))
    (hC1 : CompCDS_k G C1 u 3 ∧ (HasHamPathFromNu G C1 u ∨ CompCDS_k G C1 u 4)) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  rcases hC1 with ⟨hC1_3, hC1_alt⟩
  rcases hC0 with hC0_3 | hC0_2ham
  · exact Or.inr (ls6_of_compCDS_gluing G u C0 C1 hdisj hcover (by omega : 6 ≤ 3 + 3) hC0_3 hC1_3)
  · rcases hC0_2ham with ⟨hC0_2, hP0⟩
    rcases hC1_alt with hP1 | hC1_4
    · left
      have hC0pos : 1 ≤ C0.card := by
        obtain ⟨P, hcov, _, _⟩ := hP0
        exact Finset.card_pos.mpr ⟨P.f 0, hcov 0⟩
      have hC1pos : 1 ≤ C1.card := by
        obtain ⟨P, hcov, _, _⟩ := hP1
        exact Finset.card_pos.mpr ⟨P.f 0, hcov 0⟩
      exact traceable_of_hamPath_gluing G u C0 C1 hC0pos hC1pos hdisj hcover hP0 hP1
    · exact Or.inr (ls6_of_compCDS_gluing G u C0 C1 hdisj hcover (by omega : 6 ≤ 2 + 4) hC0_2 hC1_4)

/-- **Full S3 cut dispatch** (`9 ≤ n ≤ 13`, `¬ IsTwoConnected`), assembling the whole
STATUS_S3_CUT tree. Three plug-in hypotheses remain (to be discharged in later passes):

* `hPosa : ∀ u C1, C1 = (univ.erase u).erase z → G.Adj u z → ¬ HasHamPathFromNu G C1 u →
  6 ≤ Ls G` — cell (A): m0=1, `n ∈ {9,10,11}`, `C1` has no Hamilton path from a neighbour of `u`.
* `hTwin_tri : ∀ u a b c, G.Adj a b → G.Adj a c → G.Adj b c → G.neighborFinset u = {z, a, b} →
  G.degree z = 1 → Fintype.card V = 12 → ¬ IsTraceable G → 6 ≤ Ls G` — m0=1, `n = 12`, `deg u = 3`, the twin branch (n=12 hypothesis added: the only call site is inside the `n = 12` branch)
  triangle `c = d` (traceable case handled inline via `by_cases`; s7plus `R38_S3_TwinTri.lean`);
  the `c ≠ d` sub-cases are discharged inline (`m0_1_n12_twin` connected, `twin_bridge_ls6`
  disconnected), and the non-twin branch by `kw3_m0_1_n12_k2_reduce`.
* `hResidB : ∀ u C0 C1, C0 = delComp G u z → C1 = (univ.erase u)\C0 → IsConnectedSet G C1 →
  3 ≤ C0.card → |N(u)∩C1| ≤ 1 → IsTraceable G ∨ 6 ≤ Ls G` — cell (B) residual (|N(u)∩C1| = 1);
  the `|N(u)∩C1| ≥ 2` case is discharged inline via `c0_dichotomy` / `c1_dichotomy_ge2` /
  `delZ_s3_cellB_glue`.-/
theorem delZ_s3_9to13_cut_full [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (z : V) (hrest : ∀ v : V, v ≠ z → 3 ≤ G.degree v)
    (hdz : G.degree z < 3) (hn9 : 9 ≤ Fintype.card V) (hn13 : Fintype.card V ≤ 13)
    (hnot2 : ¬ IsTwoConnected G)
    (hPosa : ∀ (u : V) (C1 : Finset V), C1 = (Finset.univ.erase u).erase z →
      G.Adj u z → IsConnectedSet G C1 → G.degree z = 1 → Fintype.card V ≤ 11 →
      ¬ HasHamPathFromNu G C1 u → (6 : ℝ) ≤ Ls G)
    (hTwin_tri : ∀ (u a b c : V), G.Adj a b → G.Adj a c → G.Adj b c →
      G.neighborFinset u = {z, a, b} → G.degree z = 1 →
      G.degree a = 3 → G.degree b = 3 → c ≠ u → Fintype.card V = 12 →
      ¬ IsTraceable G → (6 : ℝ) ≤ Ls G)
    (hResidB : ∀ (u : V) (C0 C1 : Finset V), C0 = delComp G u z →
      C1 = (Finset.univ.erase u) \ C0 → IsConnectedSet G C1 →
      3 ≤ C0.card → (G.neighborFinset u ∩ C1).card ≤ 1 →
      IsTraceable G ∨ (6 : ℝ) ≤ Ls G) :
    IsTraceable G ∨ (6 : ℝ) ≤ Ls G := by
  classical
  have hnotall : ∃ u : V, ¬ IsConnectedSet G (Finset.univ.erase u) := by
    by_contra h
    push_neg at h
    exact hnot2 ⟨hConn, h⟩
  obtain ⟨u, hdisc⟩ := hnotall
  by_cases huz0 : u = z
  · subst u
    right
    exact delZ_cut_at_z G hConn z hrest hdz (by omega) hdisc
  · let C0 := delComp G u z
    let C1 := (Finset.univ.erase u) \ C0
    have hzu : z ≠ u := fun hzu0 => huz0 hzu0.symm
    have hzC0 : z ∈ C0 := by
      dsimp [C0]
      exact mem_delComp_self G (Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩)
    have hC0conn : IsConnectedSet G C0 := by
      dsimp [C0]
      exact delComp_isConnectedSet G (Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩)
    have huC0 : u ∉ C0 := by
      intro h
      have hu : u ∈ Finset.univ.erase u := delComp_subset G u z (by simpa [C0] using h)
      exact (Finset.mem_erase.mp hu).1 rfl
    have hcover_u : Finset.univ.erase u = C0 ∪ C1 := by
      dsimp [C1]
      exact (Finset.union_sdiff_of_subset (delComp_subset G u z)).symm
    by_cases hC1disc : ¬ IsConnectedSet G C1
    · right
      have hC1ne : C1.Nonempty := by
        by_contra h
        have hC1empty : C1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        have huniv : Finset.univ.erase u = C0 := by
          rw [hcover_u, hC1empty, Finset.union_empty]
        exact hdisc (by simpa [huniv] using hC0conn)
      exact delZ_cut_multi_comp G hConn z hrest u huz0 (by omega) hC1disc hC1ne
    · have hC1conn : IsConnectedSet G C1 := not_not.mp hC1disc
      by_cases hC0card1 : C0.card = 1
      · -- m0 = 1
        have hC0eq : C0 = {z} := by
          ext x
          constructor
          · intro hx
            by_cases hxz : x = z
            · rw [hxz]; exact Finset.mem_singleton_self z
            · exfalso
              have hpair : ({z, x} : Finset V) ⊆ C0 := by
                intro y hy
                rcases Finset.mem_insert.mp hy with hyz | hyx
                · rw [hyz]; exact hzC0
                · rw [Finset.mem_singleton.mp hyx]; exact hx
              have hzx : z ≠ x := fun hzx0 => hxz hzx0.symm
              have hcard : ({z, x} : Finset V).card = 2 := by
                simp [hzx]
              have hle2 : 2 ≤ C0.card := by
                rw [← hcard]
                exact Finset.card_le_card hpair
              omega
          · intro hx
            rw [Finset.mem_singleton.mp hx]; exact hzC0
        have hNsub : G.neighborFinset z ⊆ {u} := by
          intro w hw
          have hsub : G.neighborFinset z ⊆ insert u (delComp G u z) :=
            delComp_neighborFinset_sub (G := G) (u := u) (x := z) z (by simpa [C0] using hzC0)
          have hw_insert : w ∈ insert u C0 := by
            simpa [C0] using hsub hw
          rcases Finset.mem_insert.mp hw_insert with hwu | hwC0
          · rw [hwu]; exact Finset.mem_singleton_self u
          · have hwz : w = z := by rw [hC0eq] at hwC0; exact Finset.mem_singleton.mp hwC0
            have hzz : G.Adj z z := hwz ▸ (G.mem_neighborFinset z w).mp hw
            exact False.elim (hzz.ne rfl)
        have hdegz1 : G.degree z = 1 := by
          have hcard : (G.neighborFinset z).card = 1 := by
            have hpos : 1 ≤ G.degree z := degree_pos_of_connected G hConn z
            have hle : (G.neighborFinset z).card ≤ 1 := by
              simpa using (Finset.card_le_card hNsub)
            have hpos_card : 1 ≤ (G.neighborFinset z).card := by
              rwa [← G.card_neighborFinset_eq_degree] at hpos
            omega
          rwa [← G.card_neighborFinset_eq_degree]
        have huz_adj : G.Adj u z := by
          have hNne : (G.neighborFinset z).Nonempty := Finset.card_pos.mp (by
            rw [G.card_neighborFinset_eq_degree, hdegz1]; omega)
          obtain ⟨w, hw⟩ := hNne
          have hwu : w = u := Finset.mem_singleton.mp (hNsub hw)
          rw [hwu] at hw
          exact ((G.mem_neighborFinset z u).mp hw).symm
        have hC1eq : C1 = (Finset.univ.erase u).erase z := by
          dsimp [C1]
          rw [hC0eq, Finset.sdiff_singleton_eq_erase]
        by_cases hn13eq : Fintype.card V = 13
        · right
          exact kw3_m0_1_n13 G hConn z hrest hdegz1 u huz_adj hn13eq
        · by_cases hn12eq : Fintype.card V = 12
          · by_cases hdu4 : 4 ≤ G.degree u
            · right
              exact kw3_m0_1_high_deg_u G hConn z hrest u huz_adj (Or.inl ⟨by omega, hdu4⟩)
            · have hdu3 : G.degree u = 3 := by
                have hdu_ge3 : 3 ≤ G.degree u := hrest u huz0
                have hdu_le3 : G.degree u ≤ 3 := by omega
                omega
              exact m0_1_n12_deg3 G hConn z hrest hdegz1 u huz_adj hn12eq hdu3
                (fun a b c hab hac hbc hNu hdz1 hda3 hdb3 hc_ne_u htr =>
                  hTwin_tri u a b c hab hac hbc hNu hdz1 hda3 hdb3 hc_ne_u hn12eq htr)
          · -- n ∈ {9,10,11}
            by_cases hHP : HasHamPathFromNu G C1 u
            · left
              have hC1pos : 1 ≤ C1.card := by
                have hlt : 0 < C1.card := Finset.card_pos.mpr hC1conn.1
                omega
              have hdisj0 : Disjoint ({z} : Finset V) C1 := by
                rw [Finset.disjoint_singleton_left]
                intro h
                have hzC1' : z ∉ C1 := by
                  rw [hC1eq]
                  intro hz
                  exact (Finset.mem_erase.mp hz).1 rfl
                exact hzC1' h
              have hcover0 : Finset.univ.erase u = ({z} : Finset V) ∪ C1 := by
                rw [hC1eq]
                ext x
                simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
                constructor
                · intro hxu
                  by_cases hxz : x = z
                  · exact Or.inl hxz
                  · exact Or.inr ⟨hxz, hxu⟩
                · intro h
                  rcases h with hxz | hrest
                  · rw [hxz]
                    exact ⟨hzu, Finset.mem_univ z⟩
                  · exact hrest.2
              have hP0 : HasHamPathFromNu G ({z} : Finset V) u := by
                have hzcard : ({z} : Finset V).card = 1 := by simp
                refine ⟨⟨fun _ => z,
                  fun a b _ => Fin.ext (by
                    have ha : a.val = 0 := Nat.lt_one_iff.mp (by simpa [hzcard] using a.2)
                    have hb : b.val = 0 := Nat.lt_one_iff.mp (by simpa [hzcard] using b.2)
                    omega),
                  fun t => by
                    have ht : t.val < 0 := by simpa [hzcard] using t.2
                    omega⟩, ?_, ?_, ?_⟩
                · intro i; exact Finset.mem_singleton_self z
                · intro v hv; exact ⟨0, (Finset.mem_singleton.mp hv).symm⟩
                · exact huz_adj
              exact traceable_of_hamPath_gluing G u ({z} : Finset V) C1 (by simp) hC1pos hdisj0 hcover0 hP0 hHP
            · right
              have hn11 : Fintype.card V ≤ 11 := by omega
              exact hPosa u C1 hC1eq huz_adj hC1conn hdegz1 hn11 hHP
      · -- 2 ≤ C0.card (cell (B))
        have hC0pos : 1 ≤ C0.card := Finset.card_pos.mpr ⟨z, hzC0⟩
        have hC0ge2' : 2 ≤ C0.card := by omega
        have hC0_ne2 : C0.card ≠ 2 := by
          simpa [C0] using delComp_card_ne_two G z hrest u (by simpa [C0] using hzC0)
        have hC0ge3 : 3 ≤ C0.card := by omega
        have huC1 : u ∉ C1 := by
          dsimp [C1]; intro h; exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hzC1 : z ∉ C1 := by
          dsimp [C1]; intro h; exact (Finset.mem_sdiff.mp h).2 hzC0
        have hC1closed : ∀ v ∈ C1, G.neighborFinset v ⊆ insert u C1 := by
          intro v hv w hw
          have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          by_cases hwu : w = u
          · rw [hwu]; exact Finset.mem_insert_self u C1
          · have hwU : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
            have hvC1 : v ∈ (Finset.univ.erase u) \ delComp G u z := by simpa [C1] using hv
            have hvU : v ∈ Finset.univ.erase u := (Finset.mem_sdiff.mp hvC1).1
            by_cases hwC0 : w ∈ delComp G u z
            · have hvC0 : v ∈ delComp G u z := delComp_closed_adj G hwC0 hvU hvw.symm
              exact False.elim ((Finset.mem_sdiff.mp hvC1).2 hvC0)
            · have hwC1 : w ∈ C1 := by
                dsimp [C1]
                exact Finset.mem_sdiff.mpr ⟨hwU, hwC0⟩
              exact Finset.mem_insert_of_mem hwC1
        obtain ⟨hC1card3, hC1min⟩ := comp_deg_ge_three_of_no_z G z hrest u C1 hC1conn.1 huC1 hzC1 hC1closed
        have hdisj_C0C1 : Disjoint C0 C1 := by
          rw [Finset.disjoint_left]
          intro x hxC0 hxC1
          have hxC1' : x ∈ (Finset.univ.erase u) \ C0 := by dsimp [C1] at hxC1; exact hxC1
          exact (Finset.mem_sdiff.mp hxC1').2 hxC0
        have hC0le9 : C0.card ≤ 9 := delComp_card_le_nine u C0 C1 hcover_u hdisj_C0C1 hn13 hC1card3
        have hC1le9 : C1.card ≤ 9 := by
          have hcard : C0.card + C1.card = Fintype.card V - 1 := by
            have h1 := Finset.card_union_of_disjoint hdisj_C0C1
            rw [← hcover_u, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at h1
            omega
          omega
        have hC0u : ∃ x ∈ C0, G.Adj u x := by
          simpa [C0] using delComp_exists_adj_u G hConn (Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩)
        have hclosed0 : ∀ v ∈ C0, G.neighborFinset v ⊆ insert u C0 := by
          intro v hv w hw
          have hsub : G.neighborFinset v ⊆ insert u (delComp G u z) :=
            delComp_neighborFinset_sub (G := G) (u := u) (x := z) v (by simpa [C0] using hv)
          simpa [C0] using hsub hw
        have hc0 := c0_dichotomy G hConn z hrest hdz u huz0 C0 hzC0 huC0 hC0conn hC0u hclosed0 hC0ge3 hC0le9
        by_cases hNuC1_ge2 : 2 ≤ (G.neighborFinset u ∩ C1).card
        · have hc1 := c1_dichotomy_ge2 G C1 u huC1 hC1conn hNuC1_ge2 hC1min hC1card3 hC1le9
          exact delZ_s3_cellB_glue G u C0 C1 hdisj_C0C1 hcover_u hc0 hc1
        · exact hResidB u C0 C1 rfl (by dsimp [C1]) hC1conn hC0ge3
            (by omega : (G.neighborFinset u ∩ C1).card ≤ 1)

end WOWII190

#print axioms WOWII190.c1_dichotomy_le1
