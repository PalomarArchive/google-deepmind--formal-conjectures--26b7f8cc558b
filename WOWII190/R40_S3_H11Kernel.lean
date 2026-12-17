module

public import WOWII190.R40_S3_H11Kernel_Part1

@[expose] public section


set_option maxHeartbeats 1200000

namespace WOWII190
open SimpleGraph Finset Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma k2_singleton_in_A {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1)
    (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y)) :
    ∀ K ∈ comps, K.card = 1 → ∀ v ∈ K, v ∈ G.neighborFinset u ∩ C1 := by
  intro K hK hK1 v hvK
  have hKF := (hcomps K hK).1
  have hvC := (Finset.mem_sdiff.mp (hKF hvK)).1
  have hsub : G.neighborFinset v ∩ C1 ⊆ S := fun w hw => by
    obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
    by_contra hwS
    have hwK := (hcomps K hK).2.2.2.1 v hvK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩)
      ((G.mem_neighborFinset v w).mp hvw)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hK1
    rw [hx] at hvK hwK
    have hvw_eq : v = w := (Finset.mem_singleton.mp hvK).trans (Finset.mem_singleton.mp hwK).symm
    exact (G.loopless.irrefl v) (hvw_eq ▸ (G.mem_neighborFinset v w).mp hvw)
  have hle2 : (G.neighborFinset v ∩ C1).card ≤ 2 := (Finset.card_le_card hsub).trans_eq hS2
  by_contra hvA
  have h3 := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at h3
  omega

private lemma comp5_two_entry_ham {G : SimpleGraph V} [DecidableRel G.Adj]
    (K v1 : Finset V) (hK5 : K.card = 5)
    (hKconn : (G.induce (K : Set V)).Connected)
    (hv12 : v1.card = 2) (hv12_sub : v1 ⊆ K)
    (hdeg_rem : ∀ z ∈ K \ v1, 3 ≤ (G.neighborFinset z ∩ K).card) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K) ∧ p 0 ∈ v1 ∧
      ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  have hKpos : ∀ v ∈ K, 1 ≤ (G.neighborFinset v ∩ K).card := fun v hv => by
    by_contra h0
    have hemp : G.neighborFinset v ∩ K = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨w, hw, hvw⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) v
    exact (hKconn.preconnected ⟨v, hv⟩ ⟨w, hw⟩).elim fun p => by
      cases p with
      | nil => exact hvw rfl
      | @cons _ x _ hadj _ =>
        exact Finset.notMem_empty x.1 (hemp ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x.1).mpr hadj, x.2⟩)
  obtain ⟨a, b, hab, hv1_eq⟩ := Finset.card_eq_two.mp hv12
  have haK : a ∈ K := hv12_sub (by rw [hv1_eq]; simp)
  have hbK : b ∈ K := hv12_sub (by rw [hv1_eq]; simp)
  have hrem3 : (K \ v1).card = 3 := by rw [Finset.card_sdiff_of_subset hv12_sub, hK5, hv12]
  obtain ⟨x, y, z, hxy, hxz, hyz, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
  have hx_in : x ∈ K \ v1 := by rw [hrem_eq]; simp
  have hy_in : y ∈ K \ v1 := by rw [hrem_eq]; simp
  have hz_in : z ∈ K \ v1 := by rw [hrem_eq]; simp
  have hxK : x ∈ K := (Finset.mem_sdiff.mp hx_in).1
  have hyK : y ∈ K := (Finset.mem_sdiff.mp hy_in).1
  have hzK : z ∈ K := (Finset.mem_sdiff.mp hz_in).1
  have hxa : x ≠ a := fun h => (Finset.mem_sdiff.mp hx_in).2 (by rw [hv1_eq, h]; simp)
  have hxb : x ≠ b := fun h => (Finset.mem_sdiff.mp hx_in).2 (by rw [hv1_eq, h]; simp)
  have hya : y ≠ a := fun h => (Finset.mem_sdiff.mp hy_in).2 (by rw [hv1_eq, h]; simp)
  have hyb : y ≠ b := fun h => (Finset.mem_sdiff.mp hy_in).2 (by rw [hv1_eq, h]; simp)
  have hza : z ≠ a := fun h => (Finset.mem_sdiff.mp hz_in).2 (by rw [hv1_eq, h]; simp)
  have hzb : z ≠ b := fun h => (Finset.mem_sdiff.mp hz_in).2 (by rw [hv1_eq, h]; simp)
  have hKeq : K = {a, b, x, y, z} := by
    have hu : v1 ∪ (K \ v1) = K := Finset.union_sdiff_of_subset hv12_sub
    rw [hrem_eq, hv1_eq] at hu
    rw [← hu]; ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have mk5 : ∀ p0 p1 p2 p3 p4 : V, p0 ∈ v1 →
      p0 ∈ K → p1 ∈ K → p2 ∈ K → p3 ∈ K → p4 ∈ K →
      p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p0 ≠ p4 →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      G.Adj p0 p1 → G.Adj p1 p2 → G.Adj p2 p3 → G.Adj p3 p4 →
      ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K) ∧ p 0 ∈ v1 ∧
        ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
    intro p0 p1 p2 p3 p4 hp0v h0 h1 h2 h3 h4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 e01 e12 e23 e34
    refine ⟨![p0, p1, p2, p3, p4], fun i j hij => ?_, fun i => by fin_cases i <;> assumption, hp0v,
      fun i => by fin_cases i <;> simpa⟩
    fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first
      | rfl | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h04 | exact absurd hij.symm h04
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h14 | exact absurd hij.symm h14
      | exact absurd hij h23 | exact absurd hij.symm h23
      | exact absurd hij h24 | exact absurd hij.symm h24
      | exact absurd hij h34 | exact absurd hij.symm h34
  have ha_v1 : a ∈ v1 := by rw [hv1_eq]; simp
  have hb_v1 : b ∈ v1 := by rw [hv1_eq]; simp
  have hrem_hit_v1 : ∀ w ∈ K \ v1, G.Adj w a ∨ G.Adj w b := fun w hw => by
    by_contra hno; push Not at hno
    have hsub : G.neighborFinset w ∩ K ⊆ (K \ v1).erase w := fun t ht => by
      have hwt := (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1
      have htK := (Finset.mem_inter.mp ht).2
      refine Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl w) (h ▸ hwt), Finset.mem_sdiff.mpr ⟨htK, fun htv => ?_⟩⟩
      rw [hv1_eq] at htv; simp only [Finset.mem_insert, Finset.mem_singleton] at htv
      rcases htv with rfl | rfl
      · exact hno.1 hwt
      · exact hno.2 hwt
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw, hrem3] at hc
    have := hdeg_rem w hw; omega
  have hrem_miss_both : ∀ w t : V, w ∈ K \ v1 → t ∈ K \ v1 → w ≠ t → ¬ G.Adj w t →
      G.Adj w a ∧ G.Adj w b ∧ G.Adj t a ∧ G.Adj t b := by
    intro w t hw ht hwt hno
    have hit_both : ∀ q1 q2 : V, q1 ∈ K \ v1 → q2 ∈ K \ v1 → q1 ≠ q2 → ¬ G.Adj q1 q2 →
        G.Adj q1 a ∧ G.Adj q1 b := fun q1 q2 hq1 hq2 hq12 hqno => by
      have hsub : G.neighborFinset q1 ∩ K ⊆ ({a, b} ∪ ((K \ v1).erase q1).erase q2) := fun r hr => by
        have hqr := (G.mem_neighborFinset q1 r).mp (Finset.mem_inter.mp hr).1
        have hrK := (Finset.mem_inter.mp hr).2
        by_cases hrv : r ∈ v1
        · rw [hv1_eq] at hrv; exact Finset.mem_union_left _ hrv
        · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hqno (h ▸ hqr),
            Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl q1) (h ▸ hqr), Finset.mem_sdiff.mpr ⟨hrK, hrv⟩⟩⟩)
      have hcard_er : (((K \ v1).erase q1).erase q2).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq12.symm, hq2⟩), Finset.card_erase_of_mem hq1, hrem3]
      have h3 := hdeg_rem q1 hq1
      have hsub_a : G.neighborFinset q1 ∩ K ⊆ ({b} ∪ ((K \ v1).erase q1).erase q2) → False := fun hsuba => by
        have hc := (Finset.card_le_card hsuba).trans (Finset.card_union_le _ _)
        rw [Finset.card_singleton, hcard_er] at hc; omega
      have hsub_b : G.neighborFinset q1 ∩ K ⊆ ({a} ∪ ((K \ v1).erase q1).erase q2) → False := fun hsubb => by
        have hc := (Finset.card_le_card hsubb).trans (Finset.card_union_le _ _)
        rw [Finset.card_singleton, hcard_er] at hc; omega
      refine ⟨?_, ?_⟩
      · by_contra hna; apply hsub_a; intro r hr
        rcases Finset.mem_union.mp (hsub hr) with hrab | hrk
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hrab
          rcases hrab with rfl | rfl
          · exact absurd ((G.mem_neighborFinset q1 r).mp (Finset.mem_inter.mp hr).1) hna
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self r)
        · exact Finset.mem_union_right _ hrk
      · by_contra hnb; apply hsub_b; intro r hr
        rcases Finset.mem_union.mp (hsub hr) with hrab | hrk
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hrab
          rcases hrab with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self r)
          · exact absurd ((G.mem_neighborFinset q1 r).mp (Finset.mem_inter.mp hr).1) hnb
        · exact Finset.mem_union_right _ hrk
    exact ⟨(hit_both w t hw ht hwt hno).1, (hit_both w t hw ht hwt hno).2,
      (hit_both t w ht hw hwt.symm (fun h => hno h.symm)).1, (hit_both t w ht hw hwt.symm (fun h => hno h.symm)).2⟩
  by_cases exy : G.Adj x y
  · by_cases eyz : G.Adj y z
    · by_cases exz : G.Adj x z
      · -- `x,y,z` is a triangle!
        by_cases eab : G.Adj a b
        · rcases hrem_hit_v1 x hx_in with hxa_adj | hxb_adj
          · exact mk5 b a x y z hb_v1 hbK haK hxK hyK hzK hab.symm hxb.symm hyb.symm hzb.symm hxa.symm hya.symm hza.symm hxy hxz hyz eab.symm hxa_adj.symm exy eyz
          · exact mk5 a b x y z ha_v1 haK hbK hxK hyK hzK hab hxa.symm hya.symm hza.symm hxb.symm hyb.symm hzb.symm hxy hxz hyz eab hxb_adj.symm exy eyz
        · obtain ⟨qa, hqa_in⟩ := Finset.card_pos.mp (by have := hKpos a haK; omega : 0 < (G.neighborFinset a ∩ K).card)
          have eaq := (G.mem_neighborFinset a qa).mp (Finset.mem_inter.mp hqa_in).1
          have hqaK := (Finset.mem_inter.mp hqa_in).2
          have hqa_rem : qa ∈ K \ v1 := Finset.mem_sdiff.mpr ⟨hqaK, fun h => by
            rw [hv1_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl
            · exact absurd eaq (G.loopless.irrefl _)
            · exact eab eaq⟩
          obtain ⟨qb, hqb_in⟩ := Finset.card_pos.mp (by have := hKpos b hbK; omega : 0 < (G.neighborFinset b ∩ K).card)
          have ebq := (G.mem_neighborFinset b qb).mp (Finset.mem_inter.mp hqb_in).1
          have hqbK := (Finset.mem_inter.mp hqb_in).2
          have hqb_rem : qb ∈ K \ v1 := Finset.mem_sdiff.mpr ⟨hqbK, fun h => by
            rw [hv1_eq] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl
            · exact eab ebq.symm
            · exact absurd ebq (G.loopless.irrefl _)⟩
          have htri_solve : ∀ q1 q2 q3 : V, q1 ∈ K \ v1 → q2 ∈ K \ v1 → q3 ∈ K \ v1 →
              q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 → G.Adj q1 q2 → G.Adj q2 q3 → G.Adj q1 q3 →
              G.Adj a q1 → G.Adj b q2 →
              ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K) ∧ p 0 ∈ v1 ∧
                ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := fun q1 q2 q3 hq1 hq2 hq3 h12 h13 h23 e12 e23 e13 ea1 eb2 =>
            mk5 a q1 q3 q2 b ha_v1 haK (Finset.mem_sdiff.mp hq1).1 (Finset.mem_sdiff.mp hq3).1 (Finset.mem_sdiff.mp hq2).1 hbK
              (fun h => (Finset.mem_sdiff.mp hq1).2 (by rw [hv1_eq, ← h]; simp))
              (fun h => (Finset.mem_sdiff.mp hq3).2 (by rw [hv1_eq, ← h]; simp))
              (fun h => (Finset.mem_sdiff.mp hq2).2 (by rw [hv1_eq, ← h]; simp))
              hab h13 h12
              (fun h => (Finset.mem_sdiff.mp hq1).2 (by rw [hv1_eq, h]; simp))
              h23.symm
              (fun h => (Finset.mem_sdiff.mp hq3).2 (by rw [hv1_eq, h]; simp))
              (fun h => (Finset.mem_sdiff.mp hq2).2 (by rw [hv1_eq, h]; simp))
              ea1 e13 e23.symm eb2.symm
          by_cases hqab : qa = qb
          · obtain ⟨q2, q3, hq23, hqer⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hqa_rem, hrem3] : ((K \ v1).erase qa).card = 2)
            have hq2_in : q2 ∈ K \ v1 := (Finset.mem_erase.mp (hqer ▸ Finset.mem_insert_self q2 _)).2
            have hq3_in : q3 ∈ K \ v1 := (Finset.mem_erase.mp (hqer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q3))).2
            have hq2a : q2 ≠ qa := (Finset.mem_erase.mp (hqer ▸ Finset.mem_insert_self q2 _)).1
            have hq3a : q3 ≠ qa := (Finset.mem_erase.mp (hqer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q3))).1
            have htri_all : ∀ s t : V, s ∈ K \ v1 → t ∈ K \ v1 → s ≠ t → G.Adj s t := fun s t hs ht hst => by
              rw [hrem_eq] at hs ht; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
              rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
              · exact absurd rfl hst
              · exact exy
              · exact exz
              · exact exy.symm
              · exact absurd rfl hst
              · exact eyz
              · exact exz.symm
              · exact eyz.symm
              · exact absurd rfl hst
            rcases hrem_hit_v1 q2 hq2_in with hq2_a | hq2_b
            · exact htri_solve q2 qa q3 hq2_in hqa_rem hq3_in hq2a hq23 hq3a.symm (htri_all _ _ hq2_in hqa_rem hq2a) (htri_all _ _ hqa_rem hq3_in hq3a.symm) (htri_all _ _ hq2_in hq3_in hq23) hq2_a.symm (hqab ▸ ebq)
            · exact htri_solve qa q2 q3 hqa_rem hq2_in hq3_in hq2a.symm hq3a.symm hq23 (htri_all _ _ hqa_rem hq2_in hq2a.symm) (htri_all _ _ hq2_in hq3_in hq23) (htri_all _ _ hqa_rem hq3_in hq3a.symm) eaq hq2_b.symm
          · have htri_all : ∀ s t : V, s ∈ K \ v1 → t ∈ K \ v1 → s ≠ t → G.Adj s t := fun s t hs ht hst => by
              rw [hrem_eq] at hs ht; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
              rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
              · exact absurd rfl hst
              · exact exy
              · exact exz
              · exact exy.symm
              · exact absurd rfl hst
              · exact eyz
              · exact exz.symm
              · exact eyz.symm
              · exact absurd rfl hst
            obtain ⟨qc, hqc_eq⟩ := Finset.card_eq_one.mp (by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hqab, hqb_rem⟩),
                  Finset.card_erase_of_mem hqa_rem, hrem3] : (((K \ v1).erase qa).erase qb).card = 1)
            have hqc_er := hqc_eq ▸ Finset.mem_singleton_self qc
            have hqc_b : qc ≠ qb := (Finset.mem_erase.mp hqc_er).1
            have hqc_a : qc ≠ qa := (Finset.mem_erase.mp (Finset.mem_erase.mp hqc_er).2).1
            have hqc_in : qc ∈ K \ v1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hqc_er).2).2
            exact htri_solve qa qb qc hqa_rem hqb_rem hqc_in hqab hqc_a.symm hqc_b.symm
              (htri_all _ _ hqa_rem hqb_rem hqab) (htri_all _ _ hqb_rem hqc_in hqc_b.symm) (htri_all _ _ hqa_rem hqc_in hqc_a.symm) eaq ebq
      · obtain ⟨hxa_adj, hxb_adj, hza_adj, hzb_adj⟩ := hrem_miss_both x z hx_in hz_in hxz exz
        exact mk5 a x b z y ha_v1 haK hxK hbK hzK hyK hxa.symm hab hza.symm hya.symm hxb hxz hxy hzb.symm hyb.symm hyz.symm hxa_adj.symm hxb_adj hzb_adj.symm eyz.symm
    · obtain ⟨hya_adj, hyb_adj, hza_adj, hzb_adj⟩ := hrem_miss_both y z hy_in hz_in hyz eyz
      by_cases exz : G.Adj x z
      · exact mk5 a y b z x ha_v1 haK hyK hbK hzK hxK hya.symm hab hza.symm hxa.symm hyb hyz hxy.symm hzb.symm hxb.symm hxz.symm hya_adj.symm hyb_adj hzb_adj.symm exz.symm
      · exfalso
        have hsub : G.neighborFinset z ∩ K ⊆ {a, b} := fun w hw => by
          have hzw := (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1
          have hwK : w ∈ ({a, b, x, y, z} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
          rcases hwK with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hzw.symm exz
          · exact absurd hzw.symm eyz
          · exact absurd hzw (G.loopless.irrefl _)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_pair hab).le
        have := hdeg_rem z hz_in; omega
  · obtain ⟨hxa_adj, hxb_adj, hya_adj, hyb_adj⟩ := hrem_miss_both x y hx_in hy_in hxy exy
    by_cases eyz : G.Adj y z
    · rcases hrem_hit_v1 z hz_in with hza_adj | hzb_adj
      · exact mk5 b x a z y hb_v1 hbK hxK haK hzK hyK hxb.symm hab.symm hzb.symm hyb.symm hxa hxz hxy hza.symm hya.symm hyz.symm hxb_adj.symm hxa_adj hza_adj.symm eyz.symm
      · exact mk5 a x b z y ha_v1 haK hxK hbK hzK hyK hxa.symm hab hza.symm hya.symm hxb hxz hxy hzb.symm hyb.symm hyz.symm hxa_adj.symm hxb_adj hzb_adj.symm eyz.symm
    · exfalso
      have hsub : G.neighborFinset y ∩ K ⊆ {a, b} := fun w hw => by
        have hyw := (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp hw).1
        have hwK : w ∈ ({a, b, x, y, z} : Finset V) := hKeq ▸ (Finset.mem_inter.mp hw).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
        rcases hwK with rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hyw.symm exy
        · exact absurd hyw (G.loopless.irrefl _)
        · exact absurd hyw eyz
      have hc := (Finset.card_le_card hsub).trans (Finset.card_pair hab).le
      have := hdeg_rem y hy_in; omega

private lemma h11k_k2_ge5 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hsum : ∑ K ∈ comps, K.card = 9 - S.card)
    (hc5 : 5 ≤ comps.card) : False := by
  classical
  let A := G.neighborFinset u ∩ C1
  let I_comps := comps.filter (fun K => K.card = 1)
  let M_comps := comps.filter (fun K => 2 ≤ K.card)
  have hIM_disj : Disjoint I_comps M_comps := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hIM_eq : I_comps ∪ M_comps = comps := by
    ext K; simp only [Finset.mem_union, Finset.mem_filter, I_comps, M_comps]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hK
      have h1 := Finset.card_pos.mpr (hcomps K hK).2.1
      have hc : K.card = 1 ∨ 2 ≤ K.card := by omega
      rcases hc with h | h
      · exact Or.inl ⟨hK, h⟩
      · exact Or.inr ⟨hK, h⟩
  have hI_in_A : I_comps.biUnion id ⊆ A := Finset.biUnion_subset.mpr fun K hK v hv =>
    k2_singleton_in_A hres hSsub hS2 comps hcomps K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2 v hv
  have hI_le2 : I_comps.card ≤ 2 := by
    have hcard : (I_comps.biUnion id).card = I_comps.card := by
      refine (Finset.card_biUnion (fun a ha b hb hab =>
        hdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)).trans ?_
      calc ∑ K ∈ I_comps, K.card = ∑ _K ∈ I_comps, 1 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
        _ = I_comps.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hc := (Finset.card_le_card hI_in_A).trans_eq hA2
    omega
  have hcard_eq : I_comps.card + M_comps.card = comps.card := by
    rw [← Finset.card_union_of_disjoint hIM_disj, hIM_eq]
  have hsum_split : ∑ K ∈ comps, K.card = ∑ K ∈ I_comps, K.card + ∑ K ∈ M_comps, K.card := by
    rw [← hIM_eq, Finset.sum_union hIM_disj]
  have hsumI : I_comps.card ≤ ∑ K ∈ I_comps, K.card := by
    calc I_comps.card = ∑ _K ∈ I_comps, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ K ∈ I_comps, K.card := Finset.sum_le_sum fun K hK => (Finset.mem_filter.mp hK).2.ge
  have hsumM : 2 * M_comps.card ≤ ∑ K ∈ M_comps, K.card := by
    calc 2 * M_comps.card = ∑ _K ∈ M_comps, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ M_comps, K.card := Finset.sum_le_sum fun K hK => (Finset.mem_filter.mp hK).2
  omega

private lemma h11k_k2_c4 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hbiU : comps.biUnion id = C1 \ S)
    (hsum : ∑ K ∈ comps, K.card = 9 - S.card)
    (hc4 : comps.card = 4) : False := by
  classical
  let A := G.neighborFinset u ∩ C1
  let F := C1 \ S
  have hF7 : F.card = 7 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS2]
  let I_comps := comps.filter (fun K => K.card = 1)
  let M_comps := comps.filter (fun K => 2 ≤ K.card)
  have hIM_disj : Disjoint I_comps M_comps := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hIM_eq : I_comps ∪ M_comps = comps := by
    ext K; simp only [Finset.mem_union, Finset.mem_filter, I_comps, M_comps]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hK
      have h1 := Finset.card_pos.mpr (hcomps K hK).2.1
      have hc : K.card = 1 ∨ 2 ≤ K.card := by omega
      rcases hc with h | h
      · exact Or.inl ⟨hK, h⟩
      · exact Or.inr ⟨hK, h⟩
  let I := I_comps.biUnion id
  have hI_in_A : I ⊆ A := Finset.biUnion_subset.mpr fun K hK v hv =>
    k2_singleton_in_A hres hSsub hS2 comps hcomps K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2 v hv
  have hI_card_eq : I.card = I_comps.card := by
    refine (Finset.card_biUnion (fun a ha b hb hab =>
      hdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)).trans ?_
    calc ∑ K ∈ I_comps, K.card = ∑ _K ∈ I_comps, 1 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
      _ = I_comps.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hI_le2 : I_comps.card ≤ 2 := by
    have hc := (Finset.card_le_card hI_in_A).trans_eq hA2; omega
  have hcard_eq : I_comps.card + M_comps.card = 4 := by
    rw [← Finset.card_union_of_disjoint hIM_disj, hIM_eq, hc4]
  have hsum_split : ∑ K ∈ comps, K.card = ∑ K ∈ I_comps, K.card + ∑ K ∈ M_comps, K.card := by
    rw [← hIM_eq, Finset.sum_union hIM_disj]
  have hsumI : ∑ K ∈ I_comps, K.card = I_comps.card := by
    calc ∑ K ∈ I_comps, K.card = ∑ _K ∈ I_comps, 1 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
      _ = I_comps.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hsumM : 2 * M_comps.card ≤ ∑ K ∈ M_comps, K.card := by
    calc 2 * M_comps.card = ∑ _K ∈ M_comps, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ M_comps, K.card := Finset.sum_le_sum fun K hK => (Finset.mem_filter.mp hK).2
  have hI_pos : 1 ≤ I_comps.card := by omega
  by_cases hI2 : I_comps.card = 2
  · have hI_eqA : I = A := Finset.eq_of_subset_of_card_le hI_in_A (by rw [hI_card_eq, hI2, hA2])
    have hM2 : M_comps.card = 2 := by omega
    obtain ⟨K1, K2, hK12, hMeq⟩ := Finset.card_eq_two.mp hM2
    have hK1_M : K1 ∈ M_comps := by rw [hMeq]; simp
    have hK2_M : K2 ∈ M_comps := by rw [hMeq]; simp
    have hK1_in := (Finset.mem_filter.mp hK1_M).1
    have hK2_in := (Finset.mem_filter.mp hK2_M).1
    have hK1_2 := (Finset.mem_filter.mp hK1_M).2
    have hK2_2 := (Finset.mem_filter.mp hK2_M).2
    have hsumM5 : K1.card + K2.card = 5 := by
      have h5 : ∑ K ∈ M_comps, K.card = 5 := by omega
      rw [hMeq, Finset.sum_pair hK12] at h5; exact h5
    have hK_case : (K1.card = 2 ∧ K2.card = 3) ∨ (K2.card = 2 ∧ K1.card = 3) := by omega
    have hboth : ∀ P2 P3 : Finset V, P2 ∈ M_comps → P3 ∈ M_comps → P2 ≠ P3 →
        P2.card = 2 → P3.card = 3 → False := by
      intro P2 P3 hP2M hP3M hP23 hP2_2 hP3_3
      have hP2_in := (Finset.mem_filter.mp hP2M).1
      have hP3_in := (Finset.mem_filter.mp hP3M).1
      have hIP2_disj : Disjoint I P2 := (Finset.disjoint_biUnion_left _ _ _).mpr fun K hK =>
        hdisj K (Finset.mem_filter.mp hK).1 P2 hP2_in (fun h => Finset.disjoint_left.mp hIM_disj hK (h ▸ hP2M))
      have hP2_notA : ∀ v ∈ P2, v ∉ A := fun v hv hvA => by
        rw [← hI_eqA] at hvA; exact Finset.disjoint_right.mp hIP2_disj hv hvA
      have hIP3_disj : Disjoint I P3 := (Finset.disjoint_biUnion_left _ _ _).mpr fun K hK =>
        hdisj K (Finset.mem_filter.mp hK).1 P3 hP3_in (fun h => Finset.disjoint_left.mp hIM_disj hK (h ▸ hP3M))
      have hP3_notA : ∀ v ∈ P3, v ∉ A := fun v hv hvA => by
        rw [← hI_eqA] at hvA; exact Finset.disjoint_right.mp hIP3_disj hv hvA
      have hI_hitS : ∀ v ∈ I, ∀ s ∈ S, G.Adj v s := fun v hv s hs => by
        have hvK := Finset.mem_biUnion.mp hv
        obtain ⟨K, hK, hvK'⟩ := hvK
        have hK_in := (Finset.mem_filter.mp hK).1
        have hvC := (Finset.mem_sdiff.mp ((hcomps K hK_in).1 hvK')).1
        have h2 := (resid_degC_bounds hres hvC).1; dsimp [degC] at h2
        have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ S := fun w hw => by
          obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
          refine Finset.mem_inter.mpr ⟨hvw, ?_⟩
          by_contra hwS
          have hwK := (hcomps K hK_in).2.2.2.1 v hvK' w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) ((G.mem_neighborFinset v w).mp hvw)
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hK).2
          rw [hx] at hvK' hwK
          exact (G.loopless.irrefl v) (((Finset.mem_singleton.mp hvK').trans (Finset.mem_singleton.mp hwK).symm) ▸
            (G.mem_neighborFinset v w).mp hvw)
        have heq : G.neighborFinset v ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hS2]; exact h2.trans (Finset.card_le_card hsub))
        exact (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp (heq ▸ hs)).1
      have hP2_hitS : ∀ v ∈ P2, ∀ s ∈ S, G.Adj v s := fun v hv s hs => by
        have hvC := (Finset.mem_sdiff.mp ((hcomps P2 hP2_in).1 hv)).1
        have h3 := (resid_degC_bounds hres hvC).2.2.1 (hP2_notA v hv); dsimp [degC] at h3
        have hsub : G.neighborFinset v ∩ C1 ⊆ (P2.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
          have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
          have hwC := (Finset.mem_inter.mp hw).2
          by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
              (hcomps P2 hP2_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hKe : (P2.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hP2_2]
        have heq : G.neighborFinset v ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hS2]; omega)
        exact (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp (heq ▸ hs)).1
      have hP3_hitS : ∀ v ∈ P3, ∃ s ∈ S, G.Adj v s := fun v hv => by
        have hvC := (Finset.mem_sdiff.mp ((hcomps P3 hP3_in).1 hv)).1
        have h3 := (resid_degC_bounds hres hvC).2.2.1 (hP3_notA v hv); dsimp [degC] at h3
        have hsub : G.neighborFinset v ∩ C1 ⊆ (P3.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
          have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
          have hwC := (Finset.mem_inter.mp hw).2
          by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
              (hcomps P3 hP3_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hKe : (P3.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hP3_3]
        obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
        exact ⟨s, (Finset.mem_inter.mp hs).2, (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1⟩
      have hs_P3_le1 : ∀ s ∈ S, (G.neighborFinset s ∩ P3).card ≤ 1 := fun s hs => by
        have hsC := hSsub hs
        have hle5 := (resid_degC_bounds hres hsC).2.1; dsimp [degC] at hle5
        have hdisj1 : Disjoint I P3 := hIP3_disj
        have hdisj2 : Disjoint P2 P3 := hdisj P2 hP2_in P3 hP3_in hP23
        have hdisj3 : Disjoint (I ∪ P2) P3 := Finset.disjoint_union_left.mpr ⟨hdisj1, hdisj2⟩
        have hsub : (I ∪ P2) ∪ (G.neighborFinset s ∩ P3) ⊆ G.neighborFinset s ∩ C1 := fun v hv => by
          rcases Finset.mem_union.mp hv with hv12 | hv3
          · rcases Finset.mem_union.mp hv12 with hvI | hvP2
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (hI_hitS v hvI s hs).symm,
                (Finset.mem_sdiff.mp ((hcomps _ (Finset.mem_filter.mp (Finset.mem_biUnion.mp hvI).choose_spec.1).1).1
                  (Finset.mem_biUnion.mp hvI).choose_spec.2)).1⟩
            · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (hP2_hitS v hvP2 s hs).symm,
                (Finset.mem_sdiff.mp ((hcomps P2 hP2_in).1 hvP2)).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv3).1,
              (Finset.mem_sdiff.mp ((hcomps P3 hP3_in).1 (Finset.mem_inter.mp hv3).2)).1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint (Disjoint.mono Subset.rfl Finset.inter_subset_right hdisj3),
            Finset.card_union_of_disjoint hIP2_disj, hI_card_eq, hI2, hP2_2] at hc
        omega
      obtain ⟨s0, s1, hs01, hSeq2⟩ := Finset.card_eq_two.mp hS2
      have hs0S : s0 ∈ S := by rw [hSeq2]; simp
      have hs1S : s1 ∈ S := by rw [hSeq2]; simp
      have hsubP3 : P3 ⊆ (G.neighborFinset s0 ∩ P3) ∪ (G.neighborFinset s1 ∩ P3) := fun v hv => by
        obtain ⟨s, hsS, hvs⟩ := hP3_hitS v hv
        rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
        rcases hsS with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hvs.symm, hv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hvs.symm, hv⟩)
      have hc := (Finset.card_le_card hsubP3).trans (Finset.card_union_le _ _)
      have h1 := hs_P3_le1 s0 hs0S; have h2 := hs_P3_le1 s1 hs1S
      omega
    rcases hK_case with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hboth K1 K2 hK1_M hK2_M hK12 h1 h2
    · exact hboth K2 K1 hK2_M hK1_M hK12.symm h1 h2
  · have hI1 : I_comps.card = 1 := by omega
    have hM3 : M_comps.card = 3 := by omega
    have hM_all2 : ∀ K ∈ M_comps, K.card = 2 := fun K hK => by
      by_contra hne2
      have hge3 : 3 ≤ K.card := by have := (Finset.mem_filter.mp hK).2; omega
      have hsum_er : 2 * (M_comps.erase K).card ≤ ∑ K' ∈ M_comps.erase K, K'.card := by
        calc 2 * (M_comps.erase K).card = ∑ _K' ∈ M_comps.erase K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ K' ∈ M_comps.erase K, K'.card := Finset.sum_le_sum fun K' hK' => (Finset.mem_filter.mp (Finset.mem_erase.mp hK').2).2
      have hsplit : ∑ K' ∈ M_comps, K'.card = K.card + ∑ K' ∈ M_comps.erase K, K'.card :=
        (Finset.add_sum_erase M_comps Finset.card hK).symm
      rw [Finset.card_erase_of_mem hK, hM3] at hsum_er; omega
    let P := M_comps.biUnion id
    have hP_card6 : P.card = 6 := by
      refine (Finset.card_biUnion (fun a ha b hb hab =>
        hdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)).trans ?_
      calc ∑ K ∈ M_comps, K.card = ∑ _K ∈ M_comps, 2 := Finset.sum_congr rfl fun K hK => hM_all2 K hK
        _ = 6 := by rw [Finset.sum_const, smul_eq_mul, hM3]
    have hP_subF : P ⊆ F := Finset.biUnion_subset.mpr fun K hK => (hcomps K (Finset.mem_filter.mp hK).1).1
    have hI_subF : I ⊆ F := Finset.biUnion_subset.mpr fun K hK => (hcomps K (Finset.mem_filter.mp hK).1).1
    have hIP_disj : Disjoint I P := (Finset.disjoint_biUnion_left _ _ _).mpr fun K1 h1 =>
      (Finset.disjoint_biUnion_right _ _ _).mpr fun K2 h2 =>
        hdisj K1 (Finset.mem_filter.mp h1).1 K2 (Finset.mem_filter.mp h2).1
          (fun h => Finset.disjoint_left.mp hIM_disj h1 (h ▸ h2))
    have hIP_eqF : I ∪ P = F := by
      dsimp [I, P, F]; rw [← hbiU]; ext v; simp only [Finset.mem_union, Finset.mem_biUnion, id_eq]
      constructor
      · rintro (⟨K, hK, hv⟩ | ⟨K, hK, hv⟩)
        · exact ⟨K, (Finset.mem_filter.mp hK).1, hv⟩
        · exact ⟨K, (Finset.mem_filter.mp hK).1, hv⟩
      · rintro ⟨K, hK, hv⟩
        rcases Finset.mem_union.mp (hIM_eq ▸ hK) with h1 | h2
        · exact Or.inl ⟨K, h1, hv⟩
        · exact Or.inr ⟨K, h2, hv⟩
    have hdegS_I : ∀ v ∈ I, 2 ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
      obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv
      have hK_in := (Finset.mem_filter.mp hK).1
      have hvC := (Finset.mem_sdiff.mp ((hcomps K hK_in).1 hvK)).1
      have h2 := (resid_degC_bounds hres hvC).1; dsimp [degC] at h2
      have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ S := fun w hw => by
        obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
        refine Finset.mem_inter.mpr ⟨hvw, ?_⟩
        by_contra hwS
        have hwK := (hcomps K hK_in).2.2.2.1 v hvK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) ((G.mem_neighborFinset v w).mp hvw)
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hK).2
        rw [hx] at hvK hwK
        exact (G.loopless.irrefl v) (((Finset.mem_singleton.mp hvK).trans (Finset.mem_singleton.mp hwK).symm) ▸
          (G.mem_neighborFinset v w).mp hvw)
      exact h2.trans (Finset.card_le_card hsub)
    have hdegS_P : ∀ v ∈ P, 2 - (if v ∈ A then 1 else 0) ≤ (G.neighborFinset v ∩ S).card := fun v hv => by
      obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv
      have hK_in := (Finset.mem_filter.mp hK).1
      have hvC := (Finset.mem_sdiff.mp ((hcomps K hK_in).1 hvK)).1
      have hbd := resid_degC_bounds hres hvC; dsimp [degC] at hbd
      have hsub : G.neighborFinset v ∩ C1 ⊆ (K.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
        have hwC := (Finset.mem_inter.mp hw).2
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
            (hcomps K hK_in).2.2.2.1 v hvK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hKe : (K.erase v).card = 1 := by
        have h' : (id K).card = 2 := hM_all2 K hK
        exact (Finset.card_erase_of_mem hvK).trans (by rw [h'])
      by_cases hvA : v ∈ A
      · rw [if_pos hvA]; have := hbd.1; omega
      · rw [if_neg hvA]; have := hbd.2.2.1 hvA; omega
    have hsum_ge13 : 13 ≤ ∑ s ∈ S, (G.neighborFinset s ∩ F).card := by
      rw [sum_inter_adj_eq S F, ← hIP_eqF, Finset.sum_union hIP_disj]
      have h1 : 2 ≤ ∑ v ∈ I, (G.neighborFinset v ∩ S).card := by
        calc 2 = ∑ _v ∈ I, 2 := by rw [Finset.sum_const, smul_eq_mul, hI_card_eq, hI1]
          _ ≤ ∑ v ∈ I, (G.neighborFinset v ∩ S).card := Finset.sum_le_sum hdegS_I
      have h2 := Finset.sum_le_sum hdegS_P
      have hPA_le1 : (P ∩ A).card ≤ 1 := by
        have hsub : I ∪ (P ∩ A) ⊆ A := Finset.union_subset hI_in_A Finset.inter_subset_right
        have hdisj_IA : Disjoint I (P ∩ A) := Disjoint.mono Subset.rfl Finset.inter_subset_left hIP_disj
        have hc := (Finset.card_le_card hsub).trans_eq hA2
        rw [Finset.card_union_of_disjoint hdisj_IA, hI_card_eq, hI1] at hc
        omega
      have hsumP : ∑ v ∈ P, (2 - if v ∈ A then 1 else 0) + ∑ v ∈ P, (if v ∈ A then 1 else 0) = 12 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ v ∈ P, ((2 - if v ∈ A then 1 else 0) + if v ∈ A then 1 else 0)
            = ∑ _v ∈ P, 2 := Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
          _ = 12 := by rw [Finset.sum_const, smul_eq_mul, hP_card6]
      have hPA_eq : ∑ v ∈ P, (if v ∈ A then 1 else 0) = (P ∩ A).card := by
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      omega
    have hsum_le10 : ∑ s ∈ S, (G.neighborFinset s ∩ F).card ≤ 10 := by
      calc ∑ s ∈ S, (G.neighborFinset s ∩ F).card
          ≤ ∑ s ∈ S, (G.neighborFinset s ∩ C1).card := Finset.sum_le_sum fun s _ =>
            Finset.card_le_card (Finset.inter_subset_inter Subset.rfl Finset.sdiff_subset)
        _ ≤ ∑ _s ∈ S, 5 := Finset.sum_le_sum fun s hs => by
            have := (resid_degC_bounds hres (hSsub hs)).2.1; dsimp [degC] at this; exact this
        _ = 10 := by rw [Finset.sum_const, smul_eq_mul, hS2]
    omega

private lemma h11k_k2_133 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hbiU : comps.biUnion id = C1 \ S)
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hc3 : comps.card = 3)
    (K0 K1 K2 : Finset V) (hK0_in : K0 ∈ comps) (hK1_in : K1 ∈ comps) (hK2_in : K2 ∈ comps)
    (h01 : K0 ≠ K1) (h02 : K0 ≠ K2) (h12 : K1 ≠ K2)
    (hK0_1 : K0.card = 1) (hK1_3 : K1.card = 3) (hK2_3 : K2.card = 3) :
    RuleB_loc G u C1 := by
  classical
  let A := G.neighborFinset u ∩ C1
  let F := C1 \ S
  have hF7 : F.card = 7 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS2]
  obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hK0_1
  have hw0K0 : w0 ∈ K0 := hw0_eq ▸ Finset.mem_singleton_self w0
  have hw0A : w0 ∈ A := k2_singleton_in_A hres hSsub hS2 comps hcomps K0 hK0_in hK0_1 w0 hw0K0
  have hw0F : w0 ∈ F := (hcomps K0 hK0_in).1 hw0K0
  have hw0C : w0 ∈ C1 := (Finset.mem_sdiff.mp hw0F).1
  have hw0_allS : ∀ s ∈ S, G.Adj w0 s := fun s hs => by
    have h2 := (resid_degC_bounds hres hw0C).1; dsimp [degC] at h2
    have hsub : G.neighborFinset w0 ∩ C1 ⊆ G.neighborFinset w0 ∩ S := fun w hw => by
      obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
      refine Finset.mem_inter.mpr ⟨hvw, ?_⟩
      by_contra hwS
      have hwK := (hcomps K0 hK0_in).2.2.2.1 w0 hw0K0 w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) ((G.mem_neighborFinset w0 w).mp hvw)
      rw [hw0_eq] at hwK
      exact (G.loopless.irrefl w0) ((Finset.mem_singleton.mp hwK).symm ▸ (G.mem_neighborFinset w0 w).mp hvw)
    have heq : G.neighborFinset w0 ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [hS2]; exact h2.trans (Finset.card_le_card hsub))
    exact (G.mem_neighborFinset w0 s).mp (Finset.mem_inter.mp (heq ▸ hs)).1
  obtain ⟨s0, s1, hs01, hSeq2⟩ := Finset.card_eq_two.mp hS2
  have hs0S : s0 ∈ S := by rw [hSeq2]; simp
  have hs1S : s1 ∈ S := by rw [hSeq2]; simp
  have hK12_hitS : ∀ K ∈ ({K1, K2} : Finset (Finset V)), ∀ v ∈ K, v ∉ A → G.Adj s0 v ∨ G.Adj s1 v := by
    intro K hK v hv hvA
    have hK_in : K ∈ comps := by simp only [Finset.mem_insert, Finset.mem_singleton] at hK; rcases hK with rfl | rfl <;> assumption
    have hK_3 : K.card = 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hK; rcases hK with rfl | rfl <;> assumption
    have hvC := (Finset.mem_sdiff.mp ((hcomps K hK_in).1 hv)).1
    have h3 := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at h3
    have hsub : G.neighborFinset v ∩ C1 ⊆ (K.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      have hwC := (Finset.mem_inter.mp hw).2
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
          (hcomps K hK_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKe : (K.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hK_3]
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
    have hsS := (Finset.mem_inter.mp hs).2
    have hvs := (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1
    rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
    rcases hsS with rfl | rfl
    · exact Or.inl hvs.symm
    · exact Or.inr hvs.symm
  have hcomps_eq : comps = {K0, K1, K2} := card3_of_distinct hc3 hK0_in hK1_in hK2_in h01 h02 h12
  have hrem_cov : (F \ {w0}) \ A ⊆ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
    have hvF := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
    have hvw0 := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
    have hvA := (Finset.mem_sdiff.mp hv).2
    have hv_bi : v ∈ comps.biUnion id := by rw [hbiU]; exact hvF
    obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv_bi
    rw [hcomps_eq] at hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl
    · rw [hw0_eq] at hvK; exact absurd (Finset.mem_singleton.mp hvK) hvw0
    · rcases hK12_hitS K (by simp) v hvK hvA with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr h0, (Finset.mem_sdiff.mp hvF).1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr h1, (Finset.mem_sdiff.mp hvF).1⟩)
    · rcases hK12_hitS K (by simp) v hvK hvA with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr h0, (Finset.mem_sdiff.mp hvF).1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr h1, (Finset.mem_sdiff.mp hvF).1⟩)
  have hsub_all : S ∪ ({w0} ∪ ((F \ {w0}) \ A)) ⊆
      (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w0 ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
    rcases Finset.mem_union.mp hv with hvS | hvF
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hw0_allS v hvS), hSsub hvS⟩))
    · rcases Finset.mem_union.mp hvF with hvw0 | hvrem
      · rw [Finset.mem_singleton.mp hvw0]
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 w0).mpr (hw0_allS s0 hs0S).symm, hw0C⟩))
      · rcases Finset.mem_union.mp (hrem_cov hvrem) with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
        · exact Finset.mem_union_right _ h1
  have hw0_not_rem : w0 ∉ (F \ {w0}) \ A := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 (Finset.mem_singleton_self w0)
  have hS_disj : Disjoint S ({w0} ∪ ((F \ {w0}) \ A)) := by
    rw [Finset.disjoint_left]; intro v hvS hvF
    rcases Finset.mem_union.mp hvF with h1 | h2
    · rw [Finset.mem_singleton.mp h1] at hvS; exact (Finset.mem_sdiff.mp hw0F).2 hvS
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).2 hvS
  have hrem_ge5 : 5 ≤ ((F \ {w0}) \ A).card := by
    have hF6 : (F \ {w0}).card = 6 := by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw0F), hF7, Finset.card_singleton]
    have hA_er : ((F \ {w0}) ∩ A).card ≤ 1 := by
      have hsub : {w0} ∪ ((F \ {w0}) ∩ A) ⊆ A := Finset.union_subset (Finset.singleton_subset_iff.mpr hw0A) Finset.inter_subset_right
      have hdisj' : Disjoint {w0} ((F \ {w0}) ∩ A) := Finset.disjoint_singleton_left.mpr fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2 (Finset.mem_singleton_self w0)
      have hc := (Finset.card_le_card hsub).trans_eq hA2
      rw [Finset.card_union_of_disjoint hdisj', Finset.card_singleton] at hc; omega
    have := Finset.card_sdiff_add_card_inter (F \ {w0}) A; omega
  exact ruleB_loc_of_sub (hSsub hs0S) hw0C (hSsub hs1S) (hw0_allS s0 hs0S).symm (hw0_allS s1 hs1S) hs01 _ hsub_all
    (by rw [if_pos (Or.inr (Or.inl ((G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1))),
          Finset.card_union_of_disjoint hS_disj, Finset.singleton_union,
          Finset.card_insert_of_notMem hw0_not_rem, hS2]; omega)

private lemma h11k_k2_223 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hc3 : comps.card = 3)
    (K1 K2 K3 : Finset V) (hK1_in : K1 ∈ comps) (hK2_in : K2 ∈ comps) (hK3_in : K3 ∈ comps)
    (h12 : K1 ≠ K2) (h13 : K1 ≠ K3) (h23 : K2 ≠ K3)
    (hK1_2 : K1.card = 2) (hK2_2 : K2.card = 2) (hK3_3 : K3.card = 3) :
    RuleB_loc G u C1 := by
  classical
  let A := G.neighborFinset u ∩ C1
  obtain ⟨s0, s1, hs01, hSeq2⟩ := Finset.card_eq_two.mp hS2
  have hs0S : s0 ∈ S := by rw [hSeq2]; simp
  have hs1S : s1 ∈ S := by rw [hSeq2]; simp
  have hP_degS : ∀ P ∈ ({K1, K2} : Finset (Finset V)), ∀ v ∈ P,
      v ∉ A → ∀ s ∈ S, G.Adj v s := fun P hP v hv hvA s hs => by
    have hP_in : P ∈ comps := by simp only [Finset.mem_insert, Finset.mem_singleton] at hP; rcases hP with rfl | rfl <;> assumption
    have hP_2 : P.card = 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hP; rcases hP with rfl | rfl <;> assumption
    have hvC := (Finset.mem_sdiff.mp ((hcomps P hP_in).1 hv)).1
    have h3 := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at h3
    have hsub : G.neighborFinset v ∩ C1 ⊆ (P.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      have hwC := (Finset.mem_inter.mp hw).2
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
          (hcomps P hP_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKe : (P.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hP_2]
    have heq : G.neighborFinset v ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS2]; omega)
    exact (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp (heq ▸ hs)).1
  have hP_hitS : ∀ P ∈ ({K1, K2} : Finset (Finset V)), ∀ v ∈ P, ∃ s ∈ S, G.Adj v s := fun P hP v hv => by
    have hP_in : P ∈ comps := by simp only [Finset.mem_insert, Finset.mem_singleton] at hP; rcases hP with rfl | rfl <;> assumption
    have hP_2 : P.card = 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hP; rcases hP with rfl | rfl <;> assumption
    have hvC := (Finset.mem_sdiff.mp ((hcomps P hP_in).1 hv)).1
    have h2 := (resid_degC_bounds hres hvC).1; dsimp [degC] at h2
    have hsub : G.neighborFinset v ∩ C1 ⊆ (P.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      have hwC := (Finset.mem_inter.mp hw).2
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
          (hcomps P hP_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKe : (P.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hP_2]
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
    exact ⟨s, (Finset.mem_inter.mp hs).2, (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1⟩
  have hK3_hitS : ∀ v ∈ K3, v ∉ A → ∃ s ∈ S, G.Adj v s := fun v hv hvA => by
    have hvC := (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 hv)).1
    have h3 := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at h3
    have hsub : G.neighborFinset v ∩ C1 ⊆ (K3.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      have hwC := (Finset.mem_inter.mp hw).2
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
          (hcomps K3 hK3_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKe : (K3.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hK3_3]
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
    exact ⟨s, (Finset.mem_inter.mp hs).2, (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1⟩
  have hK12_disj : Disjoint K1 K2 := hdisj K1 hK1_in K2 hK2_in h12
  have hK13_disj : Disjoint K1 K3 := hdisj K1 hK1_in K3 hK3_in h13
  have hK23_disj : Disjoint K2 K3 := hdisj K2 hK2_in K3 hK3_in h23
  have hS_disj_123 : Disjoint S (K1 ∪ K2 ∪ K3) := by
    rw [Finset.disjoint_left]; intro s hsS hF
    rcases Finset.mem_union.mp hF with h12' | h3'
    · rcases Finset.mem_union.mp h12' with h1' | h2'
      · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 h1')).2 hsS
      · exact (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 h2')).2 hsS
    · exact (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 h3')).2 hsS
  have hK123_card : (K1 ∪ K2 ∪ K3).card = 7 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hK13_disj, hK23_disj⟩),
        Finset.card_union_of_disjoint hK12_disj, hK1_2, hK2_2, hK3_3]
  have hP_partner : ∀ P ∈ ({K1, K2} : Finset (Finset V)), ∀ v ∈ P, ∃ v' ∈ P, v ≠ v' ∧ G.Adj v v' := by
    intro P hP v hv
    have hP_in : P ∈ comps := by simp only [Finset.mem_insert, Finset.mem_singleton] at hP; rcases hP with rfl | rfl <;> assumption
    have hP_2 : P.card = 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hP; rcases hP with rfl | rfl <;> assumption
    obtain ⟨v', hv', hvv'⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) v
    have hv'C : G.Adj v v' := by
      obtain ⟨w, hwP, hvw⟩ := conn_ge2_exists_adj (hcomps P hP_in).2.2.1 hv hv' hvv'.symm
      have hP_eq : P = {v, v'} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hv'⟩)
        (by rw [Finset.card_pair hvv'.symm, hP_2])).symm
      rw [hP_eq] at hwP; simp only [Finset.mem_insert, Finset.mem_singleton] at hwP
      rcases hwP with rfl | rfl
      · exact absurd hvw (G.loopless.irrefl _)
      · exact hvw
    exact ⟨v', hv', hvv'.symm, hv'C⟩
  by_cases hK3_noA : ¬ ∃ a ∈ K3, a ∈ A
  · push Not at hK3_noA
    have hex_x : ∃ P ∈ ({K1, K2} : Finset (Finset V)), ∃ x ∈ P, x ∉ A := by
      by_contra hno; push Not at hno
      have hsub : K1 ∪ K2 ⊆ A := fun v hv => by
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact hno K1 (by simp) v hv1
        · exact hno K2 (by simp) v hv2
      have hc := (Finset.card_le_card hsub).trans_eq hA2
      rw [Finset.card_union_of_disjoint hK12_disj, hK1_2, hK2_2] at hc; omega
    obtain ⟨P, hP, x, hxP, hxA⟩ := hex_x
    have hP_in : P ∈ comps := by simp only [Finset.mem_insert, Finset.mem_singleton] at hP; rcases hP with rfl | rfl <;> assumption
    have hxC := (Finset.mem_sdiff.mp ((hcomps P hP_in).1 hxP)).1
    obtain ⟨x', hx'P, hxx', hxx'_adj⟩ := hP_partner P hP x hxP
    have hsub9 : S ∪ (K1 ∪ K2 ∪ K3) ⊆
        (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
      rcases Finset.mem_union.mp hv with hvS | hvF
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr (hP_degS P hP x hxP hxA v hvS), hSsub hvS⟩))
      · by_cases hvx' : v = x'
        · rw [hvx']
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x x').mpr hxx'_adj, (Finset.mem_sdiff.mp ((hcomps P hP_in).1 hx'P)).1⟩))
        · have hv_hitS : ∃ s ∈ S, G.Adj v s := by
            rcases Finset.mem_union.mp hvF with hv12 | hv3
            · rcases Finset.mem_union.mp hv12 with hv1 | hv2
              · exact hP_hitS K1 (by simp) v hv1
              · exact hP_hitS K2 (by simp) v hv2
            · exact hK3_hitS v hv3 (hK3_noA v hv3)
          obtain ⟨s, hsS, hvs⟩ := hv_hitS
          have hvC : v ∈ C1 := by
            rcases Finset.mem_union.mp hvF with hv12 | hv3
            · rcases Finset.mem_union.mp hv12 with hv1 | hv2
              · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hv1)).1
              · exact (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv2)).1
            · exact (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 hv3)).1
          rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
          rcases hsS with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hvs.symm, hvC⟩))
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hvs.symm, hvC⟩)
    exact ruleB_loc_of_sub (hSsub hs0S) hxC (hSsub hs1S) (hP_degS P hP x hxP hxA s0 hs0S).symm
      (hP_degS P hP x hxP hxA s1 hs1S) hs01 _ hsub9
      (by rw [Finset.card_union_of_disjoint hS_disj_123, hS2, hK123_card]; omega)
  · push Not at hK3_noA
    obtain ⟨a3, ha3K, ha3A⟩ := hK3_noA
    have hK3_er2 : (K3.erase a3).card = 2 := by rw [Finset.card_erase_of_mem ha3K, hK3_3]
    obtain ⟨z0, z1, hz01, hK3_er_eq⟩ := Finset.card_eq_two.mp hK3_er2
    have hz0K : z0 ∈ K3 := (Finset.mem_erase.mp (hK3_er_eq ▸ Finset.mem_insert_self z0 _)).2
    have hz1K : z1 ∈ K3 := (Finset.mem_erase.mp (hK3_er_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z1))).2
    have hz0a : z0 ≠ a3 := (Finset.mem_erase.mp (hK3_er_eq ▸ Finset.mem_insert_self z0 _)).1
    have hz1a : z1 ≠ a3 := (Finset.mem_erase.mp (hK3_er_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z1))).1
    have hK3_eq3 : K3 = {a3, z0, z1} := card3_of_distinct hK3_3 ha3K hz0K hz1K hz0a.symm hz1a.symm hz01
    have hA12_le1 : ((K1 ∪ K2) ∩ A).card ≤ 1 := by
      have hsub : insert a3 ((K1 ∪ K2) ∩ A) ⊆ A := Finset.insert_subset_iff.mpr ⟨ha3A, Finset.inter_subset_right⟩
      have ha3_not : a3 ∉ (K1 ∪ K2) ∩ A := fun h =>
        Finset.disjoint_right.mp (Finset.disjoint_union_left.mpr ⟨hK13_disj, hK23_disj⟩) ha3K (Finset.mem_inter.mp h).1
      have hc := (Finset.card_le_card hsub).trans_eq hA2
      rw [Finset.card_insert_of_notMem ha3_not] at hc; omega
    have hex_P_good : ∃ P ∈ ({K1, K2} : Finset (Finset V)), ∃ x ∈ P, ∃ x' ∈ P,
        x ≠ x' ∧ G.Adj x x' ∧ x ∉ A ∧ ∀ v ∈ K1 ∪ K2, v ≠ x' → v ∉ A := by
      by_cases hA12 : ∃ a ∈ K1 ∪ K2, a ∈ A
      · obtain ⟨a, ha12, haA⟩ := hA12
        have hother : ∀ v ∈ K1 ∪ K2, v ≠ a → v ∉ A := fun v hv hva hvA => by
          have hsub : {a, v} ⊆ (K1 ∪ K2) ∩ A := Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨ha12, haA⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv, hvA⟩)⟩
          have hc := (Finset.card_le_card hsub).trans hA12_le1
          rw [Finset.card_pair hva.symm] at hc; omega
        rcases Finset.mem_union.mp ha12 with haK1 | haK2
        · obtain ⟨x, hxK, hax, hadj⟩ := hP_partner K1 (by simp) a haK1
          exact ⟨K1, by simp, x, hxK, a, haK1, hax.symm, hadj.symm, hother x (Finset.mem_union_left _ hxK) hax.symm, hother⟩
        · obtain ⟨x, hxK, hax, hadj⟩ := hP_partner K2 (by simp) a haK2
          exact ⟨K2, by simp, x, hxK, a, haK2, hax.symm, hadj.symm, hother x (Finset.mem_union_right _ hxK) hax.symm, hother⟩
      · push Not at hA12
        obtain ⟨x', hx'K1⟩ := Finset.card_pos.mp (by omega : 0 < K1.card)
        obtain ⟨x, hxK1, hxx', hadj⟩ := hP_partner K1 (by simp) x' hx'K1
        exact ⟨K1, by simp, x, hxK1, x', hx'K1, hxx'.symm, hadj.symm,
          hA12 x (Finset.mem_union_left _ hxK1), fun v hv _ => hA12 v hv⟩
    obtain ⟨P, hP, x, hxP, x', hx'P, hxx', hxx'_adj, hx_notA, h12_notA⟩ := hex_P_good
    have hP_in : P ∈ comps := by simp only [Finset.mem_insert, Finset.mem_singleton] at hP; rcases hP with rfl | rfl <;> assumption
    have hxC := (Finset.mem_sdiff.mp ((hcomps P hP_in).1 hxP)).1
    have hx'C := (Finset.mem_sdiff.mp ((hcomps P hP_in).1 hx'P)).1
    have hx_allS := hP_degS P hP x hxP hx_notA
    have h12_allS : ∀ v ∈ K1 ∪ K2, v ≠ x' → ∀ s ∈ S, G.Adj v s := fun v hv hvx' s hs => by
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact hP_degS K1 (by simp) v hv1 (h12_notA v hv hvx') s hs
      · exact hP_degS K2 (by simp) v hv2 (h12_notA v hv hvx') s hs
    have hwin_s_K3_A : ∀ s ∈ S, G.Adj s a3 → RuleB_loc G u C1 := fun s hsS hsa3 => by
      have hsC := hSsub hsS
      have ha3C := (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 ha3K)).1
      have hxs : G.Adj x s := hx_allS s hsS
      have hxa3 : x ≠ a3 := fun h => by
        have hx12 : x ∈ K1 ∪ K2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl
          · exact Finset.mem_union_left _ hxP
          · exact Finset.mem_union_right _ hxP
        exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨hK13_disj, hK23_disj⟩) hx12 (h ▸ ha3K)
      obtain ⟨c1, hc1K, ha3c1⟩ := conn_ge2_exists_adj (hcomps K3 hK3_in).2.2.1 ha3K hz0K hz0a.symm
      have hc1C := (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 hc1K)).1
      have hdisj_T : Disjoint S ((K1 ∪ K2) ∪ {a3, c1}) := by
        rw [Finset.disjoint_left]; intro v hvS hvF
        rcases Finset.mem_union.mp hvF with hv12 | hvc
        · rcases Finset.mem_union.mp hv12 with hv1 | hv2
          · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hv1)).2 hvS
          · exact (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv2)).2 hvS
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hvc
          rcases hvc with rfl | rfl
          · exact (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 ha3K)).2 hvS
          · exact (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 hc1K)).2 hvS
      have hdisj_12 : Disjoint (K1 ∪ K2) {a3, c1} := by
        rw [Finset.disjoint_left]; intro v hv12 hvc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvc
        rcases hvc with rfl | rfl
        · exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨hK13_disj, hK23_disj⟩) hv12 ha3K
        · exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨hK13_disj, hK23_disj⟩) hv12 hc1K
      have ha3c1_ne : a3 ≠ c1 := ha3c1.ne
      have hsub8 : S ∪ ((K1 ∪ K2) ∪ {a3, c1}) ⊆
          (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset s ∩ C1) ∪ (G.neighborFinset a3 ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hvS | hvF
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr (hx_allS v hvS), hSsub hvS⟩))
        · rcases Finset.mem_union.mp hvF with hv12 | hvc
          · by_cases hvx' : v = x'
            · rw [hvx']
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x x').mpr hxx'_adj, hx'C⟩))
            · have hvC : v ∈ C1 := by
                rcases Finset.mem_union.mp hv12 with hv1 | hv2
                · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hv1)).1
                · exact (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv2)).1
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (h12_allS v hv12 hvx' s hsS).symm, hvC⟩))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hvc
            rcases hvc with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hsa3, ha3C⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a3 v).mpr ha3c1, hc1C⟩)
      exact ruleB_loc_of_sub hxC hsC ha3C hxs hsa3 hxa3 _ hsub8
        (by rw [if_pos (Or.inr (Or.inr ((G.mem_neighborFinset u a3).mp (Finset.mem_inter.mp ha3A).1))),
              Finset.card_union_of_disjoint hdisj_T, Finset.card_union_of_disjoint hdisj_12,
              Finset.card_union_of_disjoint hK12_disj, Finset.card_pair ha3c1_ne, hS2, hK1_2, hK2_2])
    have hwin_s_K3_full : ∀ s ∈ S, ∀ c ∈ K3, G.Adj s c →
        (∀ w ∈ K3, w ≠ c → G.Adj c w) → RuleB_loc G u C1 := fun s hsS c hcK hsc hcall => by
      have hsC := hSsub hsS
      have hcC := (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 hcK)).1
      have hxs : G.Adj x s := hx_allS s hsS
      have hxc : x ≠ c := fun h => by
        have hx12 : x ∈ K1 ∪ K2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl
          · exact Finset.mem_union_left _ hxP
          · exact Finset.mem_union_right _ hxP
        exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr ⟨hK13_disj, hK23_disj⟩) hx12 (h ▸ hcK)
      have hsub9 : S ∪ (K1 ∪ K2 ∪ K3) ⊆
          (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset s ∩ C1) ∪ (G.neighborFinset c ∩ C1) := fun v hv => by
        rcases Finset.mem_union.mp hv with hvS | hvF
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr (hx_allS v hvS), hSsub hvS⟩))
        · rcases Finset.mem_union.mp hvF with hv12 | hv3
          · by_cases hvx' : v = x'
            · rw [hvx']
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x x').mpr hxx'_adj, hx'C⟩))
            · have hvC : v ∈ C1 := by
                rcases Finset.mem_union.mp hv12 with hv1 | hv2
                · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hv1)).1
                · exact (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv2)).1
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (h12_allS v hv12 hvx' s hsS).symm, hvC⟩))
          · have hvC := (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 hv3)).1
            by_cases hvc : v = c
            · rw [hvc]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s c).mpr hsc, hcC⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c v).mpr (hcall v hv3 hvc), hvC⟩)
      exact ruleB_loc_of_sub hxC hsC hcC hxs hsc hxc _ hsub9
        (by rw [Finset.card_union_of_disjoint hS_disj_123, hS2, hK123_card]; omega)
    by_cases ha3_hitS : ∃ s ∈ S, G.Adj s a3
    · obtain ⟨s, hsS, hsa3⟩ := ha3_hitS
      exact hwin_s_K3_A s hsS hsa3
    · push Not at ha3_hitS
      have ha3_both : G.Adj a3 z0 ∧ G.Adj a3 z1 := by
        have ha3C := (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 ha3K)).1
        have h2 := (resid_degC_bounds hres ha3C).1; dsimp [degC] at h2
        have hsub : G.neighborFinset a3 ∩ C1 ⊆ {z0, z1} := fun w hw => by
          have haw := (G.mem_neighborFinset a3 w).mp (Finset.mem_inter.mp hw).1
          have hwC := (Finset.mem_inter.mp hw).2
          by_cases hwS : w ∈ S
          · exact absurd haw.symm (ha3_hitS w hwS)
          · have hwK := (hcomps K3 hK3_in).2.2.2.1 a3 ha3K w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) haw
            rw [hK3_eq3] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl
            · exact absurd haw (G.loopless.irrefl _)
            · simp
            · simp
        have heq : G.neighborFinset a3 ∩ C1 = {z0, z1} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hz01]; exact h2)
        exact ⟨(G.mem_neighborFinset a3 z0).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self z0 _)).1,
          (G.mem_neighborFinset a3 z1).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z1))).1⟩
      have hwin_z_leaf : ∀ q : V, q ∈ K3 → q ≠ a3 → q ∉ A →
          (∀ s ∈ S, G.Adj q s) → RuleB_loc G u C1 := fun q hqK hqa hqA hq_allS => by
        have hqC := (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 hqK)).1
        have ha3C := (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 ha3K)).1
        have hqa3 : G.Adj q a3 := by
          rw [hK3_eq3] at hqK; simp only [Finset.mem_insert, Finset.mem_singleton] at hqK
          rcases hqK with rfl | rfl | rfl
          · exact absurd rfl hqa
          · exact ha3_both.1.symm
          · exact ha3_both.2.symm
        let q_other := if q = z0 then z1 else z0
        have hq_other_K : q_other ∈ K3 := by dsimp [q_other]; split_ifs <;> assumption
        have hq_other_a : q_other ≠ a3 := by dsimp [q_other]; split_ifs <;> assumption
        have hq_other_ne : q_other ≠ q := by
          dsimp [q_other]; split_ifs with h
          · rw [h]; exact hz01.symm
          · exact fun h' => h h'.symm
        have ha3_q_other : G.Adj a3 q_other := by dsimp [q_other]; split_ifs <;> [exact ha3_both.2; exact ha3_both.1]
        have hK3_eq' : K3 = {a3, q, q_other} := card3_of_distinct hK3_3 ha3K hqK hq_other_K hqa.symm hq_other_a.symm hq_other_ne.symm
        have hsub8 : S ∪ (((K1 ∪ K2).erase x') ∪ K3) ⊆
            (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset q ∩ C1) ∪ (G.neighborFinset a3 ∩ C1) := fun v hv => by
          rcases Finset.mem_union.mp hv with hvS | hvF
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q v).mpr (hq_allS v hvS), hSsub hvS⟩))
          · rcases Finset.mem_union.mp hvF with hv12 | hv3
            · have hv_in := (Finset.mem_erase.mp hv12).2
              have hv_ne := (Finset.mem_erase.mp hv12).1
              have hvC : v ∈ C1 := by
                rcases Finset.mem_union.mp hv_in with hv1 | hv2
                · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hv1)).1
                · exact (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv2)).1
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (h12_allS v hv_in hv_ne s0 hs0S).symm, hvC⟩))
            · rw [hK3_eq'] at hv3; simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
              rcases hv3 with h1 | h1 | h1
              · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q a3).mpr hqa3, ha3C⟩))
              · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 q).mpr (hq_allS s0 hs0S).symm, hqC⟩))
              · rw [h1]; exact Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a3 q_other).mpr ha3_q_other,
                    (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 hq_other_K)).1⟩)
        have hdisj1 : Disjoint S (((K1 ∪ K2).erase x') ∪ K3) :=
          Disjoint.mono Subset.rfl (Finset.union_subset ((Finset.erase_subset _ _).trans Finset.subset_union_left)
            Finset.subset_union_right) hS_disj_123
        have hdisj2 : Disjoint ((K1 ∪ K2).erase x') K3 :=
          Disjoint.mono (Finset.erase_subset _ _) Subset.rfl (Finset.disjoint_union_left.mpr ⟨hK13_disj, hK23_disj⟩)
        have hx'_in12 : x' ∈ K1 ∪ K2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl
          · exact Finset.mem_union_left _ hx'P
          · exact Finset.mem_union_right _ hx'P
        have h12_er3 : ((K1 ∪ K2).erase x').card = 3 := by
          rw [Finset.card_erase_of_mem hx'_in12, Finset.card_union_of_disjoint hK12_disj, hK1_2, hK2_2]
        have hs0q_ne : s0 ≠ a3 := fun h => (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 ha3K)).2 (h ▸ hs0S)
        exact ruleB_loc_of_sub (hSsub hs0S) hqC ha3C (hq_allS s0 hs0S).symm hqa3 hs0q_ne _ hsub8
          (by rw [if_pos (Or.inr (Or.inr ((G.mem_neighborFinset u a3).mp (Finset.mem_inter.mp ha3A).1))),
                Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, hS2, h12_er3, hK3_3])
      have hleaf_allS : ∀ q1 q2 : V, q1 ∈ K3 → q2 ∈ K3 → q1 ≠ a3 → q2 ≠ a3 → q1 ≠ q2 →
          ¬ G.Adj q1 q2 → q1 ∉ A → ∀ s ∈ S, G.Adj q1 s := fun q1 q2 hq1K hq2K hq1a hq2a hq12 hno q1A s hs => by
        have hq1C := (Finset.mem_sdiff.mp ((hcomps K3 hK3_in).1 hq1K)).1
        have h3 := (resid_degC_bounds hres hq1C).2.2.1 q1A; dsimp [degC] at h3
        have hK3_eq' : K3 = {a3, q1, q2} := card3_of_distinct hK3_3 ha3K hq1K hq2K hq1a.symm hq2a.symm hq12
        have hsub : G.neighborFinset q1 ∩ C1 ⊆ {a3} ∪ (G.neighborFinset q1 ∩ S) := fun w hw => by
          have hqw := (G.mem_neighborFinset q1 w).mp (Finset.mem_inter.mp hw).1
          have hwC := (Finset.mem_inter.mp hw).2
          by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
          · have hwK := (hcomps K3 hK3_in).2.2.2.1 q1 hq1K w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hqw
            rw [hK3_eq'] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl | rfl
            · simp
            · exact absurd hqw (G.loopless.irrefl _)
            · exact absurd hqw hno
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [Finset.card_singleton] at hc
        have heq : G.neighborFinset q1 ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS2]; omega)
        exact (G.mem_neighborFinset q1 s).mp (Finset.mem_inter.mp (heq ▸ hs)).1
      by_cases hz01_adj : G.Adj z0 z1
      · have hz0_all : ∀ w ∈ K3, w ≠ z0 → G.Adj z0 w := fun w hw hw0 => by
          rw [hK3_eq3] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ha3_both.1.symm
          · exact absurd rfl hw0
          · exact hz01_adj
        have hz1_all : ∀ w ∈ K3, w ≠ z1 → G.Adj z1 w := fun w hw hw1 => by
          rw [hK3_eq3] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ha3_both.2.symm
          · exact hz01_adj.symm
          · exact absurd rfl hw1
        by_cases hz0A : z0 ∈ A
        · have hz1_notA : z1 ∉ A := fun hz1A => by
            have hsub : {a3, z0, z1} ⊆ A := fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption
            have h3c : ({a3, z0, z1} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hz0a.symm, hz1a.symm]), Finset.card_pair hz01]
            have hc := (Finset.card_le_card hsub).trans_eq hA2; omega
          obtain ⟨s, hsS, hsz1⟩ := hK3_hitS z1 hz1K hz1_notA
          exact hwin_s_K3_full s hsS z1 hz1K hsz1.symm hz1_all
        · obtain ⟨s, hsS, hsz0⟩ := hK3_hitS z0 hz0K hz0A
          exact hwin_s_K3_full s hsS z0 hz0K hsz0.symm hz0_all
      · by_cases hz0A : z0 ∈ A
        · have hz1_notA : z1 ∉ A := fun hz1A => by
            have hsub : {a3, z0, z1} ⊆ A := fun w hw => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption
            have h3c : ({a3, z0, z1} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hz0a.symm, hz1a.symm]), Finset.card_pair hz01]
            have hc := (Finset.card_le_card hsub).trans_eq hA2; omega
          exact hwin_z_leaf z1 hz1K hz1a hz1_notA (hleaf_allS z1 z0 hz1K hz0K hz1a hz0a hz01.symm (fun h => hz01_adj h.symm) hz1_notA)
        · exact hwin_z_leaf z0 hz0K hz0a hz0A (hleaf_allS z0 z1 hz0K hz1K hz0a hz1a hz01 hz01_adj hz0A)

private lemma h11k_k2_124 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hc3 : comps.card = 3)
    (K0 K2 K4 : Finset V) (hK0_in : K0 ∈ comps) (hK2_in : K2 ∈ comps) (hK4_in : K4 ∈ comps)
    (h02 : K0 ≠ K2) (h04 : K0 ≠ K4) (h24 : K2 ≠ K4)
    (hK0_1 : K0.card = 1) (hK2_2 : K2.card = 2) (hK4_4 : K4.card = 4) :
    RuleB_loc G u C1 := by
  classical
  let A := G.neighborFinset u ∩ C1
  obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hK0_1
  have hw0K0 : w0 ∈ K0 := hw0_eq ▸ Finset.mem_singleton_self w0
  have hw0A : w0 ∈ A := k2_singleton_in_A hres hSsub hS2 comps hcomps K0 hK0_in hK0_1 w0 hw0K0
  have hw0F : w0 ∈ C1 \ S := (hcomps K0 hK0_in).1 hw0K0
  have hw0C : w0 ∈ C1 := (Finset.mem_sdiff.mp hw0F).1
  have hw0_allS : ∀ s ∈ S, G.Adj w0 s := fun s hs => by
    have h2 := (resid_degC_bounds hres hw0C).1; dsimp [degC] at h2
    have hsub : G.neighborFinset w0 ∩ C1 ⊆ G.neighborFinset w0 ∩ S := fun w hw => by
      obtain ⟨hvw, hwC⟩ := Finset.mem_inter.mp hw
      refine Finset.mem_inter.mpr ⟨hvw, ?_⟩
      by_contra hwS
      have hwK := (hcomps K0 hK0_in).2.2.2.1 w0 hw0K0 w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) ((G.mem_neighborFinset w0 w).mp hvw)
      rw [hw0_eq] at hwK
      exact (G.loopless.irrefl w0) ((Finset.mem_singleton.mp hwK).symm ▸ (G.mem_neighborFinset w0 w).mp hvw)
    have heq : G.neighborFinset w0 ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [hS2]; exact h2.trans (Finset.card_le_card hsub))
    exact (G.mem_neighborFinset w0 s).mp (Finset.mem_inter.mp (heq ▸ hs)).1
  obtain ⟨s0, s1, hs01, hSeq2⟩ := Finset.card_eq_two.mp hS2
  have hs0S : s0 ∈ S := by rw [hSeq2]; simp
  have hs1S : s1 ∈ S := by rw [hSeq2]; simp
  have hK2_hitS : ∀ v ∈ K2, ∃ s ∈ S, G.Adj v s := fun v hv => by
    have hvC := (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv)).1
    have h2 := (resid_degC_bounds hres hvC).1; dsimp [degC] at h2
    have hsub : G.neighborFinset v ∩ C1 ⊆ (K2.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      have hwC := (Finset.mem_inter.mp hw).2
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
          (hcomps K2 hK2_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKe : (K2.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hK2_2]
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
    exact ⟨s, (Finset.mem_inter.mp hs).2, (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1⟩
  have hK2_notA_allS : ∀ v ∈ K2, v ∉ A → ∀ s ∈ S, G.Adj v s := fun v hv hvA s hs => by
    have hvC := (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv)).1
    have h3 := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at h3
    have hsub : G.neighborFinset v ∩ C1 ⊆ (K2.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
      have hwC := (Finset.mem_inter.mp hw).2
      by_cases hwS : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
          (hcomps K2 hK2_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hKe : (K2.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hK2_2]
    have heq : G.neighborFinset v ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS2]; omega)
    exact (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp (heq ▸ hs)).1
  let B4 := K4.filter (fun v => G.Adj s0 v ∨ G.Adj s1 v)
  have hB4_sub : B4 ⊆ K4 := Finset.filter_subset _ _
  have hB4_ne : B4.Nonempty := by
    obtain ⟨s, hsS, y, hyK, hsy⟩ := (hcomps K4 hK4_in).2.2.2.2
    refine ⟨y, Finset.mem_filter.mpr ⟨hyK, ?_⟩⟩
    rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
    rcases hsS with rfl | rfl
    · exact Or.inl hsy
    · exact Or.inr hsy
  have h02_disj : Disjoint K0 K2 := hdisj K0 hK0_in K2 hK2_in h02
  have h04_disj : Disjoint K0 K4 := hdisj K0 hK0_in K4 hK4_in h04
  have h24_disj : Disjoint K2 K4 := hdisj K2 hK2_in K4 hK4_in h24
  by_cases hB4_ge3 : 3 ≤ B4.card
  · have hdisj1 : Disjoint S (K0 ∪ K2 ∪ B4) := by
      rw [Finset.disjoint_left]; intro v hvS hvF
      rcases Finset.mem_union.mp hvF with hv02 | hvB
      · rcases Finset.mem_union.mp hv02 with hv0 | hv2
        · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).2 hvS
        · exact (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv2)).2 hvS
      · exact (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 (hB4_sub hvB))).2 hvS
    have hdisj2 : Disjoint (K0 ∪ K2) B4 := Disjoint.mono Subset.rfl hB4_sub (Finset.disjoint_union_left.mpr ⟨h04_disj, h24_disj⟩)
    have hsub8 : S ∪ (K0 ∪ K2 ∪ B4) ⊆
        (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset w0 ∩ C1) ∪ (G.neighborFinset s1 ∩ C1) := fun v hv => by
      rcases Finset.mem_union.mp hv with hvS | hvF
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hw0_allS v hvS), hSsub hvS⟩))
      · rcases Finset.mem_union.mp hvF with hv02 | hvB
        · rcases Finset.mem_union.mp hv02 with hv0 | hv2
          · rw [hw0_eq] at hv0; rw [Finset.mem_singleton.mp hv0]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 w0).mpr (hw0_allS s0 hs0S).symm, hw0C⟩))
          · obtain ⟨s, hsS, hvs⟩ := hK2_hitS v hv2
            have hvC := (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv2)).1
            rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
            rcases hsS with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hvs.symm, hvC⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hvs.symm, hvC⟩)
        · have hvK := (Finset.mem_filter.mp hvB).1
          have hvC := (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hvK)).1
          rcases (Finset.mem_filter.mp hvB).2 with h0 | h1
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr h0, hvC⟩))
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr h1, hvC⟩)
    exact ruleB_loc_of_sub (hSsub hs0S) hw0C (hSsub hs1S) (hw0_allS s0 hs0S).symm (hw0_allS s1 hs1S) hs01 _ hsub8
      (by rw [if_pos (Or.inr (Or.inl ((G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1))),
            Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
            Finset.card_union_of_disjoint h02_disj, hS2, hK0_1, hK2_2]; omega)
  · have hB4_le2 : B4.card ≤ 2 := by omega
    have hK4_notB : ∀ v ∈ K4 \ B4, (if v ∈ A then 2 else 3) ≤ (G.neighborFinset v ∩ K4).card := fun v hv => by
      have hvK := (Finset.mem_sdiff.mp hv).1
      have hvB := (Finset.mem_sdiff.mp hv).2
      have hvC := (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hvK)).1
      have hv_noS : ¬ G.Adj s0 v ∧ ¬ G.Adj s1 v := by
        have h' : ¬ (v ∈ K4 ∧ (G.Adj s0 v ∨ G.Adj s1 v)) := fun h => hvB (Finset.mem_filter.mpr h)
        tauto
      have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ K4 := fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
        have hwC := (Finset.mem_inter.mp hw).2
        refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, ?_⟩
        by_cases hwS : w ∈ S
        · rw [hSeq2] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl
          · exact absurd hvw.symm hv_noS.1
          · exact absurd hvw.symm hv_noS.2
        · exact (hcomps K4 hK4_in).2.2.2.1 v hvK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw
      have hc := Finset.card_le_card hsub
      have hbd := resid_degC_bounds hres hvC; dsimp [degC] at hbd
      by_cases hvA : v ∈ A
      · rw [if_pos hvA]; have := hbd.1; omega
      · rw [if_neg hvA]; have := hbd.2.2.1 hvA; omega
    have hK2_A_or : (∀ v ∈ K2, v ∉ A) ∨ (∃ a2 ∈ K2, a2 ∈ A) := by
      by_cases h : ∃ a2 ∈ K2, a2 ∈ A
      · exact Or.inr h
      · push Not at h; exact Or.inl h
    rcases hK2_A_or with hK2_noA | ⟨a2, ha2K, ha2A⟩
    · have hK2_allS : ∀ v ∈ K2, ∀ s ∈ S, G.Adj v s := fun v hv => hK2_notA_allS v hv (hK2_noA v hv)
      have hwin_s_y : ∀ s ∈ S, ∀ y ∈ K4, G.Adj s y →
          2 ≤ (G.neighborFinset y ∩ K4).card → RuleB_loc G u C1 := fun s hsS y hyK hsy hy2 => by
        have hsC := hSsub hsS
        have hyC := (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hyK)).1
        have hws : G.Adj w0 s := hw0_allS s hsS
        have hwy : w0 ≠ y := fun h => Finset.disjoint_left.mp h04_disj hw0K0 (h ▸ hyK)
        have hsub8 : S ∪ K0 ∪ K2 ∪ ({y} ∪ (G.neighborFinset y ∩ K4)) ⊆
            (G.neighborFinset w0 ∩ C1) ∪ (G.neighborFinset s ∩ C1) ∪ (G.neighborFinset y ∩ C1) := fun v hv => by
          rcases Finset.mem_union.mp hv with hv02S | hvy
          · rcases Finset.mem_union.mp hv02S with hv0S | hv2
            · rcases Finset.mem_union.mp hv0S with hvS | hv0
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hw0_allS v hvS), hSsub hvS⟩))
              · rw [hw0_eq] at hv0; rw [Finset.mem_singleton.mp hv0]
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w0).mpr hws.symm, hw0C⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (hK2_allS v hv2 s hsS).symm,
                  (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv2)).1⟩))
          · rcases Finset.mem_union.mp hvy with hvy' | hvN
            · rw [Finset.mem_singleton.mp hvy']
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y).mpr hsy, hyC⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvN).1,
                (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 (Finset.mem_inter.mp hvN).2)).1⟩)
        have hy_notN : y ∉ G.neighborFinset y ∩ K4 := fun h =>
          (G.loopless.irrefl y) ((G.mem_neighborFinset y y).mp (Finset.mem_inter.mp h).1)
        have hdisj_yK : Disjoint (S ∪ K0 ∪ K2) ({y} ∪ (G.neighborFinset y ∩ K4)) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          have hvK4 : v ∈ K4 := by
            rcases Finset.mem_union.mp hv2 with h1 | h2
            · rw [Finset.mem_singleton.mp h1]; exact hyK
            · exact (Finset.mem_inter.mp h2).2
          rcases Finset.mem_union.mp hv1 with hv0S | hv2'
          · rcases Finset.mem_union.mp hv0S with hvS | hv0
            · exact (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hvK4)).2 hvS
            · exact Finset.disjoint_left.mp h04_disj hv0 hvK4
          · exact Finset.disjoint_left.mp h24_disj hv2' hvK4
        have hdisj_SK0 : Disjoint S K0 := Disjoint.mono Subset.rfl (hcomps K0 hK0_in).1 Finset.sdiff_disjoint.symm
        have hdisj_SK0_K2 : Disjoint (S ∪ K0) K2 := Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Subset.rfl (hcomps K2 hK2_in).1 Finset.sdiff_disjoint.symm, h02_disj⟩
        exact ruleB_loc_of_sub hw0C hsC hyC hws hsy hwy _ hsub8
          (by rw [if_pos (Or.inl ((G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1)),
                Finset.card_union_of_disjoint hdisj_yK, Finset.card_union_of_disjoint hdisj_SK0_K2,
                Finset.card_union_of_disjoint hdisj_SK0, Finset.singleton_union,
                Finset.card_insert_of_notMem hy_notN, hS2, hK0_1, hK2_2]; omega)
      by_cases hex_deg2 : ∃ y ∈ B4, 2 ≤ (G.neighborFinset y ∩ K4).card
      · obtain ⟨y, hyB, hy2⟩ := hex_deg2
        rcases (Finset.mem_filter.mp hyB).2 with hs0y | hs1y
        · exact hwin_s_y s0 hs0S y (hB4_sub hyB) hs0y hy2
        · exact hwin_s_y s1 hs1S y (hB4_sub hyB) hs1y hy2
      · push Not at hex_deg2
        obtain ⟨y, hyB⟩ := hB4_ne
        have hyK := hB4_sub hyB
        have hy_le1 : (G.neighborFinset y ∩ K4).card ≤ 1 := Nat.le_of_lt_succ (hex_deg2 y hyB)
        have hy_pos : 1 ≤ (G.neighborFinset y ∩ K4).card := by
          obtain ⟨w, hw, hyw⟩ := Finset.exists_mem_ne (by omega : 1 < K4.card) y
          obtain ⟨z1, hz1K, hyz1⟩ := conn_ge2_exists_adj (hcomps K4 hK4_in).2.2.1 hyK hw hyw.symm
          exact Finset.card_pos.mpr ⟨z1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z1).mpr hyz1, hz1K⟩⟩
        have hy1 : (G.neighborFinset y ∩ K4).card = 1 := by omega
        obtain ⟨y1, hy1_eq⟩ := Finset.card_eq_one.mp hy1
        have hy1_in : y1 ∈ G.neighborFinset y ∩ K4 := hy1_eq ▸ Finset.mem_singleton_self y1
        have hyy1 : G.Adj y y1 := (G.mem_neighborFinset y y1).mp (Finset.mem_inter.mp hy1_in).1
        have hy1K : y1 ∈ K4 := (Finset.mem_inter.mp hy1_in).2
        have hy_notA : y ∉ A := fun hyA => by
          have hA_eq2 : A = {w0, y} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hw0A, Finset.singleton_subset_iff.mpr hyA⟩)
            (by rw [Finset.card_pair (fun h => Finset.disjoint_left.mp h04_disj hw0K0 (by rw [h]; exact hyK)), hA2])).symm
          have hrem_noA : ∀ v ∈ K4 \ B4, v ∉ A := fun v hv hvA => by
            rw [hA_eq2] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
            rcases hvA with rfl | rfl
            · exact Finset.disjoint_left.mp h04_disj hw0K0 (Finset.mem_sdiff.mp hv).1
            · exact (Finset.mem_sdiff.mp hv).2 hyB
          have hrem_deg3 : ∀ v ∈ K4 \ B4, 3 ≤ (G.neighborFinset v ∩ K4).card := fun v hv => by
            have h := hK4_notB v hv; rw [if_neg (hrem_noA v hv)] at h; exact h
          have hcard_rem : 2 ≤ (K4 \ B4).card := by rw [Finset.card_sdiff_of_subset hB4_sub, hK4_4]; omega
          have hpos_er : 0 < ((K4 \ B4).erase y1).card := by
            have := Finset.pred_card_le_card_erase (s := K4 \ B4) (a := y1); omega
          obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos_er
          have hz_ne := (Finset.mem_erase.mp hz).1
          have hz_rem := (Finset.mem_erase.mp hz).2
          have hzK := (Finset.mem_sdiff.mp hz_rem).1
          have hzy_ne : z ≠ y := fun h => (Finset.mem_sdiff.mp hz_rem).2 (h ▸ hyB)
          have hz_no_y : ¬ G.Adj z y := fun hzy =>
            hz_ne (Finset.mem_singleton.mp (hy1_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hzy.symm, hzK⟩))
          have hsub : G.neighborFinset z ∩ K4 ⊆ (K4.erase z).erase y := fun t ht =>
            Finset.mem_erase.mpr ⟨fun h => hz_no_y (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1),
              Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl z) (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1),
                (Finset.mem_inter.mp ht).2⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzy_ne.symm, hyK⟩), Finset.card_erase_of_mem hzK, hK4_4] at hc
          have := hrem_deg3 z hz_rem; omega
        have hy_bothS : G.Adj s0 y ∧ G.Adj s1 y := by
          have hyC := (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hyK)).1
          have h3 := (resid_degC_bounds hres hyC).2.2.1 hy_notA; dsimp [degC] at h3
          have hsub : G.neighborFinset y ∩ C1 ⊆ (G.neighborFinset y ∩ K4) ∪ (G.neighborFinset y ∩ S) := fun w hw => by
            have hyw := (G.mem_neighborFinset y w).mp (Finset.mem_inter.mp hw).1
            have hwC := (Finset.mem_inter.mp hw).2
            by_cases hwS : w ∈ S
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
                (hcomps K4 hK4_in).2.2.2.1 y hyK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hyw⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have heq : G.neighborFinset y ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS2]; omega)
          exact ⟨((G.mem_neighborFinset y s0).mp (Finset.mem_inter.mp (heq ▸ hs0S)).1).symm,
            ((G.mem_neighborFinset y s1).mp (Finset.mem_inter.mp (heq ▸ hs1S)).1).symm⟩
        have hB4_eq2 : B4.card = 2 := by
          by_contra hne2
          have hB4_eq1 : B4 = {y} := (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr hyB) (by
              have hle1 : B4.card ≤ 1 := by omega
              have h1 : ({y} : Finset V).card = 1 := Finset.card_singleton y
              omega)).symm
          have hrem3 : (K4 \ B4).card = 3 := by rw [Finset.card_sdiff_of_subset hB4_sub, hK4_4, hB4_eq1, Finset.card_singleton]
          have hpos_z : 0 < ((K4 \ B4).erase y1).card := by
            have := Finset.pred_card_le_card_erase (s := K4 \ B4) (a := y1); omega
          obtain ⟨z1, hz1⟩ := Finset.card_pos.mp hpos_z
          have hz1_ne := (Finset.mem_erase.mp hz1).1
          have hz1_rem := (Finset.mem_erase.mp hz1).2
          have hpos_z2 : 0 < (((K4 \ B4).erase y1).erase z1).card := by
            have := Finset.pred_card_le_card_erase (s := (K4 \ B4).erase y1) (a := z1)
            have := Finset.pred_card_le_card_erase (s := K4 \ B4) (a := y1); omega
          obtain ⟨z2, hz2⟩ := Finset.card_pos.mp hpos_z2
          have hz2_ne1 := (Finset.mem_erase.mp hz2).1
          have hz2_ne := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2).2).1
          have hz2_rem := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2).2).2
          have hz_no_y : ∀ z ∈ K4 \ B4, z ≠ y1 → ¬ G.Adj z y := fun z hz hzy1 hzy =>
            hzy1 (Finset.mem_singleton.mp (hy1_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hzy.symm, (Finset.mem_sdiff.mp hz).1⟩))
          have hz_inA : ∀ z ∈ K4 \ B4, z ≠ y1 → z ∈ A := fun z hz hzy1 => by
            by_contra hzA
            have h3 := hK4_notB z hz; rw [if_neg hzA] at h3
            have hzy : z ≠ y := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hyB)
            have hzK := (Finset.mem_sdiff.mp hz).1
            have hsub : G.neighborFinset z ∩ K4 ⊆ (K4.erase z).erase y := fun t ht =>
              Finset.mem_erase.mpr ⟨fun h => hz_no_y z hz hzy1 (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1),
                Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl z) (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1),
                  (Finset.mem_inter.mp ht).2⟩⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzy.symm, hyK⟩), Finset.card_erase_of_mem hzK, hK4_4] at hc
            omega
          have hsubA : {w0, z1, z2} ⊆ A := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with h1 | h1 | h1
            · rw [h1]; exact hw0A
            · rw [h1]; exact hz_inA z1 hz1_rem hz1_ne
            · rw [h1]; exact hz_inA z2 hz2_rem hz2_ne
          have hw0_z1 : w0 ≠ z1 := fun h => Finset.disjoint_left.mp h04_disj hw0K0 (h ▸ (Finset.mem_sdiff.mp hz1_rem).1)
          have hw0_z2 : w0 ≠ z2 := fun h => Finset.disjoint_left.mp h04_disj hw0K0 (h ▸ (Finset.mem_sdiff.mp hz2_rem).1)
          have h3c : ({w0, z1, z2} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hw0_z1, hw0_z2]), Finset.card_pair hz2_ne1.symm]
          have hc := (Finset.card_le_card hsubA).trans_eq hA2; omega
        obtain ⟨y2, hy2_er⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hyB, hB4_eq2] : (B4.erase y).card = 1)
        have hy2B : y2 ∈ B4 := (Finset.mem_erase.mp (hy2_er ▸ Finset.mem_singleton_self y2)).2
        have hy2_ne : y2 ≠ y := (Finset.mem_erase.mp (hy2_er ▸ Finset.mem_singleton_self y2)).1
        have hy2K := hB4_sub hy2B
        have hrem2 : (K4 \ B4).card = 2 := by rw [Finset.card_sdiff_of_subset hB4_sub, hK4_4, hB4_eq2]
        obtain ⟨z1, z2, hz12, hrem_eq2⟩ := Finset.card_eq_two.mp hrem2
        have hz1_rem : z1 ∈ K4 \ B4 := by rw [hrem_eq2]; simp
        have hz2_rem : z2 ∈ K4 \ B4 := by rw [hrem_eq2]; simp
        have hz1K := (Finset.mem_sdiff.mp hz1_rem).1
        have hz2K := (Finset.mem_sdiff.mp hz2_rem).1
        have hz1_y : z1 ≠ y := fun h => (Finset.mem_sdiff.mp hz1_rem).2 (h ▸ hyB)
        have hz2_y : z2 ≠ y := fun h => (Finset.mem_sdiff.mp hz2_rem).2 (h ▸ hyB)
        have hz1_y2 : z1 ≠ y2 := fun h => (Finset.mem_sdiff.mp hz1_rem).2 (h ▸ hy2B)
        have hz2_y2 : z2 ≠ y2 := fun h => (Finset.mem_sdiff.mp hz2_rem).2 (h ▸ hy2B)
        have hK4_eq4 : K4 = {y, y2, z1, z2} := card4_of_distinct hK4_4 hyK hy2K hz1K hz2K hy2_ne.symm hz1_y.symm hz2_y.symm hz1_y2.symm hz2_y2.symm hz12
        have hrem_cov_y2 : ∀ z ∈ K4 \ B4, G.Adj y2 z := fun z hz => by
          have h2 := hK4_notB z hz
          have hz_no_y : ∀ q ∈ K4 \ B4, q ≠ y1 → ¬ G.Adj q y := fun q hq hqy1 hqy =>
            hqy1 (Finset.mem_singleton.mp (hy1_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y q).mpr hqy.symm, (Finset.mem_sdiff.mp hq).1⟩))
          by_cases hzy1 : z = y1
          · have hz_deg3 : 3 ≤ (G.neighborFinset z ∩ K4).card := by
              by_contra hno3
              have hzA : z ∈ A := by by_contra h'; have := hK4_notB z hz; rw [if_neg h'] at this; omega
              have hz'_mem : (if z = z1 then z2 else z1) ∈ K4 \ B4 := by split_ifs <;> assumption
              have hz'_ne_z : (if z = z1 then z2 else z1) ≠ z := by
                split_ifs with h
                · rw [h]; exact hz12.symm
                · exact fun h' => h h'.symm
              have hz'_ne_y1 : (if z = z1 then z2 else z1) ≠ y1 := hzy1 ▸ hz'_ne_z
              have hz'_notA : (if z = z1 then z2 else z1) ∉ A := fun h' => by
                have hsub : {w0, z, if z = z1 then z2 else z1} ⊆ A := fun w hw => by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl <;> assumption
                have hw0z : w0 ≠ z := fun h => Finset.disjoint_left.mp h04_disj hw0K0 (h ▸ (Finset.mem_sdiff.mp hz).1)
                have hw0z' : w0 ≠ if z = z1 then z2 else z1 := fun h => Finset.disjoint_left.mp h04_disj hw0K0 (h ▸ (Finset.mem_sdiff.mp hz'_mem).1)
                have h3c : ({w0, z, if z = z1 then z2 else z1} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hw0z, hw0z']), Finset.card_pair hz'_ne_z.symm]
                have hc := (Finset.card_le_card hsub).trans_eq hA2; omega
              have hz'3 := hK4_notB _ hz'_mem; rw [if_neg hz'_notA] at hz'3
              have hz'K := (Finset.mem_sdiff.mp hz'_mem).1
              have hz'_y : (if z = z1 then z2 else z1) ≠ y := fun h => (Finset.mem_sdiff.mp hz'_mem).2 (h ▸ hyB)
              have hsub : G.neighborFinset (if z = z1 then z2 else z1) ∩ K4 ⊆ (K4.erase (if z = z1 then z2 else z1)).erase y := fun t ht =>
                Finset.mem_erase.mpr ⟨fun h => hz_no_y _ hz'_mem hz'_ne_y1 (h ▸ (G.mem_neighborFinset _ t).mp (Finset.mem_inter.mp ht).1),
                  Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl _) (h ▸ (G.mem_neighborFinset _ t).mp (Finset.mem_inter.mp ht).1),
                    (Finset.mem_inter.mp ht).2⟩⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz'_y.symm, hyK⟩), Finset.card_erase_of_mem hz'K, hK4_4] at hc
              omega
            have hzK := (Finset.mem_sdiff.mp hz).1
            by_contra hno_y2
            have hzy2 : z ≠ y2 := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hy2B)
            have hsub : G.neighborFinset z ∩ K4 ⊆ (K4.erase z).erase y2 := fun t ht =>
              Finset.mem_erase.mpr ⟨fun h => hno_y2 (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1).symm,
                Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl z) (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1),
                  (Finset.mem_inter.mp ht).2⟩⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzy2.symm, hy2K⟩), Finset.card_erase_of_mem hzK, hK4_4] at hc
            omega
          · have h2' : 2 ≤ (G.neighborFinset z ∩ K4).card := by split_ifs at h2 <;> omega
            have hzK := (Finset.mem_sdiff.mp hz).1
            have hzy : z ≠ y := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hyB)
            have hzy2 : z ≠ y2 := fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hy2B)
            by_contra hno_y2
            have hsub : G.neighborFinset z ∩ K4 ⊆ ((K4.erase z).erase y).erase y2 := fun t ht =>
              Finset.mem_erase.mpr ⟨fun h => hno_y2 (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1).symm,
                Finset.mem_erase.mpr ⟨fun h => hz_no_y z hz hzy1 (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1),
                  Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl z) (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1),
                    (Finset.mem_inter.mp ht).2⟩⟩⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy2_ne, Finset.mem_erase.mpr ⟨hzy2.symm, hy2K⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzy.symm, hyK⟩),
                Finset.card_erase_of_mem hzK, hK4_4] at hc
            omega
        obtain ⟨s, hsS, hsy2⟩ : ∃ s ∈ S, G.Adj s y2 := by
          rcases (Finset.mem_filter.mp hy2B).2 with h0 | h1
          · exact ⟨s0, hs0S, h0⟩
          · exact ⟨s1, hs1S, h1⟩
        have hsC := hSsub hsS
        have hy2C := (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hy2K)).1
        have hws : G.Adj w0 s := hw0_allS s hsS
        have hwy2 : w0 ≠ y2 := fun h => Finset.disjoint_left.mp h04_disj hw0K0 (h ▸ hy2K)
        have hsy : G.Adj s y := by
          rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
          rcases hsS with rfl | rfl
          · exact hy_bothS.1
          · exact hy_bothS.2
        have hsub8 : S ∪ K0 ∪ K2 ∪ K4 ⊆
            (G.neighborFinset w0 ∩ C1) ∪ (G.neighborFinset s ∩ C1) ∪ (G.neighborFinset y2 ∩ C1) := fun v hv => by
          rcases Finset.mem_union.mp hv with hv02S | hv4
          · rcases Finset.mem_union.mp hv02S with hv0S | hv2
            · rcases Finset.mem_union.mp hv0S with hvS | hv0
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hw0_allS v hvS), hSsub hvS⟩))
              · rw [hw0_eq] at hv0; rw [Finset.mem_singleton.mp hv0]
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w0).mpr hws.symm, hw0C⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (hK2_allS v hv2 s hsS).symm,
                  (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hv2)).1⟩))
          · rw [hK4_eq4] at hv4; simp only [Finset.mem_insert, Finset.mem_singleton] at hv4
            rcases hv4 with h1 | h1 | h1 | h1
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y).mpr hsy, (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hyK)).1⟩))
            · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y2).mpr hsy2, hy2C⟩))
            · rw [h1]; exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y2 z1).mpr (hrem_cov_y2 z1 hz1_rem),
                  (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hz1K)).1⟩)
            · rw [h1]; exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y2 z2).mpr (hrem_cov_y2 z2 hz2_rem),
                  (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hz2K)).1⟩)
        have hdisj_SK0 : Disjoint S K0 := Disjoint.mono Subset.rfl (hcomps K0 hK0_in).1 Finset.sdiff_disjoint.symm
        have hdisj_SK0_K2 : Disjoint (S ∪ K0) K2 := Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Subset.rfl (hcomps K2 hK2_in).1 Finset.sdiff_disjoint.symm, h02_disj⟩
        have hdisj_all4 : Disjoint (S ∪ K0 ∪ K2) K4 := Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨Disjoint.mono Subset.rfl (hcomps K4 hK4_in).1 Finset.sdiff_disjoint.symm, h04_disj⟩, h24_disj⟩
        exact ruleB_loc_of_sub hw0C hsC hy2C hws hsy2 hwy2 _ hsub8
          (by rw [if_pos (Or.inl ((G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1)),
                Finset.card_union_of_disjoint hdisj_all4, Finset.card_union_of_disjoint hdisj_SK0_K2,
                Finset.card_union_of_disjoint hdisj_SK0, hS2, hK0_1, hK2_2, hK4_4]; omega)
    · have hA_eq2 : A = {w0, a2} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hw0A, Finset.singleton_subset_iff.mpr ha2A⟩)
        (by rw [Finset.card_pair (fun h => Finset.disjoint_left.mp h02_disj hw0K0 (by rw [h]; exact ha2K)), hA2])).symm
      have hK4_noA : ∀ v ∈ K4, v ∉ A := fun v hv hvA => by
        rw [hA_eq2] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
        rcases hvA with rfl | rfl
        · exact Finset.disjoint_left.mp h04_disj hw0K0 hv
        · exact Finset.disjoint_left.mp h24_disj ha2K hv
      obtain ⟨x2, hx2K, hx2a2⟩ := Finset.exists_mem_ne (by omega : 1 < K2.card) a2
      have hx2_notA : x2 ∉ A := fun hx2A => by
        rw [hA_eq2] at hx2A; simp only [Finset.mem_insert, Finset.mem_singleton] at hx2A
        rcases hx2A with rfl | rfl
        · exact Finset.disjoint_left.mp h02_disj hw0K0 hx2K
        · exact hx2a2 rfl
      have hx2_allS := hK2_notA_allS x2 hx2K hx2_notA
      have hK4_rem_all : ∀ z ∈ K4 \ B4, ∀ t ∈ K4, t ≠ z → G.Adj z t := fun z hz t ht htz => by
        have h3 := hK4_notB z hz; rw [if_neg (hK4_noA z (Finset.mem_sdiff.mp hz).1)] at h3
        have hzK := (Finset.mem_sdiff.mp hz).1
        have heq : G.neighborFinset z ∩ K4 = K4.erase z := Finset.eq_of_subset_of_card_le
          (fun w hw => Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl z) (h ▸ (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1),
            (Finset.mem_inter.mp hw).2⟩)
          (by rw [Finset.card_erase_of_mem hzK, hK4_4]; exact h3)
        exact (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_erase.mpr ⟨htz, ht⟩)).1
      have hwin_s_y : ∀ s ∈ S, ∀ y ∈ K4, G.Adj s y →
          (∀ w ∈ K4, w ≠ y → G.Adj y w) → RuleB_loc G u C1 := fun s hsS y hyK hsy hy_all => by
        have hsC := hSsub hsS
        have hyC := (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hyK)).1
        have hws : G.Adj w0 s := hw0_allS s hsS
        have hwy : w0 ≠ y := fun h => Finset.disjoint_left.mp h04_disj hw0K0 (h ▸ hyK)
        have hsub8 : S ∪ K0 ∪ {x2} ∪ K4 ⊆
            (G.neighborFinset w0 ∩ C1) ∪ (G.neighborFinset s ∩ C1) ∪ (G.neighborFinset y ∩ C1) := fun v hv => by
          rcases Finset.mem_union.mp hv with hv0xS | hv4
          · rcases Finset.mem_union.mp hv0xS with hv0S | hvx
            · rcases Finset.mem_union.mp hv0S with hvS | hv0
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hw0_allS v hvS), hSsub hvS⟩))
              · rw [hw0_eq] at hv0; rw [Finset.mem_singleton.mp hv0]
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w0).mpr hws.symm, hw0C⟩))
            · rw [Finset.mem_singleton.mp hvx]
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s x2).mpr (hx2_allS s hsS).symm,
                  (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hx2K)).1⟩))
          · have hvC := (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hv4)).1
            by_cases hvy : v = y
            · rw [hvy]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y).mpr hsy, hyC⟩))
            · exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr (hy_all v hv4 hvy), hvC⟩)
        have hdisj_SK0 : Disjoint S K0 := Disjoint.mono Subset.rfl (hcomps K0 hK0_in).1 Finset.sdiff_disjoint.symm
        have hdisj_SK0_x2 : Disjoint (S ∪ K0) {x2} := Finset.disjoint_singleton_right.mpr
          (by simp [(Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hx2K)).2,
                fun h => Finset.disjoint_right.mp h02_disj hx2K h])
        have hdisj_all4 : Disjoint (S ∪ K0 ∪ {x2}) K4 := Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨Disjoint.mono Subset.rfl (hcomps K4 hK4_in).1 Finset.sdiff_disjoint.symm, h04_disj⟩,
           Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp h24_disj hx2K h)⟩
        exact ruleB_loc_of_sub hw0C hsC hyC hws hsy hwy _ hsub8
          (by rw [if_pos (Or.inl ((G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1)),
                Finset.card_union_of_disjoint hdisj_all4, Finset.card_union_of_disjoint hdisj_SK0_x2,
                Finset.card_union_of_disjoint hdisj_SK0, Finset.card_singleton, hS2, hK0_1, hK4_4])
      by_cases hB4_1 : B4.card = 1
      · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hB4_1
        have hyB : y ∈ B4 := hy_eq ▸ Finset.mem_singleton_self y
        have hyK := hB4_sub hyB
        have hy_all : ∀ w ∈ K4, w ≠ y → G.Adj y w := fun w hw hwy => by
          have hw_rem : w ∈ K4 \ B4 := Finset.mem_sdiff.mpr ⟨hw, fun h => hwy (Finset.mem_singleton.mp (hy_eq ▸ h))⟩
          exact (hK4_rem_all w hw_rem y hyK hwy.symm).symm
        rcases (Finset.mem_filter.mp hyB).2 with h0 | h1
        · exact hwin_s_y s0 hs0S y hyK h0 hy_all
        · exact hwin_s_y s1 hs1S y hyK h1 hy_all
      · have hB4_2 : B4.card = 2 := by have := Finset.card_pos.mpr hB4_ne; omega
        obtain ⟨y1, y2, hy12, hB4_eq⟩ := Finset.card_eq_two.mp hB4_2
        have hy1B : y1 ∈ B4 := by rw [hB4_eq]; simp
        have hy2B : y2 ∈ B4 := by rw [hB4_eq]; simp
        have hy1K := hB4_sub hy1B; have hy2K := hB4_sub hy2B
        have hrem2 : (K4 \ B4).card = 2 := by rw [Finset.card_sdiff_of_subset hB4_sub, hK4_4, hB4_2]
        obtain ⟨z1, z2, hz12, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
        have hz1_rem : z1 ∈ K4 \ B4 := by rw [hrem_eq]; simp
        have hz2_rem : z2 ∈ K4 \ B4 := by rw [hrem_eq]; simp
        have hz1K := (Finset.mem_sdiff.mp hz1_rem).1
        have hz2K := (Finset.mem_sdiff.mp hz2_rem).1
        have hz1_y1 : z1 ≠ y1 := fun h => (Finset.mem_sdiff.mp hz1_rem).2 (h ▸ hy1B)
        have hz2_y1 : z2 ≠ y1 := fun h => (Finset.mem_sdiff.mp hz2_rem).2 (h ▸ hy1B)
        have hz1_y2 : z1 ≠ y2 := fun h => (Finset.mem_sdiff.mp hz1_rem).2 (h ▸ hy2B)
        have hz2_y2 : z2 ≠ y2 := fun h => (Finset.mem_sdiff.mp hz2_rem).2 (h ▸ hy2B)
        have hK4_eq4 : K4 = {y1, y2, z1, z2} := card4_of_distinct hK4_4 hy1K hy2K hz1K hz2K hy12 hz1_y1.symm hz2_y1.symm hz1_y2.symm hz2_y2.symm hz12
        have hwin_s_y_rem : ∀ s ∈ S, ∀ y ∈ B4, G.Adj s y →
            (G.Adj s a2 ∨ (∃ y' ∈ B4, y' ≠ y ∧ G.Adj s y')) → RuleB_loc G u C1 := by
          intro s hsS y hyB hsy hextra
          have hyK := hB4_sub hyB
          have hsC := hSsub hsS
          have hyC := (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hyK)).1
          have hws : G.Adj w0 s := hw0_allS s hsS
          have hwy : w0 ≠ y := fun h => Finset.disjoint_left.mp h04_disj hw0K0 (h ▸ hyK)
          let y_other := if y = y1 then y2 else y1
          have hy_other_B : y_other ∈ B4 := by dsimp [y_other]; split_ifs <;> assumption
          have hy_other_K := hB4_sub hy_other_B
          have hy_other_ne : y_other ≠ y := by
            dsimp [y_other]; split_ifs with h
            · rw [h]; exact hy12.symm
            · exact fun h' => h h'.symm
          have hB4_eq' : B4 = {y, y_other} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hyB, Finset.singleton_subset_iff.mpr hy_other_B⟩)
            (by rw [Finset.card_pair hy_other_ne.symm, hB4_2])).symm
          have hz_hit_y : ∀ z ∈ K4 \ B4, G.Adj y z := fun z hz =>
            (hK4_rem_all z hz y hyK (fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hyB))).symm
          have hK4_er_y_sub : ∀ z ∈ K4, z ≠ y → z = y_other ∨ z ∈ K4 \ B4 := fun z hz hzy => by
            by_cases hzB : z ∈ B4
            · rw [hB4_eq'] at hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
              rcases hzB with rfl | rfl
              · exact absurd rfl hzy
              · exact Or.inl rfl
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨hz, hzB⟩)
          have hK2_eq' : K2 = {x2, a2} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hx2K, Finset.singleton_subset_iff.mpr ha2K⟩)
            (by rw [Finset.card_pair hx2a2, hK2_2])).symm
          rcases hextra with hsa2 | ⟨y', hy'B, hy'y, hsy'⟩
          · have hsub8 : S ∪ K0 ∪ K2 ∪ ({y} ∪ (K4 \ B4)) ⊆
                (G.neighborFinset w0 ∩ C1) ∪ (G.neighborFinset s ∩ C1) ∪ (G.neighborFinset y ∩ C1) := fun v hv => by
              rcases Finset.mem_union.mp hv with hv02S | hvy
              · rcases Finset.mem_union.mp hv02S with hv0S | hv2
                · rcases Finset.mem_union.mp hv0S with hvS | hv0
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hw0_allS v hvS), hSsub hvS⟩))
                  · rw [hw0_eq] at hv0; rw [Finset.mem_singleton.mp hv0]
                    exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w0).mpr hws.symm, hw0C⟩))
                · rw [hK2_eq'] at hv2; simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
                  rcases hv2 with rfl | rfl
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr (hx2_allS s hsS).symm,
                        (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hx2K)).1⟩))
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s v).mpr hsa2,
                        (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 ha2K)).1⟩))
              · rcases Finset.mem_union.mp hvy with hvy' | hvrem
                · rw [Finset.mem_singleton.mp hvy']
                  exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y).mpr hsy, hyC⟩))
                · exact Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr (hz_hit_y v hvrem),
                      (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 (Finset.mem_sdiff.mp hvrem).1)).1⟩)
            have hdisj_SK0 : Disjoint S K0 := Disjoint.mono Subset.rfl (hcomps K0 hK0_in).1 Finset.sdiff_disjoint.symm
            have hdisj_SK0_K2 : Disjoint (S ∪ K0) K2 := Finset.disjoint_union_left.mpr
              ⟨Disjoint.mono Subset.rfl (hcomps K2 hK2_in).1 Finset.sdiff_disjoint.symm, h02_disj⟩
            have hdisj_all4 : Disjoint (S ∪ K0 ∪ K2) ({y} ∪ (K4 \ B4)) := by
              rw [Finset.disjoint_left]; intro v hv1 hv2
              have hvK4 : v ∈ K4 := by
                rcases Finset.mem_union.mp hv2 with h1 | h2
                · rw [Finset.mem_singleton.mp h1]; exact hyK
                · exact (Finset.mem_sdiff.mp h2).1
              rcases Finset.mem_union.mp hv1 with hv0S | hv2'
              · rcases Finset.mem_union.mp hv0S with hvS | hv0
                · exact (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hvK4)).2 hvS
                · exact Finset.disjoint_left.mp h04_disj hv0 hvK4
              · exact Finset.disjoint_left.mp h24_disj hv2' hvK4
            have hy_not_rem : y ∉ K4 \ B4 := fun h => (Finset.mem_sdiff.mp h).2 hyB
            exact ruleB_loc_of_sub hw0C hsC hyC hws hsy hwy _ hsub8
              (by rw [if_pos (Or.inl ((G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1)),
                    Finset.card_union_of_disjoint hdisj_all4, Finset.card_union_of_disjoint hdisj_SK0_K2,
                    Finset.card_union_of_disjoint hdisj_SK0, Finset.singleton_union,
                    Finset.card_insert_of_notMem hy_not_rem, hS2, hK0_1, hK2_2, hrem2])
          · have hsub8 : S ∪ K0 ∪ {x2} ∪ K4 ⊆
                (G.neighborFinset w0 ∩ C1) ∪ (G.neighborFinset s ∩ C1) ∪ (G.neighborFinset y ∩ C1) := fun v hv => by
              rcases Finset.mem_union.mp hv with hv0xS | hv4
              · rcases Finset.mem_union.mp hv0xS with hv0S | hvx
                · rcases Finset.mem_union.mp hv0S with hvS | hv0
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hw0_allS v hvS), hSsub hvS⟩))
                  · rw [hw0_eq] at hv0; rw [Finset.mem_singleton.mp hv0]
                    exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w0).mpr hws.symm, hw0C⟩))
                · rw [Finset.mem_singleton.mp hvx]
                  exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s x2).mpr (hx2_allS s hsS).symm,
                      (Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hx2K)).1⟩))
              · have hvC := (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 hv4)).1
                by_cases hvy : v = y
                · rw [hvy]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y).mpr hsy, hyC⟩))
                · by_cases hvy' : v = y'
                  · rw [hvy']; exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y').mpr hsy',
                        (Finset.mem_sdiff.mp ((hcomps K4 hK4_in).1 (hB4_sub hy'B))).1⟩))
                  · have hv_rem : v ∈ K4 \ B4 := Finset.mem_sdiff.mpr ⟨hv4, fun hvB => by
                      have : B4 = {y, y'} := (Finset.eq_of_subset_of_card_le
                        (Finset.insert_subset_iff.mpr ⟨hyB, Finset.singleton_subset_iff.mpr hy'B⟩)
                        (by rw [Finset.card_pair hy'y.symm, hB4_2])).symm
                      rw [this] at hvB; simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
                      rcases hvB with rfl | rfl <;> contradiction⟩
                    exact Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr (hz_hit_y v hv_rem), hvC⟩)
            have hdisj_SK0 : Disjoint S K0 := Disjoint.mono Subset.rfl (hcomps K0 hK0_in).1 Finset.sdiff_disjoint.symm
            have hdisj_SK0_x2 : Disjoint (S ∪ K0) {x2} := Finset.disjoint_singleton_right.mpr
              (by simp [(Finset.mem_sdiff.mp ((hcomps K2 hK2_in).1 hx2K)).2,
                    fun h => Finset.disjoint_right.mp h02_disj hx2K h])
            have hdisj_all4 : Disjoint (S ∪ K0 ∪ {x2}) K4 := Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr ⟨Disjoint.mono Subset.rfl (hcomps K4 hK4_in).1 Finset.sdiff_disjoint.symm, h04_disj⟩,
               Finset.disjoint_singleton_left.mpr (fun h => Finset.disjoint_left.mp h24_disj hx2K h)⟩
            exact ruleB_loc_of_sub hw0C hsC hyC hws hsy hwy _ hsub8
              (by rw [if_pos (Or.inl ((G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1)),
                    Finset.card_union_of_disjoint hdisj_all4, Finset.card_union_of_disjoint hdisj_SK0_x2,
                    Finset.card_union_of_disjoint hdisj_SK0, Finset.card_singleton, hS2, hK0_1, hK4_4])
        obtain ⟨sa, hsaS, ha2sa⟩ := hK2_hitS a2 ha2K
        have ha2sa' : G.Adj sa a2 := ha2sa.symm
        by_cases h1 : G.Adj sa y1
        · exact hwin_s_y_rem sa hsaS y1 hy1B h1 (Or.inl ha2sa')
        · by_cases h2 : G.Adj sa y2
          · exact hwin_s_y_rem sa hsaS y2 hy2B h2 (Or.inl ha2sa')
          · let sb := if sa = s0 then s1 else s0
            have hsbS : sb ∈ S := by dsimp [sb]; split_ifs <;> assumption
            have hsb_ne : sb ≠ sa := by
              dsimp [sb]; split_ifs with h
              · rw [h]; exact hs01.symm
              · exact fun h' => h h'.symm
            have hS_eq' : S = {sa, sb} := (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hsaS, Finset.singleton_subset_iff.mpr hsbS⟩)
              (by rw [Finset.card_pair hsb_ne.symm, hS2])).symm
            have hsb_y1 : G.Adj sb y1 := by
              rcases (Finset.mem_filter.mp hy1B).2 with h0' | h1'
              · rw [hS_eq'] at hs0S; simp only [Finset.mem_insert, Finset.mem_singleton] at hs0S
                rcases hs0S with heq | heq
                · exact absurd (heq ▸ h0') h1
                · exact heq ▸ h0'
              · rw [hS_eq'] at hs1S; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1S
                rcases hs1S with heq | heq
                · exact absurd (heq ▸ h1') h1
                · exact heq ▸ h1'
            have hsb_y2 : G.Adj sb y2 := by
              rcases (Finset.mem_filter.mp hy2B).2 with h0' | h1'
              · rw [hS_eq'] at hs0S; simp only [Finset.mem_insert, Finset.mem_singleton] at hs0S
                rcases hs0S with heq | heq
                · exact absurd (heq ▸ h0') h2
                · exact heq ▸ h0'
              · rw [hS_eq'] at hs1S; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1S
                rcases hs1S with heq | heq
                · exact absurd (heq ▸ h1') h2
                · exact heq ▸ h1'
            exact hwin_s_y_rem sb hsbS y1 hy1B hsb_y1 (Or.inr ⟨y2, hy2B, hy12.symm, hsb_y2⟩)

private lemma h11k_k2_115 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS2 : S.card = 2)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (hnoHam : ¬ HasHamPathFromNuCellA G C1 u)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hc3 : comps.card = 3)
    (K0 K1 K5 : Finset V) (hK0_in : K0 ∈ comps) (hK1_in : K1 ∈ comps) (hK5_in : K5 ∈ comps)
    (h01 : K0 ≠ K1) (h05 : K0 ≠ K5) (h15 : K1 ≠ K5)
    (hK0_1 : K0.card = 1) (hK1_1 : K1.card = 1) (hK5_5 : K5.card = 5) :
    RuleC_loc G u C1 := by
  classical
  let A := G.neighborFinset u ∩ C1
  obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hK0_1
  obtain ⟨w1, hw1_eq⟩ := Finset.card_eq_one.mp hK1_1
  have hw0K0 : w0 ∈ K0 := hw0_eq ▸ Finset.mem_singleton_self w0
  have hw1K1 : w1 ∈ K1 := hw1_eq ▸ Finset.mem_singleton_self w1
  have hw0A : w0 ∈ A := k2_singleton_in_A hres hSsub hS2 comps hcomps K0 hK0_in hK0_1 w0 hw0K0
  have hw1A : w1 ∈ A := k2_singleton_in_A hres hSsub hS2 comps hcomps K1 hK1_in hK1_1 w1 hw1K1
  have hw01 : w0 ≠ w1 := fun h => Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01) hw0K0 (h ▸ hw1K1)
  have hA_eq : A = {w0, w1} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hw0A, Finset.singleton_subset_iff.mpr hw1A⟩)
    (by rw [Finset.card_pair hw01, hA2])).symm
  have hw0C := (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hw0K0)).1
  have hw1C := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hw1K1)).1
  have hK5_notA : ∀ v ∈ K5, v ∉ A := fun v hv hvA => by
    rw [hA_eq] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
    rcases hvA with rfl | rfl
    · exact Finset.disjoint_left.mp (hdisj K0 hK0_in K5 hK5_in h05) hw0K0 hv
    · exact Finset.disjoint_left.mp (hdisj K1 hK1_in K5 hK5_in h15) hw1K1 hv
  have hsing_allS : ∀ (K : Finset V) (hK : K ∈ comps) (hK1' : K.card = 1) (w : V) (hw : w ∈ K),
      ∀ s ∈ S, G.Adj w s := fun K hK hK1' w hw s hs => by
    have hwC := (Finset.mem_sdiff.mp ((hcomps K hK).1 hw)).1
    have h2 := (resid_degC_bounds hres hwC).1; dsimp [degC] at h2
    have hsub : G.neighborFinset w ∩ C1 ⊆ G.neighborFinset w ∩ S := fun z hz => by
      obtain ⟨hwz, hzC⟩ := Finset.mem_inter.mp hz
      refine Finset.mem_inter.mpr ⟨hwz, ?_⟩
      by_contra hzS
      have hzK := (hcomps K hK).2.2.2.1 w hw z (Finset.mem_sdiff.mpr ⟨hzC, hzS⟩) ((G.mem_neighborFinset w z).mp hwz)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hK1'
      rw [hx] at hw hzK
      exact (G.loopless.irrefl w) (((Finset.mem_singleton.mp hw).trans (Finset.mem_singleton.mp hzK).symm) ▸
        (G.mem_neighborFinset w z).mp hwz)
    have heq : G.neighborFinset w ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [hS2]; exact h2.trans (Finset.card_le_card hsub))
    exact (G.mem_neighborFinset w s).mp (Finset.mem_inter.mp (heq ▸ hs)).1
  have hw0_allS := hsing_allS K0 hK0_in hK0_1 w0 hw0K0
  have hw1_allS := hsing_allS K1 hK1_in hK1_1 w1 hw1K1
  obtain ⟨s0, s1, hs01, hSeq2⟩ := Finset.card_eq_two.mp hS2
  have hs0S : s0 ∈ S := by rw [hSeq2]; simp
  have hs1S : s1 ∈ S := by rw [hSeq2]; simp
  have hex_RC : (∃ s ∈ S, 3 ≤ (G.neighborFinset s ∩ K5).card) → RuleC_loc G u C1 := fun ⟨s, hs, hge3⟩ => by
    have hsC := hSsub hs
    have hdisj1 : Disjoint ({w0, w1} : Finset V) S := by
      rw [Finset.disjoint_left]; intro v hv hvS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hw0K0)).2 hvS
      · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hw1K1)).2 hvS
    have hdisj2 : Disjoint ({w0, w1} ∪ S) (G.neighborFinset s ∩ K5) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have hvK := (Finset.mem_inter.mp hv2).2
      rcases Finset.mem_union.mp hv1 with hv01 | hvS
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv01
        rcases hv01 with rfl | rfl
        · exact Finset.disjoint_left.mp (hdisj K0 hK0_in K5 hK5_in h05) hw0K0 hvK
        · exact Finset.disjoint_left.mp (hdisj K1 hK1_in K5 hK5_in h15) hw1K1 hvK
      · exact (Finset.mem_sdiff.mp ((hcomps K5 hK5_in).1 hvK)).2 hvS
    have hsub7 : ({w0, w1} ∪ S) ∪ (G.neighborFinset s ∩ K5) ⊆
        (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset w0 ∩ C1) ∪ (G.neighborFinset s ∩ C1) := fun v hv => by
      rcases Finset.mem_union.mp hv with hv01S | hvK
      · rcases Finset.mem_union.mp hv01S with hv01 | hvS
        · rw [← hA_eq] at hv01; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv01)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w0 v).mpr (hw0_allS v hvS), hSsub hvS⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvK).1,
          (Finset.mem_sdiff.mp ((hcomps K5 hK5_in).1 (Finset.mem_inter.mp hvK).2)).1⟩)
    exact ruleC_loc_of_sub7 hw0C hsC ((G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1)
      (hw0_allS s hs) _ hsub7
      (by rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
            Finset.card_pair hw01, hS2]; omega)
  by_cases hRC_trig : ∃ s ∈ S, 3 ≤ (G.neighborFinset s ∩ K5).card
  · exact hex_RC hRC_trig
  · push Not at hRC_trig
    exfalso
    let B5 := K5.filter (fun v => G.Adj s0 v ∨ G.Adj s1 v)
    let D2 := B5.filter (fun v => G.Adj s0 v ∧ G.Adj s1 v)
    have hB5_sub : B5 ⊆ K5 := Finset.filter_subset _ _
    have hD2_sub : D2 ⊆ B5 := Finset.filter_subset _ _
    have hB5_ne : B5.Nonempty := by
      obtain ⟨s, hsS, y, hyK, hsy⟩ := (hcomps K5 hK5_in).2.2.2.2
      refine ⟨y, Finset.mem_filter.mpr ⟨hyK, ?_⟩⟩
      rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
      rcases hsS with rfl | rfl
      · exact Or.inl hsy
      · exact Or.inr hsy
    have hfinish : ∀ p : Fin 5 → V, Function.Injective p → (∀ i, p i ∈ K5) → p 0 ∈ B5 →
        (∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ)) → False := by
      intro p hpinj hpmem hp0B hpadj
      have hp0_spec := (Finset.mem_filter.mp hp0B).2
      have h_pair : ∃ s_hit ∈ S, ∃ s_oth ∈ S, s_hit ≠ s_oth ∧ G.Adj s_hit (p 0) := by
        rcases hp0_spec with h0 | h1
        · exact ⟨s0, hs0S, s1, hs1S, hs01, h0⟩
        · exact ⟨s1, hs1S, s0, hs0S, hs01.symm, h1⟩
      obtain ⟨s_hit, hs_hitS, s_oth, hs_othS, hne_s, hs_p0⟩ := h_pair
      have hS_eq' : S = {s_oth, s_hit} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hs_othS, Finset.singleton_subset_iff.mpr hs_hitS⟩)
        (by rw [Finset.card_pair hne_s.symm, hS2])).symm
      have hK5_cov : ∀ v ∈ K5, ∃ i : Fin 5, p i = v := fun v hv => by
        have hsub : Finset.univ.image p ⊆ K5 := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hpmem i
        have hu5 : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
        have heq : Finset.univ.image p = K5 := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective _ hpinj, hu5, hK5_5])
        have hv' : v ∈ Finset.univ.image p := heq ▸ hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv'; exact ⟨i, rfl⟩
      let g : Fin 9 → V := ![w0, s_oth, w1, s_hit, p 0, p 1, p 2, p 3, p 4]
      have hmem : ∀ i : Fin 9, g i ∈ C1 := fun i => by
        fin_cases i
        · exact hw0C
        · exact hSsub hs_othS
        · exact hw1C
        · exact hSsub hs_hitS
        · exact (Finset.mem_sdiff.mp ((hcomps K5 hK5_in).1 (hpmem 0))).1
        · exact (Finset.mem_sdiff.mp ((hcomps K5 hK5_in).1 (hpmem 1))).1
        · exact (Finset.mem_sdiff.mp ((hcomps K5 hK5_in).1 (hpmem 2))).1
        · exact (Finset.mem_sdiff.mp ((hcomps K5 hK5_in).1 (hpmem 3))).1
        · exact (Finset.mem_sdiff.mp ((hcomps K5 hK5_in).1 (hpmem 4))).1
      have hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v := fun v hv => by
        by_cases hvS : v ∈ S
        · rw [hS_eq'] at hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with rfl | rfl
          · exact ⟨1, rfl⟩
          · exact ⟨3, rfl⟩
        · have hvF : v ∈ C1 \ S := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
          -- Use `comps` union = `C1 \ S` via `h01, h05, h15`:
          by_cases hv0 : v = w0
          · exact ⟨0, hv0.symm⟩
          · by_cases hv1 : v = w1
            · exact ⟨2, hv1.symm⟩
            · have hvK5 : v ∈ K5 := by
                by_contra hv_no
                -- Wait: we didn't pass `hbiU` to `h11k_k2_115`! Check via `C1 \ S` cardinality: `K0 ∪ K1 ∪ K5 ⊆ C1 \ S` and card `7 = 7`!
                have hdisj01 : Disjoint K0 K1 := hdisj K0 hK0_in K1 hK1_in h01
                have hdisj01_5 : Disjoint (K0 ∪ K1) K5 := Finset.disjoint_union_left.mpr ⟨hdisj K0 hK0_in K5 hK5_in h05, hdisj K1 hK1_in K5 hK5_in h15⟩
                have hsubF : K0 ∪ K1 ∪ K5 ⊆ C1 \ S := Finset.union_subset (Finset.union_subset (hcomps K0 hK0_in).1 (hcomps K1 hK1_in).1) (hcomps K5 hK5_in).1
                have hF7 : (C1 \ S).card = 7 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS2]
                have h7 : (K0 ∪ K1 ∪ K5).card = 7 := by
                  rw [Finset.card_union_of_disjoint hdisj01_5, Finset.card_union_of_disjoint hdisj01, hK0_1, hK1_1, hK5_5]
                have heqF : K0 ∪ K1 ∪ K5 = C1 \ S := Finset.eq_of_subset_of_card_le hsubF (by omega)
                have hv_in := heqF ▸ hvF
                rcases Finset.mem_union.mp hv_in with hv01 | hv5
                · rcases Finset.mem_union.mp hv01 with hv0' | hv1'
                  · rw [hw0_eq] at hv0'; exact hv0 (Finset.mem_singleton.mp hv0')
                  · rw [hw1_eq] at hv1'; exact hv1 (Finset.mem_singleton.mp hv1')
                · exact hv_no hv5
              obtain ⟨i, hi⟩ := hK5_cov v hvK5
              fin_cases i
              · exact ⟨4, hi⟩
              · exact ⟨5, hi⟩
              · exact ⟨6, hi⟩
              · exact ⟨7, hi⟩
              · exact ⟨8, hi⟩
      have hu0 : G.Adj u (g 0) := (G.mem_neighborFinset u w0).mp (Finset.mem_inter.mp hw0A).1
      have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := fun i => by
        fin_cases i
        · exact hw0_allS s_oth hs_othS
        · exact (hw1_allS s_oth hs_othS).symm
        · exact hw1_allS s_hit hs_hitS
        · exact hs_p0
        · exact hpadj 0
        · exact hpadj 1
        · exact hpadj 2
        · exact hpadj 3
      exact hnoHam (hamPath9_of_cover hC1 g hmem hcov hu0 hadj)
    have hD2_le2 : D2.card ≤ 2 := by
      have hsub : D2 ⊆ G.neighborFinset s0 ∩ K5 := fun v hv =>
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (Finset.mem_filter.mp hv).2.1,
          hB5_sub (hD2_sub hv)⟩
      exact (Finset.card_le_card hsub).trans (Nat.le_of_lt_succ (hRC_trig s0 hs0S))
    by_cases hD2_le1 : D2.card ≤ 1
    · have hAK5 : (D2 ∩ K5).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_left).trans hD2_le1
      have hdeg_K5 : ∀ v ∈ K5, (if v ∈ D2 then 2 else 3) ≤
          (G.neighborFinset v ∩ K5).card + (if v ∈ B5 then 1 else 0) := fun v hv => by
        have hvC := (Finset.mem_sdiff.mp ((hcomps K5 hK5_in).1 hv)).1
        have h3 := (resid_degC_bounds hres hvC).2.2.1 (hK5_notA v hv); dsimp [degC] at h3
        have hsub : G.neighborFinset v ∩ C1 ⊆ (G.neighborFinset v ∩ K5) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
          have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
          have hwC := (Finset.mem_inter.mp hw).2
          by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
              (hcomps K5 hK5_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        by_cases hvB : v ∈ B5
        · rw [if_pos hvB]
          by_cases hvD : v ∈ D2
          · rw [if_pos hvD]
            have hle2 : (G.neighborFinset v ∩ S).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hS2
            omega
          · rw [if_neg hvD]
            have hle1 : (G.neighborFinset v ∩ S).card ≤ 1 := by
              have hnot : ¬ (G.Adj s0 v ∧ G.Adj s1 v) := fun h => hvD (Finset.mem_filter.mpr ⟨hvB, h⟩)
              rcases (Finset.mem_filter.mp hvB).2 with h0 | h1
              · have hsubS : G.neighborFinset v ∩ S ⊆ {s0} := fun s hs => by
                  have hsS := (Finset.mem_inter.mp hs).2
                  have hvs := (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1
                  rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
                  rcases hsS with rfl | rfl
                  · simp
                  · exact absurd ⟨h0, hvs.symm⟩ hnot
                exact (Finset.card_le_card hsubS).trans_eq (Finset.card_singleton s0)
              · have hsubS : G.neighborFinset v ∩ S ⊆ {s1} := fun s hs => by
                  have hsS := (Finset.mem_inter.mp hs).2
                  have hvs := (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1
                  rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
                  rcases hsS with rfl | rfl
                  · exact absurd ⟨hvs.symm, h1⟩ hnot
                  · simp
                exact (Finset.card_le_card hsubS).trans_eq (Finset.card_singleton s1)
            omega
        · rw [if_neg hvB, if_neg (fun h => hvB (hD2_sub h))]
          have h0 : G.neighborFinset v ∩ S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs => by
            have hvs := (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1
            have hsS := (Finset.mem_inter.mp hs).2
            rw [hSeq2] at hsS; simp only [Finset.mem_insert, Finset.mem_singleton] at hsS
            rcases hsS with rfl | rfl
            · exact hvB (Finset.mem_filter.mpr ⟨hv, Or.inl hvs.symm⟩)
            · exact hvB (Finset.mem_filter.mpr ⟨hv, Or.inr hvs.symm⟩)
          rw [h0, Finset.card_empty] at hc; omega
      obtain ⟨p, hp1, hp2, hp3, hp4⟩ := comp5_ham_from_B K5 D2 B5 hK5_5 (hcomps K5 hK5_in).2.2.1 hAK5 hB5_sub hB5_ne hdeg_K5
      exact hfinish p hp1 hp2 hp3 hp4
    · have hD2_2 : D2.card = 2 := by omega
      have hD2_eq_s0 : D2 = G.neighborFinset s0 ∩ K5 := Finset.eq_of_subset_of_card_le
        (fun v hv => Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (Finset.mem_filter.mp hv).2.1, hB5_sub (hD2_sub hv)⟩)
        (by rw [hD2_2]; exact Nat.le_of_lt_succ (hRC_trig s0 hs0S))
      have hD2_eq_s1 : D2 = G.neighborFinset s1 ∩ K5 := Finset.eq_of_subset_of_card_le
        (fun v hv => Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s1 v).mpr (Finset.mem_filter.mp hv).2.2, hB5_sub (hD2_sub hv)⟩)
        (by rw [hD2_2]; exact Nat.le_of_lt_succ (hRC_trig s1 hs1S))
      have hdeg_rem : ∀ v ∈ K5 \ D2, 3 ≤ (G.neighborFinset v ∩ K5).card := fun v hv => by
        have hvK := (Finset.mem_sdiff.mp hv).1
        have hvD := (Finset.mem_sdiff.mp hv).2
        have hvC := (Finset.mem_sdiff.mp ((hcomps K5 hK5_in).1 hvK)).1
        have h3 := (resid_degC_bounds hres hvC).2.2.1 (hK5_notA v hvK); dsimp [degC] at h3
        have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ K5 := fun w hw => by
          have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
          have hwC := (Finset.mem_inter.mp hw).2
          refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, ?_⟩
          by_cases hwS : w ∈ S
          · rw [hSeq2] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
            rcases hwS with rfl | rfl
            · exact absurd (hD2_eq_s0 ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v).mpr hvw.symm, hvK⟩) hvD
            · exact absurd (hD2_eq_s1 ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w v).mpr hvw.symm, hvK⟩) hvD
          · exact (hcomps K5 hK5_in).2.2.2.1 v hvK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw
        exact h3.trans (Finset.card_le_card hsub)
      obtain ⟨p, hp1, hp2, hp3, hp4⟩ := comp5_two_entry_ham K5 D2 hK5_5 (hcomps K5 hK5_in).2.2.1 hD2_2 (hD2_sub.trans hB5_sub) hdeg_rem
      exact hfinish p hp1 hp2 (hD2_sub hp3) hp4

private lemma h11k_k2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS2 : S.card = 2)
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
  by_cases hc5 : 5 ≤ comps.card
  · exact absurd (h11k_k2_ge5 hres hC1 hSsub hS2 hA2 comps hcomps hdisj hsum hc5) id
  · by_cases hc4 : comps.card = 4
    · exact absurd (h11k_k2_c4 hres hC1 hSsub hS2 hA2 comps hcomps hdisj hbiU hsum hc4) id
    · have hc3 : comps.card = 3 := by omega
      obtain ⟨K0, K1, K2, h01, h02, h12, hceq⟩ := Finset.card_eq_three.mp hc3
      have hK0_in : K0 ∈ comps := by rw [hceq]; simp
      have hK1_in : K1 ∈ comps := by rw [hceq]; simp
      have hK2_in : K2 ∈ comps := by rw [hceq]; simp
      have hK0_pos := Finset.card_pos.mpr (hcomps K0 hK0_in).2.1
      have hK1_pos := Finset.card_pos.mpr (hcomps K1 hK1_in).2.1
      have hK2_pos := Finset.card_pos.mpr (hcomps K2 hK2_in).2.1
      have hsum7 : K0.card + K1.card + K2.card = 7 := by
        have h : ∑ K ∈ comps, K.card = 7 := by omega
        rw [hceq, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at h
        omega
      let I_comps := comps.filter (fun K => K.card = 1)
      have hI_le2 : I_comps.card ≤ 2 := by
        have hI_sub : I_comps.biUnion id ⊆ G.neighborFinset u ∩ C1 := Finset.biUnion_subset.mpr fun K hK v hv =>
          k2_singleton_in_A hres hSsub hS2 comps hcomps K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2 v hv
        have hI_card : (I_comps.biUnion id).card = I_comps.card := by
          refine (Finset.card_biUnion (fun a ha b hb hab =>
            hdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)).trans ?_
          calc ∑ K ∈ I_comps, K.card = ∑ _K ∈ I_comps, 1 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
            _ = I_comps.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        have hc := (Finset.card_le_card hI_sub).trans_eq hA2; omega
      by_cases hmax5 : ∃ P5 ∈ comps, P5.card = 5
      · obtain ⟨P5, hP5_in, hP5_5⟩ := hmax5
        obtain ⟨P0, P1, hP01, hPer⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hP5_in, hc3] : (comps.erase P5).card = 2)
        have hP0_in : P0 ∈ comps := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_self P0 _)).2
        have hP1_in : P1 ∈ comps := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self P1))).2
        have hP05 : P0 ≠ P5 := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_self P0 _)).1
        have hP15 : P1 ≠ P5 := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self P1))).1
        have hsum2 : P0.card + P1.card = 2 := by
          have h := (Finset.add_sum_erase comps Finset.card hP5_in).symm
          rw [hPer, Finset.sum_pair hP01] at h; omega
        have hP0_1 : P0.card = 1 := by have := Finset.card_pos.mpr (hcomps P0 hP0_in).2.1; have := Finset.card_pos.mpr (hcomps P1 hP1_in).2.1; omega
        have hP1_1 : P1.card = 1 := by have := Finset.card_pos.mpr (hcomps P1 hP1_in).2.1; omega
        exact Or.inr (h11k_k2_115 hres hC1 hSsub hS2 hA2 hnoHam comps hcomps hdisj hc3 P0 P1 P5 hP0_in hP1_in hP5_in hP01 hP05 hP15 hP0_1 hP1_1 hP5_5)
      · push Not at hmax5
        by_cases hhas4 : ∃ P4 ∈ comps, P4.card = 4
        · obtain ⟨P4, hP4_in, hP4_4⟩ := hhas4
          obtain ⟨Pa, Pb, hPab, hPer⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hP4_in, hc3] : (comps.erase P4).card = 2)
          have hPa_in : Pa ∈ comps := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_self Pa _)).2
          have hPb_in : Pb ∈ comps := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Pb))).2
          have hPa4 : Pa ≠ P4 := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_self Pa _)).1
          have hPb4 : Pb ≠ P4 := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Pb))).1
          have hsum3 : Pa.card + Pb.card = 3 := by
            have h := (Finset.add_sum_erase comps Finset.card hP4_in).symm
            rw [hPer, Finset.sum_pair hPab] at h; omega
          have hPa_pos := Finset.card_pos.mpr (hcomps Pa hPa_in).2.1
          have hPb_pos := Finset.card_pos.mpr (hcomps Pb hPb_in).2.1
          by_cases hPa1 : Pa.card = 1
          · exact Or.inl (h11k_k2_124 hres hC1 hSsub hS2 hA2 comps hcomps hdisj hc3 Pa Pb P4 hPa_in hPb_in hP4_in hPab hPa4 hPb4 hPa1 (by omega) hP4_4)
          · exact Or.inl (h11k_k2_124 hres hC1 hSsub hS2 hA2 comps hcomps hdisj hc3 Pb Pa P4 hPb_in hPa_in hP4_in hPab.symm hPb4 hPa4 (by omega) (by omega) hP4_4)
        · push Not at hhas4
          have hle3 : ∀ K ∈ comps, K.card ≤ 3 := fun K hK => by
            by_contra h4
            have hge4 : 4 ≤ K.card := by omega
            have hsum_er : ∑ K' ∈ comps.erase K, 1 ≤ ∑ K' ∈ comps.erase K, K'.card :=
              Finset.sum_le_sum fun K' hK' => Finset.card_pos.mpr (hcomps K' (Finset.mem_erase.mp hK').2).2.1
            have hsplit := (Finset.add_sum_erase comps Finset.card hK).symm
            rw [Finset.sum_const, Finset.card_erase_of_mem hK, smul_eq_mul, mul_one, hc3] at hsum_er
            have h5_or : K.card = 4 ∨ K.card = 5 := by omega
            rcases h5_or with h | h
            · exact hhas4 K hK h
            · exact hmax5 K hK h
          have hhas3 : ∃ P3 ∈ comps, P3.card = 3 := by
            by_contra hno3; push Not at hno3
            have hle2 : ∀ K ∈ comps, K.card ≤ 2 := fun K hK => by have := hle3 K hK; have := hno3 K hK; omega
            have hsum_le6 : ∑ K ∈ comps, K.card ≤ 6 := by
              calc ∑ K ∈ comps, K.card ≤ ∑ _K ∈ comps, 2 := Finset.sum_le_sum hle2
                _ = 6 := by rw [Finset.sum_const, smul_eq_mul, hc3]
            omega
          obtain ⟨P3, hP3_in, hP3_3⟩ := hhas3
          obtain ⟨Pa, Pb, hPab, hPer⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hP3_in, hc3] : (comps.erase P3).card = 2)
          have hPa_in : Pa ∈ comps := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_self Pa _)).2
          have hPb_in : Pb ∈ comps := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Pb))).2
          have hPa3 : Pa ≠ P3 := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_self Pa _)).1
          have hPb3 : Pb ≠ P3 := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Pb))).1
          have hsum4 : Pa.card + Pb.card = 4 := by
            have h := (Finset.add_sum_erase comps Finset.card hP3_in).symm
            rw [hPer, Finset.sum_pair hPab] at h; omega
          have hPa_pos := Finset.card_pos.mpr (hcomps Pa hPa_in).2.1
          have hPb_pos := Finset.card_pos.mpr (hcomps Pb hPb_in).2.1
          have hPa_le3 := hle3 Pa hPa_in; have hPb_le3 := hle3 Pb hPb_in
          by_cases hPa1 : Pa.card = 1
          · exact Or.inl (h11k_k2_133 hres hC1 hSsub hS2 hA2 comps hcomps hbiU hdisj hc3 Pa Pb P3 hPa_in hPb_in hP3_in hPab hPa3 hPb3 hPa1 (by omega) hP3_3)
          · by_cases hPb1 : Pb.card = 1
            · exact Or.inl (h11k_k2_133 hres hC1 hSsub hS2 hA2 comps hcomps hbiU hdisj hc3 Pb Pa P3 hPb_in hPa_in hP3_in hPab.symm hPb3 hPa3 hPb1 (by omega) hP3_3)
            · exact Or.inl (h11k_k2_223 hres hC1 hSsub hS2 hA2 comps hcomps hdisj hc3 Pa Pb P3 hPa_in hPb_in hP3_in hPab hPa3 hPb3 (by omega) (by omega) hP3_3)

/-! ## Section 5: `k = 1` Closure (`h11k_k1`) & Master Theorems (`h11Kernel_proved`, `h11L_proved`) -/

private lemma k1_comp_ge2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hS1 : S.card = 1)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y)) :
    ∀ K ∈ comps, 2 ≤ K.card := by
  intro K hK
  by_contra hlt
  have hK1 : K.card = 1 := by have := Finset.card_pos.mpr (hcomps K hK).2.1; omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hK1
  have hwK : w ∈ K := hw_eq ▸ Finset.mem_singleton_self w
  have hwC := (Finset.mem_sdiff.mp ((hcomps K hK).1 hwK)).1
  have h2 := (resid_degC_bounds hres hwC).1; dsimp [degC] at h2
  have hsub : G.neighborFinset w ∩ C1 ⊆ S := fun t ht => by
    obtain ⟨hwt, htC⟩ := Finset.mem_inter.mp ht
    by_contra htS
    have htK := (hcomps K hK).2.2.2.1 w hwK t (Finset.mem_sdiff.mpr ⟨htC, htS⟩) ((G.mem_neighborFinset w t).mp hwt)
    rw [hw_eq] at htK
    exact (G.loopless.irrefl w) ((Finset.mem_singleton.mp htK).symm ▸ (G.mem_neighborFinset w t).mp hwt)
  have hc := (Finset.card_le_card hsub).trans_eq hS1
  omega

private lemma k1_size2_in_A {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hS1 : S.card = 1)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y)) :
    ∀ K ∈ comps, K.card = 2 → K ⊆ G.neighborFinset u ∩ C1 := by
  intro K hK hK2 v hvK
  have hvC := (Finset.mem_sdiff.mp ((hcomps K hK).1 hvK)).1
  have hsub : G.neighborFinset v ∩ C1 ⊆ (K.erase v) ∪ S := fun w hw => by
    have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
    have hwC := (Finset.mem_inter.mp hw).2
    by_cases hwS : w ∈ S
    · exact Finset.mem_union_right _ hwS
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
        (hcomps K hK).2.2.2.1 v hvK w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hKe : (K.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvK, hK2]
  by_contra hvA
  have h3 := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at h3
  omega

private lemma h11k_k1_ge3 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1)
    (hSsub : S ⊆ C1) (hS1 : S.card = 1)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hsum : ∑ K ∈ comps, K.card = 9 - S.card)
    (hc3 : 3 ≤ comps.card) : False := by
  classical
  let A := G.neighborFinset u ∩ C1
  have hge2 := k1_comp_ge2 hres hS1 comps hcomps
  have hlt5 : comps.card ≤ 4 := by
    by_contra h5
    have hge8 : 2 * comps.card ≤ ∑ K ∈ comps, K.card := by
      calc 2 * comps.card = ∑ _K ∈ comps, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ K ∈ comps, K.card := Finset.sum_le_sum hge2
    omega
  have h_no_two_2 : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → K1.card = 2 → K2.card = 2 → False := by
    intro K1 hK1 K2 hK2 h12 hK1_2 hK2_2
    have h1A := k1_size2_in_A hres hS1 comps hcomps K1 hK1 hK1_2
    have h2A := k1_size2_in_A hres hS1 comps hcomps K2 hK2 hK2_2
    have hc := (Finset.card_le_card (Finset.union_subset h1A h2A)).trans_eq hA2
    rw [Finset.card_union_of_disjoint (hdisj K1 hK1 K2 hK2 h12), hK1_2, hK2_2] at hc; omega
  by_cases hc4 : comps.card = 4
  · have hall2 : ∀ K ∈ comps, K.card = 2 := fun K hK => by
      by_contra hne2
      have hge3 : 3 ≤ K.card := by have := hge2 K hK; omega
      have hsum_er : 2 * (comps.erase K).card ≤ ∑ K' ∈ comps.erase K, K'.card := by
        calc 2 * (comps.erase K).card = ∑ _K' ∈ comps.erase K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ K' ∈ comps.erase K, K'.card := Finset.sum_le_sum fun K' hK' => hge2 K' (Finset.mem_erase.mp hK').2
      have hsplit := (Finset.add_sum_erase comps Finset.card hK).symm
      rw [Finset.card_erase_of_mem hK, hc4] at hsum_er; omega
    obtain ⟨K1, hK1⟩ := Finset.card_pos.mp (by omega : 0 < comps.card)
    obtain ⟨K2, hK2, h12⟩ := Finset.exists_mem_ne (by omega : 1 < comps.card) K1
    exact h_no_two_2 K1 hK1 K2 hK2 h12.symm (hall2 K1 hK1) (hall2 K2 hK2)
  · have hc3' : comps.card = 3 := by omega
    obtain ⟨K0, K1, K2, h01, h02, h12, hceq⟩ := Finset.card_eq_three.mp hc3'
    have hK0_in : K0 ∈ comps := by rw [hceq]; simp
    have hK1_in : K1 ∈ comps := by rw [hceq]; simp
    have hK2_in : K2 ∈ comps := by rw [hceq]; simp
    have hK0_2 := hge2 K0 hK0_in; have hK1_2 := hge2 K1 hK1_in; have hK2_2 := hge2 K2 hK2_in
    have hsum8 : K0.card + K1.card + K2.card = 8 := by
      have h : ∑ K ∈ comps, K.card = 8 := by omega
      rw [hceq, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at h; omega
    have hex2 : ∃ P2 ∈ comps, P2.card = 2 := by
      by_contra hno2; push Not at hno2
      have := hno2 K0 hK0_in; have := hno2 K1 hK1_in; have := hno2 K2 hK2_in; omega
    obtain ⟨P2, hP2_in, hP2_2⟩ := hex2
    obtain ⟨Pa, Pb, hPab, hPer⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hP2_in, hc3'] : (comps.erase P2).card = 2)
    have hPa_in : Pa ∈ comps := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_self Pa _)).2
    have hPb_in : Pb ∈ comps := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Pb))).2
    have hPa2 : Pa ≠ P2 := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_self Pa _)).1
    have hPb2 : Pb ≠ P2 := (Finset.mem_erase.mp (hPer ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Pb))).1
    have hsum6 : Pa.card + Pb.card = 6 := by
      have h := (Finset.add_sum_erase comps Finset.card hP2_in).symm
      rw [hPer, Finset.sum_pair hPab] at h; omega
    have hPa_3 : Pa.card = 3 := by
      have := hge2 Pa hPa_in; have := hge2 Pb hPb_in
      by_contra hne3
      have hPa2' : Pa.card = 2 := by
        by_contra hne2
        have hPa4 : 4 ≤ Pa.card := by omega
        have hPb_le2 : Pb.card ≤ 2 := by omega
        have hPb2' : Pb.card = 2 := by omega
        exact h_no_two_2 P2 hP2_in Pb hPb_in hPb2.symm hP2_2 hPb2'
      exact h_no_two_2 P2 hP2_in Pa hPa_in hPa2.symm hP2_2 hPa2'
    have hPb_3 : Pb.card = 3 := by omega
    have hP2_eqA : P2 = A := Finset.eq_of_subset_of_card_le (k1_size2_in_A hres hS1 comps hcomps P2 hP2_in hP2_2) (by rw [hP2_2, hA2])
    obtain ⟨s0, hs0_eq⟩ := Finset.card_eq_one.mp hS1
    have hs0S : s0 ∈ S := hs0_eq ▸ Finset.mem_singleton_self s0
    have hs0_hit : ∀ K ∈ comps, K ≠ P2 → K.card = 3 → K ⊆ G.neighborFinset s0 ∩ C1 := fun K hK hKP hK3 v hv => by
      have hv_notA : v ∉ A := fun hvA => by
        rw [← hP2_eqA] at hvA; exact Finset.disjoint_left.mp (hdisj K hK P2 hP2_in hKP) hv hvA
      have hvC := (Finset.mem_sdiff.mp ((hcomps K hK).1 hv)).1
      have h3 := (resid_degC_bounds hres hvC).2.2.1 hv_notA; dsimp [degC] at h3
      have hsub : G.neighborFinset v ∩ C1 ⊆ (K.erase v) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
        have hwC := (Finset.mem_inter.mp hw).2
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw),
            (hcomps K hK).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hKe : (K.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hK3]
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ S).card)
      have hss0 : s = s0 := Finset.mem_singleton.mp (hs0_eq ▸ (Finset.mem_inter.mp hs).2)
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hss0 ▸ (G.mem_neighborFinset v s).mp (Finset.mem_inter.mp hs).1).symm, hvC⟩
    obtain ⟨s', hs'S, y, hyP2, hs'y⟩ := (hcomps P2 hP2_in).2.2.2.2
    have hs'0 : s' = s0 := Finset.mem_singleton.mp (hs0_eq ▸ hs'S)
    have hs0y : G.Adj s0 y := hs'0 ▸ hs'y
    have hsub7 : Pa ∪ Pb ∪ {y} ⊆ G.neighborFinset s0 ∩ C1 := fun v hv => by
      rcases Finset.mem_union.mp hv with hvab | hvy
      · rcases Finset.mem_union.mp hvab with hva | hvb
        · exact hs0_hit Pa hPa_in hPa2 hPa_3 hva
        · exact hs0_hit Pb hPb_in hPb2 hPb_3 hvb
      · rw [Finset.mem_singleton.mp hvy]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 y).mpr hs0y, (Finset.mem_sdiff.mp ((hcomps P2 hP2_in).1 hyP2)).1⟩
    have hdisj_ab : Disjoint Pa Pb := hdisj Pa hPa_in Pb hPb_in hPab
    have hdisj_ab_y : Disjoint (Pa ∪ Pb) {y} := Finset.disjoint_singleton_right.mpr
      (fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact Finset.disjoint_left.mp (hdisj Pa hPa_in P2 hP2_in hPa2) h1 hyP2
        · exact Finset.disjoint_left.mp (hdisj Pb hPb_in P2 hP2_in hPb2) h2 hyP2)
    have hc := Finset.card_le_card hsub7
    rw [Finset.card_union_of_disjoint hdisj_ab_y, Finset.card_union_of_disjoint hdisj_ab,
        Finset.card_singleton, hPa_3, hPb_3] at hc
    have hle5 := (resid_degC_bounds hres (hSsub hs0S)).2.1; dsimp [degC] at hle5; omega

private lemma h11k_k1_s0_inA {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS1 : S.card = 1)
    (hA2 : (G.neighborFinset u ∩ C1).card = 2)
    (comps : Finset (Finset V))
    (hcomps : ∀ K ∈ comps, K ⊆ C1 \ S ∧ K.Nonempty ∧ (G.induce (K : Set V)).Connected ∧
      (∀ v ∈ K, ∀ w ∈ C1 \ S, G.Adj v w → w ∈ K) ∧
      (∃ s ∈ S, ∃ y ∈ K, G.Adj s y))
    (hdisj : ∀ K1 ∈ comps, ∀ K2 ∈ comps, K1 ≠ K2 → Disjoint K1 K2)
    (hbiU : comps.biUnion id = C1 \ S)
    (hc2 : comps.card = 2)
    {s0 : V} (hs0_eq : S = {s0}) (hs0A : s0 ∈ G.neighborFinset u ∩ C1) :
    RuleB_loc G u C1 ∨ RuleC_loc G u C1 := by
  classical
  let A := G.neighborFinset u ∩ C1
  have hs0S : s0 ∈ S := hs0_eq ▸ Finset.mem_singleton_self s0
  have hs0C := hSsub hs0S
  have hus0 : G.Adj u s0 := (G.mem_neighborFinset u s0).mp (Finset.mem_inter.mp hs0A).1
  have hs0_le4 : (G.neighborFinset s0 ∩ C1).card ≤ 4 := by
    have := (resid_degC_bounds hres hs0C).2.2.2 hs0A; dsimp [degC] at this; exact this
  obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hs0A, hA2] : (A.erase s0).card = 1)
  have ha1_er := ha1_eq ▸ Finset.mem_singleton_self a1
  have ha1_ne : a1 ≠ s0 := (Finset.mem_erase.mp ha1_er).1
  have ha1A : a1 ∈ A := (Finset.mem_erase.mp ha1_er).2
  have ha1C : a1 ∈ C1 := Finset.inter_subset_right ha1A
  have ha1F : a1 ∈ C1 \ S := Finset.mem_sdiff.mpr ⟨ha1C, fun h => ha1_ne (Finset.mem_singleton.mp (hs0_eq ▸ h))⟩
  have hA_eq : A = {s0, a1} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hs0A, Finset.singleton_subset_iff.mpr ha1A⟩)
    (by rw [Finset.card_pair ha1_ne.symm, hA2])).symm
  obtain ⟨Ka, Kb, hKab, hceq⟩ := Finset.card_eq_two.mp hc2
  have hKa_in : Ka ∈ comps := by rw [hceq]; simp
  have hKb_in : Kb ∈ comps := by rw [hceq]; simp
  have ha1_bi : a1 ∈ comps.biUnion id := by rw [hbiU]; exact ha1F
  obtain ⟨Ka1, hKa1_in, ha1_Ka1⟩ := Finset.mem_biUnion.mp ha1_bi
  have h_wlog : ∀ K0 K1 : Finset V, K0 ∈ comps → K1 ∈ comps → K0 ≠ K1 →
      a1 ∈ K1 → RuleB_loc G u C1 ∨ RuleC_loc G u C1 := by
    intro K0 K1 hK0_in hK1_in h01 ha1K1
    have h01_disj := hdisj K0 hK0_in K1 hK1_in h01
    have hK0_notA : ∀ v ∈ K0, v ∉ A := fun v hv hvA => by
      rw [hA_eq] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
      rcases hvA with rfl | rfl
      · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv)).2 hs0S
      · exact Finset.disjoint_left.mp h01_disj hv ha1K1
    have hK1_notA : ∀ v ∈ K1, v ≠ a1 → v ∉ A := fun v hv hva1 hvA => by
      rw [hA_eq] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
      rcases hvA with rfl | rfl
      · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hv)).2 hs0S
      · exact hva1 rfl
    have hK0_ge3 : 3 ≤ K0.card := by
      have hge2 := k1_comp_ge2 hres hS1 comps hcomps K0 hK0_in
      by_contra hlt3
      have h2 : K0.card = 2 := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < K0.card)
      exact hK0_notA x hx (k1_size2_in_A hres hS1 comps hcomps K0 hK0_in h2 hx)
    have hK1_ge3 : 3 ≤ K1.card := by
      have hge2 := k1_comp_ge2 hres hS1 comps hcomps K1 hK1_in
      by_contra hlt3
      have h2 : K1.card = 2 := by omega
      obtain ⟨x, hx, hxa1⟩ := Finset.exists_mem_ne (by omega : 1 < K1.card) a1
      exact hK1_notA x hx hxa1 (k1_size2_in_A hres hS1 comps hcomps K1 hK1_in h2 hx)
    have hsum8 : K0.card + K1.card = 8 := by
      have hsubF : K0 ∪ K1 ⊆ C1 \ S := Finset.union_subset (hcomps K0 hK0_in).1 (hcomps K1 hK1_in).1
      have hsupF : C1 \ S ⊆ K0 ∪ K1 := fun v hv => by
        have hv' : v ∈ comps.biUnion id := by rw [hbiU]; exact hv
        obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hv'
        have hceq' : comps = {K0, K1} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hK0_in, Finset.singleton_subset_iff.mpr hK1_in⟩)
          (by rw [Finset.card_pair h01, hc2])).symm
        rw [hceq'] at hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl
        · exact Finset.mem_union_left _ hvK
        · exact Finset.mem_union_right _ hvK
      have hF8 : (C1 \ S).card = 8 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS1]
      have heq := Finset.eq_of_subset_of_card_le hsubF (by rw [← Finset.eq_of_subset_of_card_le hsubF (Finset.card_le_card hsupF)])
      rw [← Finset.card_union_of_disjoint h01_disj, heq, hF8]
    have hK01_eqF : K0 ∪ K1 = C1 \ S := by
      have hsubF : K0 ∪ K1 ⊆ C1 \ S := Finset.union_subset (hcomps K0 hK0_in).1 (hcomps K1 hK1_in).1
      have hF8 : (C1 \ S).card = 8 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hC1, hS1]
      exact Finset.eq_of_subset_of_card_le hsubF (by rw [Finset.card_union_of_disjoint h01_disj, hsum8, hF8])
    have hnot_hit_s0_deg : ∀ K ∈ comps, ∀ v ∈ K, v ∉ A → ¬ G.Adj s0 v → 3 ≤ (G.neighborFinset v ∩ K).card := fun K hK v hv hvA hns0v => by
      have hvC := (Finset.mem_sdiff.mp ((hcomps K hK).1 hv)).1
      have h3 := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at h3
      have hsub : G.neighborFinset v ∩ C1 ⊆ G.neighborFinset v ∩ K := fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
        have hwC := (Finset.mem_inter.mp hw).2
        refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, ?_⟩
        by_cases hwS : w ∈ S
        · rw [hs0_eq] at hwS; exact absurd (Finset.mem_singleton.mp hwS ▸ hvw).symm hns0v
        · exact (hcomps K hK).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw
      exact h3.trans (Finset.card_le_card hsub)
    have hhit_s0_deg : ∀ K ∈ comps, ∀ v ∈ K, v ∉ A → 2 ≤ (G.neighborFinset v ∩ K).card := fun K hK v hv hvA => by
      have hvC := (Finset.mem_sdiff.mp ((hcomps K hK).1 hv)).1
      have h3 := (resid_degC_bounds hres hvC).2.2.1 hvA; dsimp [degC] at h3
      have hsub : G.neighborFinset v ∩ C1 ⊆ (G.neighborFinset v ∩ K) ∪ S := fun w hw => by
        have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
        have hwC := (Finset.mem_inter.mp hw).2
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_right _ hwS
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            (hcomps K hK).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hS1] at hc; omega
    by_cases hK0_3 : K0.card = 3
    · have hK1_5 : K1.card = 5 := by omega
      have hK0_all_s0 : ∀ v ∈ K0, G.Adj s0 v := fun v hv => by
        by_contra hno
        have h3 := hnot_hit_s0_deg K0 hK0_in v hv (hK0_notA v hv) hno
        have hsub : G.neighborFinset v ∩ K0 ⊆ K0.erase v := fun w hw =>
          Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1),
            (Finset.mem_inter.mp hw).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv, hK0_3] at hc; omega
      have hs0_K1_le1 : (G.neighborFinset s0 ∩ K1).card ≤ 1 := by
        have hdisj' : Disjoint K0 (G.neighborFinset s0 ∩ K1) := Disjoint.mono Subset.rfl Finset.inter_subset_right h01_disj
        have hsub : K0 ∪ (G.neighborFinset s0 ∩ K1) ⊆ G.neighborFinset s0 ∩ C1 := fun v hv => by
          rcases Finset.mem_union.mp hv with hv0 | hv1
          · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hK0_all_s0 v hv0),
              (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv1).1,
              (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (Finset.mem_inter.mp hv1).2)).1⟩
        have hc := (Finset.card_le_card hsub).trans hs0_le4
        rw [Finset.card_union_of_disjoint hdisj', hK0_3] at hc; omega
      obtain ⟨s', hs'S, b, hbK1, hs'b⟩ := (hcomps K1 hK1_in).2.2.2.2
      have hs'0 : s' = s0 := Finset.mem_singleton.mp (hs0_eq ▸ hs'S)
      have hs0b : G.Adj s0 b := hs'0 ▸ hs'b
      have hb_eq : G.neighborFinset s0 ∩ K1 = {b} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 b).mpr hs0b, hbK1⟩))
        (by rw [Finset.card_singleton]; exact hs0_K1_le1)).symm
      have hbC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hbK1)).1
      by_cases hba1 : b = a1
      · rw [hba1] at hs0b
        by_cases ha1_ge2 : 2 ≤ (G.neighborFinset a1 ∩ K1).card
        · refine Or.inr ?_
          have hdisj1 : Disjoint ({s0, a1} : Finset V) K0 := by
            rw [Finset.disjoint_left]; intro v hv hv0
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).2 hs0S
            · exact Finset.disjoint_left.mp h01_disj hv0 ha1K1
          have hdisj2 : Disjoint ({s0, a1} ∪ K0) (G.neighborFinset a1 ∩ K1) := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hvK := (Finset.mem_inter.mp hv2).2
            have hva1_ne : v ≠ a1 := fun h => (G.loopless.irrefl a1) (h ▸ (G.mem_neighborFinset a1 v).mp (Finset.mem_inter.mp hv2).1)
            rcases Finset.mem_union.mp hv1 with hvA | hv0
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
              rcases hvA with rfl | rfl
              · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hvK)).2 hs0S
              · exact hva1_ne rfl
            · exact Finset.disjoint_left.mp h01_disj hv0 hvK
          have hsub7 : ({s0, a1} ∪ K0) ∪ (G.neighborFinset a1 ∩ K1) ⊆
              (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset a1 ∩ C1) := fun v hv => by
            rcases Finset.mem_union.mp hv with hv0A | hvN
            · rcases Finset.mem_union.mp hv0A with hvA | hv0
              · rw [← hA_eq] at hvA; exact Finset.mem_union_left _ (Finset.mem_union_left _ hvA)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hK0_all_s0 v hv0),
                    (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).1⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvN).1,
                (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (Finset.mem_inter.mp hvN).2)).1⟩)
          exact ruleC_loc_of_sub7 hs0C ha1C hus0 hs0b _ hsub7
            (by rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
                  Finset.card_pair ha1_ne.symm, hK0_3]; omega)
        · refine Or.inl ?_
          have ha1_pos : 1 ≤ (G.neighborFinset a1 ∩ K1).card := by
            obtain ⟨w, hw, hwa⟩ := Finset.exists_mem_ne (by omega : 1 < K1.card) a1
            obtain ⟨y, hyK, hay⟩ := conn_ge2_exists_adj (hcomps K1 hK1_in).2.2.1 ha1K1 hw hwa.symm
            exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 y).mpr hay, hyK⟩⟩
          have ha1_1 : (G.neighborFinset a1 ∩ K1).card = 1 := by omega
          obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp ha1_1
          have hy_in : y ∈ G.neighborFinset a1 ∩ K1 := hy_eq ▸ Finset.mem_singleton_self y
          have hyK : y ∈ K1 := (Finset.mem_inter.mp hy_in).2
          have ha1y : G.Adj a1 y := (G.mem_neighborFinset a1 y).mp (Finset.mem_inter.mp hy_in).1
          have hya1 : y ≠ a1 := ha1y.ne.symm
          have hyC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyK)).1
          have hs0y_ne : s0 ≠ y := fun h => (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyK)).2 (h ▸ hs0S)
          have hy_all : ∀ v ∈ K1, v ≠ y → G.Adj y v := fun v hv hvy => by
            by_cases hva1 : v = a1
            · rw [hva1]; exact ha1y.symm
            · have hv_notA := hK1_notA v hv hva1
              have hv_no_s0 : ¬ G.Adj s0 v := fun hsv =>
                hva1 (hba1 ▸ Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr hsv, hv⟩))
              have h3 := hnot_hit_s0_deg K1 hK1_in v hv hv_notA hv_no_s0
              have hva1_no : ¬ G.Adj v a1 := fun hva =>
                hvy (Finset.mem_singleton.mp (hy_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 v).mpr hva.symm, hv⟩))
              have hsub : G.neighborFinset v ∩ K1 ⊆ (K1.erase v).erase a1 := fun w hw =>
                Finset.mem_erase.mpr ⟨fun h => hva1_no (h ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1),
                  Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1),
                    (Finset.mem_inter.mp hw).2⟩⟩
              have heq : G.neighborFinset v ∩ K1 = (K1.erase v).erase a1 := Finset.eq_of_subset_of_card_le hsub (by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hva1, ha1K1⟩), Finset.card_erase_of_mem hv, hK1_5]
                exact h3)
              have hin : y ∈ G.neighborFinset v ∩ K1 := by
                rw [heq]; exact Finset.mem_erase.mpr ⟨hya1, Finset.mem_erase.mpr ⟨hvy.symm, hyK⟩⟩
              exact ((G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hin).1).symm
          have hsub9 : C1 ⊆ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset a1 ∩ C1) ∪ (G.neighborFinset y ∩ C1) := fun v hv => by
            by_cases hvS : v ∈ S
            · rw [hs0_eq] at hvS; rw [Finset.mem_singleton.mp hvS]
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 s0).mpr hs0b.symm, hs0C⟩))
            · have hvF := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
              rcases Finset.mem_union.mp (hK01_eqF ▸ hvF) with hv0 | hv1
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hK0_all_s0 v hv0), hv⟩))
              · by_cases hvy : v = y
                · rw [hvy]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 y).mpr ha1y, hyC⟩))
                · exact Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr (hy_all v hv1 hvy), hv⟩)
          exact ruleB_loc_of_sub hs0C ha1C hyC hs0b ha1y hs0y_ne _ hsub9
            (by rw [if_pos (Or.inl hus0), hC1]; omega)
      · refine Or.inl ?_
        have hb_notA := hK1_notA b hbK1 hba1
        have hb_ge2 := hhit_s0_deg K1 hK1_in b hbK1 hb_notA
        have hrem_deg3 : ∀ v ∈ K1, v ≠ a1 → v ≠ b → 3 ≤ (G.neighborFinset v ∩ K1).card := fun v hv hva1 hvb =>
          hnot_hit_s0_deg K1 hK1_in v hv (hK1_notA v hv hva1) (fun hsv =>
            hvb (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr hsv, hv⟩)))
        by_cases hb_ge3 : 3 ≤ (G.neighborFinset b ∩ K1).card
        · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < K0.card)
          have hx0C := (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hx0)).1
          have hx0s0 := (hK0_all_s0 x0 hx0).symm
          have hx0b : x0 ≠ b := fun h => Finset.disjoint_left.mp h01_disj hx0 (h ▸ hbK1)
          have hsub8 : K0 ∪ {s0} ∪ ({b} ∪ (G.neighborFinset b ∩ K1)) ⊆
              (G.neighborFinset x0 ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset b ∩ C1) := fun v hv => by
            rcases Finset.mem_union.mp hv with hv0S | hvb
            · rcases Finset.mem_union.mp hv0S with hv0 | hvS
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hK0_all_s0 v hv0),
                    (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).1⟩))
              · rw [Finset.mem_singleton.mp hvS]
                exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x0 s0).mpr hx0s0, hs0C⟩))
            · rcases Finset.mem_union.mp hvb with hvb' | hvN
              · rw [Finset.mem_singleton.mp hvb']
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 b).mpr hs0b, hbC⟩))
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvN).1,
                  (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (Finset.mem_inter.mp hvN).2)).1⟩)
          have hb_notN : b ∉ G.neighborFinset b ∩ K1 := fun h =>
            (G.loopless.irrefl b) ((G.mem_neighborFinset b b).mp (Finset.mem_inter.mp h).1)
          have hs0_not0 : s0 ∉ K0 := fun h => (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 h)).2 hs0S
          have hdisj_bK : Disjoint (K0 ∪ {s0}) ({b} ∪ (G.neighborFinset b ∩ K1)) := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hvK1 : v ∈ K1 := by
              rcases Finset.mem_union.mp hv2 with h1 | h2
              · rw [Finset.mem_singleton.mp h1]; exact hbK1
              · exact (Finset.mem_inter.mp h2).2
            rcases Finset.mem_union.mp hv1 with hv0 | hvS
            · exact Finset.disjoint_left.mp h01_disj hv0 hvK1
            · rw [Finset.mem_singleton.mp hvS] at hvK1
              exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hvK1)).2 hs0S
          exact ruleB_loc_of_sub hx0C hs0C hbC hx0s0 hs0b hx0b _ hsub8
            (by rw [if_pos (Or.inr (Or.inl hus0)), Finset.card_union_of_disjoint hdisj_bK,
                  Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hs0_not0),
                  Finset.singleton_union, Finset.card_insert_of_notMem hb_notN,
                  Finset.card_singleton, hK0_3]; omega)
        · have hb_2 : (G.neighborFinset b ∩ K1).card = 2 := by omega
          have hwin_s0_b_y : ∀ y ∈ K1, y ≠ b → G.Adj b y →
              (∀ w ∈ K1, w ≠ b → w ≠ y → G.Adj b w ∨ G.Adj y w) → RuleB_loc G u C1 := fun y hyK hyb hby hcov_K1 => by
            have hyC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyK)).1
            have hs0y_ne : s0 ≠ y := fun h => (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyK)).2 (h ▸ hs0S)
            have hsub9 : C1 ⊆ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset b ∩ C1) ∪ (G.neighborFinset y ∩ C1) := fun v hv => by
              by_cases hvS : v ∈ S
              · rw [hs0_eq] at hvS; rw [Finset.mem_singleton.mp hvS]
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b s0).mpr hs0b.symm, hs0C⟩))
              · have hvF := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
                rcases Finset.mem_union.mp (hK01_eqF ▸ hvF) with hv0 | hv1
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hK0_all_s0 v hv0), hv⟩))
                · by_cases hvb : v = b
                  · rw [hvb]; exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 b).mpr hs0b, hbC⟩))
                  · by_cases hvy : v = y
                    · rw [hvy]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b y).mpr hby, hyC⟩))
                    · rcases hcov_K1 v hv1 hvb hvy with h1 | h2
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _
                          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b v).mpr h1, hv⟩))
                      · exact Finset.mem_union_right _
                          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr h2, hv⟩)
            exact ruleB_loc_of_sub hs0C hbC hyC hs0b hby hs0y_ne _ hsub9
              (by rw [if_pos (Or.inl hus0), hC1]; omega)
          by_cases hba1_adj : G.Adj b a1
          · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (by
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a1).mpr hba1_adj, ha1K1⟩),
                  hb_2] : ((G.neighborFinset b ∩ K1).erase a1).card = 1)
            have hy_er := hy_eq ▸ Finset.mem_singleton_self y
            have hya1 : y ≠ a1 := (Finset.mem_erase.mp hy_er).1
            have hy_in := (Finset.mem_erase.mp hy_er).2
            have hyK : y ∈ K1 := (Finset.mem_inter.mp hy_in).2
            have hby : G.Adj b y := (G.mem_neighborFinset b y).mp (Finset.mem_inter.mp hy_in).1
            have hyb : y ≠ b := hby.ne.symm
            refine hwin_s0_b_y y hyK hyb hby fun w hw hwb hwy => ?_
            by_cases hwa1 : w = a1
            · rw [hwa1]; exact Or.inl hba1_adj
            · right
              have hw_not_b : ¬ G.Adj b w := fun hbw => by
                have hw_in : w ∈ (G.neighborFinset b ∩ K1).erase a1 :=
                  Finset.mem_erase.mpr ⟨hwa1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b w).mpr hbw, hw⟩⟩
                rw [hy_eq] at hw_in; exact hwy (Finset.mem_singleton.mp hw_in)
              have h3 := hrem_deg3 w hw hwa1 hwb
              have hsub : G.neighborFinset w ∩ K1 ⊆ (K1.erase w).erase b := fun t ht =>
                Finset.mem_erase.mpr ⟨fun h => hw_not_b (h ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1).symm,
                  Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl w) (h ▸ (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht).1),
                    (Finset.mem_inter.mp ht).2⟩⟩
              have heq : G.neighborFinset w ∩ K1 = (K1.erase w).erase b := Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwb.symm, hbK1⟩), Finset.card_erase_of_mem hw, hK1_5]; exact h3)
              exact ((G.mem_neighborFinset w y).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hyb,
                Finset.mem_erase.mpr ⟨hwy.symm, hyK⟩⟩)).1).symm
          · obtain ⟨y2, y3, hy23, hNb_eq⟩ := Finset.card_eq_two.mp hb_2
            have hy2_in : y2 ∈ G.neighborFinset b ∩ K1 := by rw [hNb_eq]; simp
            have hy3_in : y3 ∈ G.neighborFinset b ∩ K1 := by rw [hNb_eq]; simp
            have hy2K : y2 ∈ K1 := (Finset.mem_inter.mp hy2_in).2
            have hy3K : y3 ∈ K1 := (Finset.mem_inter.mp hy3_in).2
            have hby2 : G.Adj b y2 := (G.mem_neighborFinset b y2).mp (Finset.mem_inter.mp hy2_in).1
            have hby3 : G.Adj b y3 := (G.mem_neighborFinset b y3).mp (Finset.mem_inter.mp hy3_in).1
            have hy2b : y2 ≠ b := hby2.ne.symm
            have hy3b : y3 ≠ b := hby3.ne.symm
            have hy2a1 : y2 ≠ a1 := fun h => hba1_adj (h ▸ hby2)
            have hy3a1 : y3 ≠ a1 := fun h => hba1_adj (h ▸ hby3)
            obtain ⟨z1, hz1_eq⟩ := Finset.card_eq_one.mp (by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy23.symm, Finset.mem_erase.mpr ⟨hy3a1, Finset.mem_erase.mpr ⟨hy3b, hy3K⟩⟩⟩),
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy2a1, Finset.mem_erase.mpr ⟨hy2b, hy2K⟩⟩),
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hba1, ha1K1⟩),
                  Finset.card_erase_of_mem hbK1, hK1_5] : ((((K1.erase b).erase a1).erase y2).erase y3).card = 1)
            have hz1_er := hz1_eq ▸ Finset.mem_singleton_self z1
            have hz1_y3 : z1 ≠ y3 := (Finset.mem_erase.mp hz1_er).1
            have hz1_y2 : z1 ≠ y2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).1
            have hz1_a1 : z1 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).2).1
            have hz1_b : z1 ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).2).2).1
            have hz1K : z1 ∈ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).2).2).2
            have hz1_no_b : ¬ G.Adj b z1 := fun hbz => by
              have hz1_in : z1 ∈ G.neighborFinset b ∩ K1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b z1).mpr hbz, hz1K⟩
              rw [hNb_eq] at hz1_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1_in
              rcases hz1_in with rfl | rfl <;> contradiction
            have hz1_hit_23 : G.Adj z1 y2 ∧ G.Adj z1 y3 := by
              have h3 := hrem_deg3 z1 hz1K hz1_a1 hz1_b
              have hsub : G.neighborFinset z1 ∩ K1 ⊆ (K1.erase z1).erase b := fun t ht =>
                Finset.mem_erase.mpr ⟨fun h => hz1_no_b (h ▸ (G.mem_neighborFinset z1 t).mp (Finset.mem_inter.mp ht).1).symm,
                  Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl z1) (h ▸ (G.mem_neighborFinset z1 t).mp (Finset.mem_inter.mp ht).1),
                    (Finset.mem_inter.mp ht).2⟩⟩
              have heq : G.neighborFinset z1 ∩ K1 = (K1.erase z1).erase b := Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz1_b.symm, hbK1⟩), Finset.card_erase_of_mem hz1K, hK1_5]; exact h3)
              exact ⟨(G.mem_neighborFinset z1 y2).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hy2b,
                  Finset.mem_erase.mpr ⟨hz1_y2.symm, hy2K⟩⟩)).1,
                (G.mem_neighborFinset z1 y3).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hy3b,
                  Finset.mem_erase.mpr ⟨hz1_y3.symm, hy3K⟩⟩)).1⟩
            have ha1_no_s0 : ¬ G.Adj s0 a1 := fun hsa1 =>
              (Ne.symm hba1) (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 a1).mpr hsa1, ha1K1⟩))
            have ha1_2 : 2 ≤ (G.neighborFinset a1 ∩ K1).card := by
              have h2 := (resid_degC_bounds hres ha1C).1; dsimp [degC] at h2
              have hsub : G.neighborFinset a1 ∩ C1 ⊆ G.neighborFinset a1 ∩ K1 := fun t ht => by
                have hat := (G.mem_neighborFinset a1 t).mp (Finset.mem_inter.mp ht).1
                have htC := (Finset.mem_inter.mp ht).2
                refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 t).mpr hat, ?_⟩
                by_cases htS : t ∈ S
                · rw [hs0_eq] at htS; exact absurd (Finset.mem_singleton.mp htS ▸ hat).symm ha1_no_s0
                · exact (hcomps K1 hK1_in).2.2.2.1 a1 ha1K1 t (Finset.mem_sdiff.mpr ⟨htC, htS⟩) hat
              exact h2.trans (Finset.card_le_card hsub)
            have ha1_hit_23 : G.Adj a1 y2 ∨ G.Adj a1 y3 := by
              by_contra hno; push Not at hno
              have hsub : G.neighborFinset a1 ∩ K1 ⊆ {z1} := fun t ht => by
                have hat := (G.mem_neighborFinset a1 t).mp (Finset.mem_inter.mp ht).1
                have htK := (Finset.mem_inter.mp ht).2
                have hK1_eq5 : K1 = {b, a1, y2, y3, z1} := by
                  have hc5 : ({b, a1, y2, y3, z1} : Finset V).card = 5 := by
                    rw [Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> contradiction),
                        Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> contradiction),
                        Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> contradiction),
                        Finset.card_pair hz1_y3.symm]
                  exact (Finset.eq_of_subset_of_card_le (fun q hq => by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                    rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption) (by rw [hc5, hK1_5])).symm
                rw [hK1_eq5] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
                rcases htK with rfl | rfl | rfl | rfl | rfl
                · exact absurd hat.symm hba1_adj
                · exact absurd hat (G.loopless.irrefl _)
                · exact absurd hat hno.1
                · exact absurd hat hno.2
                · simp
              have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton z1); omega
            have hK1_eq5 : K1 = {b, a1, y2, y3, z1} := by
              have hc5 : ({b, a1, y2, y3, z1} : Finset V).card = 5 := by
                rw [Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl; exact hba1 rfl; exact hy2b rfl; exact hy3b rfl; exact hz1_b rfl),
                    Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl; exact hy2a1 rfl; exact hy3a1 rfl; exact hz1_a1 rfl),
                    Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl; exact hy23 rfl; exact hz1_y2 rfl),
                    Finset.card_pair hz1_y3.symm]
              exact (Finset.eq_of_subset_of_card_le (fun q hq => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption) (by rw [hc5, hK1_5])).symm
            rcases ha1_hit_23 with ha1y2 | ha1y3
            · refine hwin_s0_b_y y2 hy2K hy2b hby2 fun w hw hwb hwy => ?_
              rw [hK1_eq5] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl
              · exact absurd rfl hwb
              · exact Or.inr ha1y2.symm
              · exact absurd rfl hwy
              · exact Or.inl hby3
              · exact Or.inr hz1_hit_23.1.symm
            · refine hwin_s0_b_y y3 hy3K hy3b hby3 fun w hw hwb hwy => ?_
              rw [hK1_eq5] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl | rfl
              · exact absurd rfl hwb
              · exact Or.inr ha1y3.symm
              · exact Or.inl hby2
              · exact absurd rfl hwy
              · exact Or.inr hz1_hit_23.2.symm
    · by_cases hK0_4 : K0.card = 4
      · refine Or.inl ?_
        have hK1_4 : K1.card = 4 := by omega
        obtain ⟨_, hs'S, x, hxK0, hs'x⟩ := (hcomps K0 hK0_in).2.2.2.2
        have hx0s0 : G.Adj s0 x := (Finset.mem_singleton.mp (hs0_eq ▸ hs'S)) ▸ hs'x
        have hxC := (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hxK0)).1
        have hK0_cov : ∀ v ∈ K0, G.Adj s0 v ∨ G.Adj x v := fun v hv => by
          by_cases hvs0 : G.Adj s0 v
          · exact Or.inl hvs0
          · by_cases hvx : v = x
            · rw [hvx]; exact Or.inl hx0s0
            · right
              have h3 := hnot_hit_s0_deg K0 hK0_in v hv (hK0_notA v hv) hvs0
              have heq : G.neighborFinset v ∩ K0 = K0.erase v := Finset.eq_of_subset_of_card_le
                (fun t ht => Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ (G.mem_neighborFinset v t).mp (Finset.mem_inter.mp ht).1),
                  (Finset.mem_inter.mp ht).2⟩)
                (by rw [Finset.card_erase_of_mem hv, hK0_4]; exact h3)
              exact ((G.mem_neighborFinset v x).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨Ne.symm hvx, hxK0⟩)).1).symm
        have hex_y : ∃ y ∈ K1, G.Adj s0 y ∧ 2 ≤ (G.neighborFinset y ∩ K1).card := by
          by_contra hno; push Not at hno
          obtain ⟨_, hs'S1, y, hyK1, hs'y⟩ := (hcomps K1 hK1_in).2.2.2.2
          have hs0y : G.Adj s0 y := (Finset.mem_singleton.mp (hs0_eq ▸ hs'S1)) ▸ hs'y
          have hy_le1 : (G.neighborFinset y ∩ K1).card ≤ 1 := Nat.le_of_lt_succ (hno y hyK1 hs0y)
          have hy_pos : 1 ≤ (G.neighborFinset y ∩ K1).card := by
            obtain ⟨w, hw, hyw⟩ := Finset.exists_mem_ne (by omega : 1 < K1.card) y
            obtain ⟨z1, hz1K, hyz1⟩ := conn_ge2_exists_adj (hcomps K1 hK1_in).2.2.1 hyK1 hw hyw.symm
            exact Finset.card_pos.mpr ⟨z1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z1).mpr hyz1, hz1K⟩⟩
          have hy1 : (G.neighborFinset y ∩ K1).card = 1 := by omega
          obtain ⟨y1, hy1_eq⟩ := Finset.card_eq_one.mp hy1
          have hya1 : y = a1 := by
            by_contra hya1
            have := hhit_s0_deg K1 hK1_in y hyK1 (hK1_notA y hyK1 hya1)
            omega
          have hs0_K1_eq1 : ∀ v ∈ K1, v ≠ y → ¬ G.Adj s0 v := fun v hv hvy hsv => by
            have hv_le1 := Nat.le_of_lt_succ (hno v hv hsv)
            have hv_notA := hK1_notA v hv (hya1 ▸ hvy)
            have := hhit_s0_deg K1 hK1_in v hv hv_notA
            omega
          obtain ⟨z1, z2, hz12, hzer⟩ := Finset.card_eq_two.mp (by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(G.mem_neighborFinset y y1).mp (Finset.mem_inter.mp (hy1_eq ▸ Finset.mem_singleton_self y1)).1 |>.ne.symm,
              (Finset.mem_inter.mp (hy1_eq ▸ Finset.mem_singleton_self y1)).2⟩),
              Finset.card_erase_of_mem hyK1, hK1_4] : ((K1.erase y).erase y1).card = 2)
          have hz1_in : z1 ∈ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (hzer ▸ Finset.mem_insert_self z1 _)).2).2
          have hz1_y : z1 ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp (hzer ▸ Finset.mem_insert_self z1 _)).2).1
          have hz1_y1 : z1 ≠ y1 := (Finset.mem_erase.mp (hzer ▸ Finset.mem_insert_self z1 _)).1
          have hz1_no_y : ¬ G.Adj z1 y := fun hzy =>
            hz1_y1 (Finset.mem_singleton.mp (hy1_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z1).mpr hzy.symm, hz1_in⟩))
          have h3 := hnot_hit_s0_deg K1 hK1_in z1 hz1_in (hK1_notA z1 hz1_in (hya1 ▸ hz1_y)) (hs0_K1_eq1 z1 hz1_in hz1_y)
          have hsub : G.neighborFinset z1 ∩ K1 ⊆ (K1.erase z1).erase y := fun t ht =>
            Finset.mem_erase.mpr ⟨fun h => hz1_no_y (h ▸ (G.mem_neighborFinset z1 t).mp (Finset.mem_inter.mp ht).1),
              Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl z1) (h ▸ (G.mem_neighborFinset z1 t).mp (Finset.mem_inter.mp ht).1),
                (Finset.mem_inter.mp ht).2⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz1_y.symm, hyK1⟩), Finset.card_erase_of_mem hz1_in, hK1_4] at hc
          omega
        obtain ⟨y, hyK1, hs0y, hy2⟩ := hex_y
        have hyC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyK1)).1
        have hxy : x ≠ y := fun h => Finset.disjoint_left.mp h01_disj hxK0 (h ▸ hyK1)
        have hsub8 : K0 ∪ {s0} ∪ ({y} ∪ (G.neighborFinset y ∩ K1)) ⊆
            (G.neighborFinset x ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset y ∩ C1) := fun v hv => by
          rcases Finset.mem_union.mp hv with hv0S | hvy
          · rcases Finset.mem_union.mp hv0S with hv0 | hvS
            · rcases hK0_cov v hv0 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr h1, (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).1⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr h2, (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).1⟩))
            · rw [Finset.mem_singleton.mp hvS]
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x s0).mpr hx0s0.symm, hs0C⟩))
          · rcases Finset.mem_union.mp hvy with hvy' | hvN
            · rw [Finset.mem_singleton.mp hvy']
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 y).mpr hs0y, hyC⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvN).1,
                (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (Finset.mem_inter.mp hvN).2)).1⟩)
        have hy_notN : y ∉ G.neighborFinset y ∩ K1 := fun h =>
          (G.loopless.irrefl y) ((G.mem_neighborFinset y y).mp (Finset.mem_inter.mp h).1)
        have hs0_not0 : s0 ∉ K0 := fun h => (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 h)).2 hs0S
        have hdisj_yK : Disjoint (K0 ∪ {s0}) ({y} ∪ (G.neighborFinset y ∩ K1)) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          have hvK1 : v ∈ K1 := by
            rcases Finset.mem_union.mp hv2 with h1 | h2
            · rw [Finset.mem_singleton.mp h1]; exact hyK1
            · exact (Finset.mem_inter.mp h2).2
          rcases Finset.mem_union.mp hv1 with hv0 | hvS
          · exact Finset.disjoint_left.mp h01_disj hv0 hvK1
          · rw [Finset.mem_singleton.mp hvS] at hvK1
            exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hvK1)).2 hs0S
        exact ruleB_loc_of_sub hxC hs0C hyC hx0s0.symm hs0y hxy _ hsub8
          (by rw [if_pos (Or.inr (Or.inl hus0)), Finset.card_union_of_disjoint hdisj_yK,
                Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hs0_not0),
                Finset.singleton_union, Finset.card_insert_of_notMem hy_notN,
                Finset.card_singleton, hK0_4]; omega)
      · refine Or.inr ?_
        have hK1_3 : K1.card = 3 := by omega
        have hK0_5 : K0.card = 5 := by omega
        have hK1_er_s0 : ∀ v ∈ K1, v ≠ a1 → G.Adj s0 v := fun v hv hva1 => by
          by_contra hno
          have h3 := hnot_hit_s0_deg K1 hK1_in v hv (hK1_notA v hv hva1) hno
          have hsub : G.neighborFinset v ∩ K1 ⊆ K1.erase v := fun w hw =>
            Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1),
              (Finset.mem_inter.mp hw).2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv, hK1_3] at hc; omega
        obtain ⟨_, hs'S, y, hyK0, hs'y⟩ := (hcomps K0 hK0_in).2.2.2.2
        have hs0y : G.Adj s0 y := (Finset.mem_singleton.mp (hs0_eq ▸ hs'S)) ▸ hs'y
        have hyC := (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hyK0)).1
        have hy_ge2 := hhit_s0_deg K0 hK0_in y hyK0 (hK0_notA y hyK0)
        have hsub7 : {s0, a1} ∪ (K1.erase a1) ∪ ({y} ∪ (G.neighborFinset y ∩ K0)) ⊆
            (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) ∪ (G.neighborFinset y ∩ C1) := fun v hv => by
          rcases Finset.mem_union.mp hv with hv1A | hvy
          · rcases Finset.mem_union.mp hv1A with hvA | hv1
            · rw [← hA_eq] at hvA; exact Finset.mem_union_left _ (Finset.mem_union_left _ hvA)
            · have hvK1 := (Finset.mem_erase.mp hv1).2
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr (hK1_er_s0 v hvK1 (Finset.mem_erase.mp hv1).1),
                  (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hvK1)).1⟩))
          · rcases Finset.mem_union.mp hvy with hvy' | hvN
            · rw [Finset.mem_singleton.mp hvy']
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 y).mpr hs0y, hyC⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvN).1,
                (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (Finset.mem_inter.mp hvN).2)).1⟩)
        have hy_notN : y ∉ G.neighborFinset y ∩ K0 := fun h =>
          (G.loopless.irrefl y) ((G.mem_neighborFinset y y).mp (Finset.mem_inter.mp h).1)
        have hdisj_A_K1 : Disjoint {s0, a1} (K1.erase a1) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
          rcases hv1 with rfl | rfl
          · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (Finset.mem_erase.mp hv2).2)).2 hs0S
          · exact (Finset.mem_erase.mp hv2).1 rfl
        have hdisj_1_0 : Disjoint ({s0, a1} ∪ K1.erase a1) ({y} ∪ (G.neighborFinset y ∩ K0)) := by
          rw [Finset.disjoint_left]; intro v hv1 hv2
          have hvK0 : v ∈ K0 := by
            rcases Finset.mem_union.mp hv2 with h1 | h2
            · rw [Finset.mem_singleton.mp h1]; exact hyK0
            · exact (Finset.mem_inter.mp h2).2
          rcases Finset.mem_union.mp hv1 with hvA | hv1'
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
            rcases hvA with rfl | rfl
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hvK0)).2 hs0S
            · exact Finset.disjoint_left.mp h01_disj hvK0 ha1K1
          · exact Finset.disjoint_left.mp h01_disj hvK0 (Finset.mem_erase.mp hv1').2
        exact ruleC_loc_of_sub7 hs0C hyC hus0 hs0y _ hsub7
          (by rw [Finset.card_union_of_disjoint hdisj_1_0, Finset.card_union_of_disjoint hdisj_A_K1,
                Finset.singleton_union, Finset.card_insert_of_notMem hy_notN,
                Finset.card_pair ha1_ne.symm, Finset.card_erase_of_mem ha1K1, hK1_3]; omega)
  rw [hceq] at hKa1_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hKa1_in
  rcases hKa1_in with h1 | h1
  · exact h_wlog Kb Ka hKb_in hKa_in hKab.symm (h1 ▸ ha1_Ka1)
  · exact h_wlog Ka Kb hKa_in hKb_in hKab (h1 ▸ ha1_Ka1)

private lemma comp5_A2_B2_disj_stepA {G : SimpleGraph V} [DecidableRel G.Adj]
    (K1 A B1 : Finset V) (hK1_5 : K1.card = 5) (hA2 : A.card = 2) (hB1_2 : B1.card = 2)
    (hdeg2 : ∀ v ∈ K1, v ∈ A ∨ v ∈ B1 → 2 ≤ (G.neighborFinset v ∩ K1).card)
    (x u0 u1 v0 v1 : V) (hxK : x ∈ K1)
    (hu0A : u0 ∈ A) (hu1A : u1 ∈ A) (hv0B : v0 ∈ B1) (hv1B : v1 ∈ B1)
    (hu0K : u0 ∈ K1) (hu1K : u1 ∈ K1) (hv0K : v0 ∈ K1) (hv1K : v1 ∈ K1)
    (n_u01 : u0 ≠ u1) (n_u0v0 : u0 ≠ v0) (n_u0v1 : u0 ≠ v1) (n_u1v0 : u1 ≠ v0) (n_u1v1 : u1 ≠ v1) (n_v01 : v0 ≠ v1)
    (n_u0x : u0 ≠ x) (n_u1x : u1 ≠ x) (n_v0x : v0 ≠ x) (n_v1x : v1 ≠ x)
    (exu0 : G.Adj x u0) (exv0 : G.Adj x v0) (exv1 : G.Adj x v1) (exu1 : ¬ G.Adj x u1) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K1) ∧ p 0 ∈ A ∧ p 4 ∈ B1 ∧
      ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  have mk_K1 : ∀ q0 q1 q2 q3 q4 : V, q0 ∈ A → q4 ∈ B1 →
      q0 ∈ K1 → q1 ∈ K1 → q2 ∈ K1 → q3 ∈ K1 → q4 ∈ K1 →
      q0 ≠ q1 → q0 ≠ q2 → q0 ≠ q3 → q0 ≠ q4 → q1 ≠ q2 → q1 ≠ q3 → q1 ≠ q4 →
      q2 ≠ q3 → q2 ≠ q4 → q3 ≠ q4 →
      G.Adj q0 q1 → G.Adj q1 q2 → G.Adj q2 q3 → G.Adj q3 q4 →
      ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K1) ∧ p 0 ∈ A ∧ p 4 ∈ B1 ∧
        ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
    intro q0 q1 q2 q3 q4 hq0A hq4B hq0 hq1 hq2 hq3 hq4 n01 n02 n03 n04 n12 n13 n14 n23 n24 n34 e01 e12 e23 e34
    refine ⟨![q0, q1, q2, q3, q4], fun i j hij => ?_, fun i => by fin_cases i <;> assumption, hq0A, hq4B, fun i => by fin_cases i <;> simpa⟩
    fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first | rfl | exact absurd hij n01 | exact absurd hij.symm n01 | exact absurd hij n02 | exact absurd hij.symm n02 | exact absurd hij n03 | exact absurd hij.symm n03 | exact absurd hij n04 | exact absurd hij.symm n04 | exact absurd hij n12 | exact absurd hij.symm n12 | exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n14 | exact absurd hij.symm n14 | exact absurd hij n23 | exact absurd hij.symm n23 | exact absurd hij n24 | exact absurd hij.symm n24 | exact absurd hij n34 | exact absurd hij.symm n34
  have hK_u : K1 = {u1, x, u0, v0, v1} := (Finset.eq_of_subset_of_card_le (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> contradiction),
            Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> contradiction),
            Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> contradiction),
            Finset.card_pair n_v01, hK1_5])).symm
  have hu1_hit : ∀ q ∈ ({u0, v0, v1} : Finset V), ¬ G.Adj u1 q → ∀ t ∈ ({u0, v0, v1} : Finset V), t ≠ q → G.Adj u1 t := fun q hq hnq t ht htq => by
    by_contra hnt
    have h2_u1 := hdeg2 u1 hu1K (Or.inl hu1A)
    have hsub : G.neighborFinset u1 ∩ K1 ⊆ {r ∈ ({u0, v0, v1} : Finset V) | r ≠ q ∧ r ≠ t} := fun w hw => by
      have hu1w := (G.mem_neighborFinset u1 w).mp (Finset.mem_inter.mp hw).1
      have hwK := (Finset.mem_inter.mp hw).2
      rw [hK_u] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
      rcases hwK with rfl | rfl | rfl | rfl | rfl
      · exact absurd hu1w (G.loopless.irrefl _)
      · exact absurd hu1w.symm exu1
      all_goals exact Finset.mem_filter.mpr ⟨by simp, ⟨fun h => hnq (h ▸ hu1w), fun h => hnt (h ▸ hu1w)⟩⟩
    have hc := Finset.card_le_card hsub
    have hsub1 : {r ∈ ({u0, v0, v1} : Finset V) | r ≠ q ∧ r ≠ t} ⊆ (({u0, v0, v1} : Finset V).erase q).erase t := fun w hw =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.2, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).1⟩⟩
    have hc' := (hc.trans (Finset.card_le_card hsub1))
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htq, ht⟩), Finset.card_erase_of_mem hq,
        Finset.card_insert_of_notMem (by simp [n_u0v0, n_u0v1]), Finset.card_pair n_v01] at hc'
    omega
  by_cases eu1u0 : G.Adj u1 u0
  · by_cases ev01 : G.Adj v0 v1
    · exact mk_K1 u1 u0 x v0 v1 hu1A hv1B hu1K hu0K hxK hv0K hv1K n_u01.symm n_u1x n_u1v0 n_u1v1 n_u0x n_u0v0 n_u0v1 n_v0x.symm n_v1x.symm n_v01 eu1u0 exu0.symm exv0 ev01
    · have hv0_hitA : G.Adj v0 u0 ∨ G.Adj v0 u1 := by
        by_contra hno; push Not at hno
        have hv0_deg := hdeg2 v0 hv0K (Or.inr hv0B)
        have hsub : G.neighborFinset v0 ∩ K1 ⊆ {x} := fun t ht => by
          have hv0t := (G.mem_neighborFinset v0 t).mp (Finset.mem_inter.mp ht).1
          have htK := (Finset.mem_inter.mp ht).2
          rw [hK_u] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
          rcases htK with rfl | rfl | rfl | rfl | rfl
          · exact absurd hv0t hno.2
          · simp
          · exact absurd hv0t hno.1
          · exact absurd hv0t (G.loopless.irrefl _)
          · exact absurd hv0t ev01
        have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
      have hv1_hitA : G.Adj v1 u0 ∨ G.Adj v1 u1 := by
        by_contra hno; push Not at hno
        have hv1_deg := hdeg2 v1 hv1K (Or.inr hv1B)
        have hsub : G.neighborFinset v1 ∩ K1 ⊆ {x} := fun t ht => by
          have hv1t := (G.mem_neighborFinset v1 t).mp (Finset.mem_inter.mp ht).1
          have htK := (Finset.mem_inter.mp ht).2
          rw [hK_u] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
          rcases htK with rfl | rfl | rfl | rfl | rfl
          · exact absurd hv1t hno.2
          · simp
          · exact absurd hv1t hno.1
          · exact absurd hv1t.symm ev01
          · exact absurd hv1t (G.loopless.irrefl _)
        have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
      rcases hv0_hitA with ev0u0 | ev0u1
      · exact mk_K1 u1 u0 v0 x v1 hu1A hv1B hu1K hu0K hv0K hxK hv1K n_u01.symm n_u1v0 n_u1x n_u1v1 n_u0v0 n_u0x n_u0v1 n_v0x n_v01 n_v1x.symm eu1u0 ev0u0.symm exv0.symm exv1
      · rcases hv1_hitA with ev1u0 | ev1u1
        · exact mk_K1 u1 u0 v1 x v0 hu1A hv0B hu1K hu0K hv1K hxK hv0K n_u01.symm n_u1v1 n_u1x n_u1v0 n_u0v1 n_u0x n_u0v0 n_v1x n_v01.symm n_v0x.symm eu1u0 ev1u0.symm exv1.symm exv0
        · exact mk_K1 u0 u1 v0 x v1 hu0A hv1B hu0K hu1K hv0K hxK hv1K n_u01 n_u0v0 n_u0x n_u0v1 n_u1v0 n_u1x n_u1v1 n_v0x n_v01 n_v1x.symm eu1u0.symm ev0u1.symm exv0.symm exv1
  · have eu1v0 : G.Adj u1 v0 := hu1_hit u0 (by simp) eu1u0 v0 (by simp) n_u0v0.symm
    have eu1v1 : G.Adj u1 v1 := hu1_hit u0 (by simp) eu1u0 v1 (by simp) n_u0v1.symm
    have hu0_hit : G.Adj u0 v0 ∨ G.Adj u0 v1 := by
      by_contra hno; push Not at hno
      have h2_u0 := hdeg2 u0 hu0K (Or.inl hu0A)
      have hsub : G.neighborFinset u0 ∩ K1 ⊆ {x} := fun t ht => by
        have hu0t := (G.mem_neighborFinset u0 t).mp (Finset.mem_inter.mp ht).1
        have htK := (Finset.mem_inter.mp ht).2
        rw [hK_u] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
        rcases htK with rfl | rfl | rfl | rfl | rfl
        · exact absurd hu0t.symm eu1u0
        · simp
        · exact absurd hu0t (G.loopless.irrefl _)
        · exact absurd hu0t hno.1
        · exact absurd hu0t hno.2
      have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
    rcases hu0_hit with eu0v0 | eu0v1
    · exact mk_K1 u0 x v1 u1 v0 hu0A hv0B hu0K hxK hv1K hu1K hv0K n_u0x n_u0v1 n_u01 n_u0v0 n_v1x.symm n_u1x.symm n_v0x.symm n_u1v1.symm n_v01.symm n_u1v0 exu0.symm exv1 eu1v1.symm eu1v0
    · exact mk_K1 u0 x v0 u1 v1 hu0A hv1B hu0K hxK hv0K hu1K hv1K n_u0x n_u0v0 n_u01 n_u0v1 n_v0x.symm n_u1x.symm n_v1x.symm n_u1v0.symm n_v01 n_u1v1 exu0.symm exv0 eu1v0.symm eu1v1

private lemma comp5_A2_B2_disj_stepB {G : SimpleGraph V} [DecidableRel G.Adj]
    (K1 A B1 : Finset V) (hK1_5 : K1.card = 5) (hA2 : A.card = 2) (hB1_2 : B1.card = 2)
    (hdeg2 : ∀ v ∈ K1, v ∈ A ∨ v ∈ B1 → 2 ≤ (G.neighborFinset v ∩ K1).card)
    (x u0 u1 v0 v1 : V) (hxK : x ∈ K1)
    (hu0A : u0 ∈ A) (hu1A : u1 ∈ A) (hv0B : v0 ∈ B1) (hv1B : v1 ∈ B1)
    (hu0K : u0 ∈ K1) (hu1K : u1 ∈ K1) (hv0K : v0 ∈ K1) (hv1K : v1 ∈ K1)
    (n_u01 : u0 ≠ u1) (n_u0v0 : u0 ≠ v0) (n_u0v1 : u0 ≠ v1) (n_u1v0 : u1 ≠ v0) (n_u1v1 : u1 ≠ v1) (n_v01 : v0 ≠ v1)
    (n_u0x : u0 ≠ x) (n_u1x : u1 ≠ x) (n_v0x : v0 ≠ x) (n_v1x : v1 ≠ x)
    (exu0 : G.Adj x u0) (exu1 : G.Adj x u1) (exv0 : G.Adj x v0) (exv1 : ¬ G.Adj x v1) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K1) ∧ p 0 ∈ A ∧ p 4 ∈ B1 ∧
      ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  have mk_K1 : ∀ q0 q1 q2 q3 q4 : V, q0 ∈ A → q4 ∈ B1 →
      q0 ∈ K1 → q1 ∈ K1 → q2 ∈ K1 → q3 ∈ K1 → q4 ∈ K1 →
      q0 ≠ q1 → q0 ≠ q2 → q0 ≠ q3 → q0 ≠ q4 → q1 ≠ q2 → q1 ≠ q3 → q1 ≠ q4 →
      q2 ≠ q3 → q2 ≠ q4 → q3 ≠ q4 →
      G.Adj q0 q1 → G.Adj q1 q2 → G.Adj q2 q3 → G.Adj q3 q4 →
      ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K1) ∧ p 0 ∈ A ∧ p 4 ∈ B1 ∧
        ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
    intro q0 q1 q2 q3 q4 hq0A hq4B hq0 hq1 hq2 hq3 hq4 n01 n02 n03 n04 n12 n13 n14 n23 n24 n34 e01 e12 e23 e34
    refine ⟨![q0, q1, q2, q3, q4], fun i j hij => ?_, fun i => by fin_cases i <;> assumption, hq0A, hq4B, fun i => by fin_cases i <;> simpa⟩
    fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first | rfl | exact absurd hij n01 | exact absurd hij.symm n01 | exact absurd hij n02 | exact absurd hij.symm n02 | exact absurd hij n03 | exact absurd hij.symm n03 | exact absurd hij n04 | exact absurd hij.symm n04 | exact absurd hij n12 | exact absurd hij.symm n12 | exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n14 | exact absurd hij.symm n14 | exact absurd hij n23 | exact absurd hij.symm n23 | exact absurd hij n24 | exact absurd hij.symm n24 | exact absurd hij n34 | exact absurd hij.symm n34
  have hK_v : K1 = {v1, x, u0, u1, v0} := (Finset.eq_of_subset_of_card_le (fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (by rw [Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> contradiction),
            Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> contradiction),
            Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> contradiction),
            Finset.card_pair n_u1v0, hK1_5])).symm
  have hv1_hit : ∀ q ∈ ({u0, u1, v0} : Finset V), ¬ G.Adj v1 q → ∀ t ∈ ({u0, u1, v0} : Finset V), t ≠ q → G.Adj v1 t := fun q hq hnq t ht htq => by
    by_contra hnt
    have h2_v1 := hdeg2 v1 hv1K (Or.inr hv1B)
    have hsub : G.neighborFinset v1 ∩ K1 ⊆ {r ∈ ({u0, u1, v0} : Finset V) | r ≠ q ∧ r ≠ t} := fun w hw => by
      have hv1w := (G.mem_neighborFinset v1 w).mp (Finset.mem_inter.mp hw).1
      have hwK := (Finset.mem_inter.mp hw).2
      rw [hK_v] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
      rcases hwK with rfl | rfl | rfl | rfl | rfl
      · exact absurd hv1w (G.loopless.irrefl _)
      · exact absurd hv1w.symm exv1
      all_goals exact Finset.mem_filter.mpr ⟨by simp, ⟨fun h => hnq (h ▸ hv1w), fun h => hnt (h ▸ hv1w)⟩⟩
    have hc := Finset.card_le_card hsub
    have hsub1 : {r ∈ ({u0, u1, v0} : Finset V) | r ≠ q ∧ r ≠ t} ⊆ (({u0, u1, v0} : Finset V).erase q).erase t := fun w hw =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.2, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.1, (Finset.mem_filter.mp hw).1⟩⟩
    have hc' := (hc.trans (Finset.card_le_card hsub1))
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨htq, ht⟩), Finset.card_erase_of_mem hq,
        Finset.card_insert_of_notMem (by simp [n_u01, n_u0v0]), Finset.card_pair n_u1v0] at hc'
    omega
  by_cases ev10 : G.Adj v1 v0
  · by_cases eu01 : G.Adj u0 u1
    · exact mk_K1 u0 u1 x v0 v1 hu0A hv1B hu0K hu1K hxK hv0K hv1K n_u01 n_u0x n_u0v0 n_u0v1 n_u1x n_u1v0 n_u1v1 n_v0x.symm n_v1x.symm n_v01 eu01 exu1.symm exv0 ev10.symm
    · have hu0_hitB : G.Adj u0 v0 ∨ G.Adj u0 v1 := by
        by_contra hno; push Not at hno
        have h2_u0 := hdeg2 u0 hu0K (Or.inl hu0A)
        have hsub : G.neighborFinset u0 ∩ K1 ⊆ {x} := fun t ht => by
          have hu0t := (G.mem_neighborFinset u0 t).mp (Finset.mem_inter.mp ht).1
          have htK := (Finset.mem_inter.mp ht).2
          rw [hK_v] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
          rcases htK with rfl | rfl | rfl | rfl | rfl
          · exact absurd hu0t hno.2
          · simp
          · exact absurd hu0t (G.loopless.irrefl _)
          · exact absurd hu0t eu01
          · exact absurd hu0t hno.1
        have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
      have hu1_hitB : G.Adj u1 v0 ∨ G.Adj u1 v1 := by
        by_contra hno; push Not at hno
        have h2_u1 := hdeg2 u1 hu1K (Or.inl hu1A)
        have hsub : G.neighborFinset u1 ∩ K1 ⊆ {x} := fun t ht => by
          have hu1t := (G.mem_neighborFinset u1 t).mp (Finset.mem_inter.mp ht).1
          have htK := (Finset.mem_inter.mp ht).2
          rw [hK_v] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
          rcases htK with rfl | rfl | rfl | rfl | rfl
          · exact absurd hu1t hno.2
          · simp
          · exact absurd hu1t.symm eu01
          · exact absurd hu1t (G.loopless.irrefl _)
          · exact absurd hu1t hno.1
        have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
      rcases hu0_hitB with eu0v0 | eu0v1
      · exact mk_K1 u1 x u0 v0 v1 hu1A hv1B hu1K hxK hu0K hv0K hv1K n_u1x n_u01.symm n_u1v0 n_u1v1 n_u0x.symm n_v0x.symm n_v1x.symm n_u0v0 n_u0v1 n_v01 exu1.symm exu0 eu0v0 ev10.symm
      · rcases hu1_hitB with eu1v0 | eu1v1
        · exact mk_K1 u0 x u1 v0 v1 hu0A hv1B hu0K hxK hu1K hv0K hv1K n_u0x n_u01 n_u0v0 n_u0v1 n_u1x.symm n_v0x.symm n_v1x.symm n_u1v0 n_u1v1 n_v01 exu0.symm exu1 eu1v0 ev10.symm
        · exact mk_K1 u0 v1 u1 x v0 hu0A hv0B hu0K hv1K hu1K hxK hv0K n_u0v1 n_u01 n_u0x n_u0v0 n_u1v1.symm n_v1x n_v01.symm n_u1x n_u1v0 n_v0x.symm eu0v1 eu1v1.symm exu1.symm exv0
  · have ev1u0 : G.Adj v1 u0 := hv1_hit v0 (by simp) ev10 u0 (by simp) n_u0v0
    have ev1u1 : G.Adj v1 u1 := hv1_hit v0 (by simp) ev10 u1 (by simp) n_u1v0
    have hv0_hitA : G.Adj v0 u0 ∨ G.Adj v0 u1 := by
      by_contra hno; push Not at hno
      have h2_v0 := hdeg2 v0 hv0K (Or.inr hv0B)
      have hsub : G.neighborFinset v0 ∩ K1 ⊆ {x} := fun t ht => by
        have hv0t := (G.mem_neighborFinset v0 t).mp (Finset.mem_inter.mp ht).1
        have htK := (Finset.mem_inter.mp ht).2
        rw [hK_v] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
        rcases htK with rfl | rfl | rfl | rfl | rfl
        · exact absurd hv0t.symm ev10
        · simp
        · exact absurd hv0t hno.1
        · exact absurd hv0t hno.2
        · exact absurd hv0t (G.loopless.irrefl _)
      have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
    rcases hv0_hitA with ev0u0 | ev0u1
    · exact mk_K1 u1 x v0 u0 v1 hu1A hv1B hu1K hxK hv0K hu0K hv1K n_u1x n_u1v0 n_u01.symm n_u1v1 n_v0x.symm n_u0x.symm n_v1x.symm n_u0v0.symm n_v01 n_u0v1 exu1.symm exv0 ev0u0 ev1u0.symm
    · exact mk_K1 u0 x v0 u1 v1 hu0A hv1B hu0K hxK hv0K hu1K hv1K n_u0x n_u0v0 n_u01 n_u0v1 n_v0x.symm n_u1x.symm n_v1x.symm n_u1v0.symm n_v01 n_u1v1 exu0.symm exv0 ev0u1 ev1u1.symm

private lemma comp5_A2_B2_disj {G : SimpleGraph V} [DecidableRel G.Adj]
    (K1 A B1 : Finset V) (hK1_5 : K1.card = 5)
    (hA_sub : A ⊆ K1) (hA2 : A.card = 2)
    (hB_sub : B1 ⊆ K1) (hB1_2 : B1.card = 2)
    (hdisj : Disjoint A B1)
    (hdeg_all : ∀ v ∈ K1, (if v ∈ A ∨ v ∈ B1 then 2 else 3) ≤ (G.neighborFinset v ∩ K1).card) :
    ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K1) ∧ p 0 ∈ A ∧ p 4 ∈ B1 ∧
      ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
  classical
  obtain ⟨a0, a1, ha01, hA_eq2⟩ := Finset.card_eq_two.mp hA2
  obtain ⟨b, b', hbb', hB1_eq2⟩ := Finset.card_eq_two.mp hB1_2
  have ha0A : a0 ∈ A := by rw [hA_eq2]; simp
  have ha1A : a1 ∈ A := by rw [hA_eq2]; simp
  have hb_in : b ∈ B1 := by rw [hB1_eq2]; simp
  have hb'_in : b' ∈ B1 := by rw [hB1_eq2]; simp
  have ha0K := hA_sub ha0A; have ha1K := hA_sub ha1A
  have hbK := hB_sub hb_in; have hb'K := hB_sub hb'_in
  have ha0b : a0 ≠ b := fun h => Finset.disjoint_left.mp hdisj ha0A (h ▸ hb_in)
  have ha1b : a1 ≠ b := fun h => Finset.disjoint_left.mp hdisj ha1A (h ▸ hb_in)
  have ha0b' : a0 ≠ b' := fun h => Finset.disjoint_left.mp hdisj ha0A (h ▸ hb'_in)
  have ha1b' : a1 ≠ b' := fun h => Finset.disjoint_left.mp hdisj ha1A (h ▸ hb'_in)
  have hb'b : b' ≠ b := hbb'.symm
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb'b, Finset.mem_erase.mpr ⟨ha1b'.symm, Finset.mem_erase.mpr ⟨ha0b'.symm, hb'K⟩⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha1b.symm, Finset.mem_erase.mpr ⟨ha0b.symm, hbK⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha01.symm, ha1K⟩),
        Finset.card_erase_of_mem ha0K, hK1_5] : ((((K1.erase a0).erase a1).erase b).erase b').card = 1)
  have hx_er := hx_eq ▸ Finset.mem_singleton_self x
  have hxb' : x ≠ b' := (Finset.mem_erase.mp hx_er).1
  have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_er).2).1
  have hxa1 : x ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_er).2).2).1
  have hxa0 : x ≠ a0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_er).2).2).2).1
  have hxK : x ∈ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_er).2).2).2).2
  have hx_notAB : ¬ (x ∈ A ∨ x ∈ B1) := fun h => by
    rcases h with hxA | hxB
    · rw [hA_eq2] at hxA; simp only [Finset.mem_insert, Finset.mem_singleton] at hxA; rcases hxA with rfl | rfl <;> contradiction
    · rw [hB1_eq2] at hxB; simp only [Finset.mem_insert, Finset.mem_singleton] at hxB; rcases hxB with rfl | rfl <;> contradiction
  have hx3 : 3 ≤ (G.neighborFinset x ∩ K1).card := by
    have h := hdeg_all x hxK; rw [if_neg hx_notAB] at h; exact h
  have hdeg2 : ∀ v ∈ K1, v ∈ A ∨ v ∈ B1 → 2 ≤ (G.neighborFinset v ∩ K1).card := fun v hv hAB => by
    have h := hdeg_all v hv; rw [if_pos hAB] at h; exact h
  have hK1_eq5 : K1 = {a0, a1, b, b', x} := by
    have hc5 : ({a0, a1, b, b', x} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> contradiction),
          Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> contradiction),
          Finset.card_insert_of_notMem (fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> contradiction),
          Finset.card_pair hxb'.symm]
    exact (Finset.eq_of_subset_of_card_le (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption) (by rw [hc5, hK1_5])).symm
  have mk_K1 : ∀ q0 q1 q2 q3 q4 : V, q0 ∈ A → q4 ∈ B1 →
      q0 ∈ K1 → q1 ∈ K1 → q2 ∈ K1 → q3 ∈ K1 → q4 ∈ K1 →
      q0 ≠ q1 → q0 ≠ q2 → q0 ≠ q3 → q0 ≠ q4 → q1 ≠ q2 → q1 ≠ q3 → q1 ≠ q4 →
      q2 ≠ q3 → q2 ≠ q4 → q3 ≠ q4 →
      G.Adj q0 q1 → G.Adj q1 q2 → G.Adj q2 q3 → G.Adj q3 q4 →
      ∃ p : Fin 5 → V, Function.Injective p ∧ (∀ i, p i ∈ K1) ∧ p 0 ∈ A ∧ p 4 ∈ B1 ∧
        ∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ) := by
    intro q0 q1 q2 q3 q4 hq0A hq4B hq0 hq1 hq2 hq3 hq4 n01 n02 n03 n04 n12 n13 n14 n23 n24 n34 e01 e12 e23 e34
    refine ⟨![q0, q1, q2, q3, q4], fun i j hij => ?_, fun i => by fin_cases i <;> assumption, hq0A, hq4B, fun i => by fin_cases i <;> simpa⟩
    fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first | rfl | exact absurd hij n01 | exact absurd hij.symm n01 | exact absurd hij n02 | exact absurd hij.symm n02 | exact absurd hij n03 | exact absurd hij.symm n03 | exact absurd hij n04 | exact absurd hij.symm n04 | exact absurd hij n12 | exact absurd hij.symm n12 | exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n14 | exact absurd hij.symm n14 | exact absurd hij n23 | exact absurd hij.symm n23 | exact absurd hij n24 | exact absurd hij.symm n24 | exact absurd hij n34 | exact absurd hij.symm n34
  have hmiss_1 : ∀ v ∈ ({a0, a1, b, b'} : Finset V), ¬ G.Adj x v →
      ∀ w ∈ ({a0, a1, b, b'} : Finset V), w ≠ v → G.Adj x w := fun v hv hnv w hw hwv => by
    by_contra hnw
    have hsub : G.neighborFinset x ∩ K1 ⊆ ((K1.erase x).erase v).erase w := fun t ht => by
      have hxt := (G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht).1
      have htK := (Finset.mem_inter.mp ht).2
      exact Finset.mem_erase.mpr ⟨fun h => hnw (h ▸ hxt),
        Finset.mem_erase.mpr ⟨fun h => hnv (h ▸ hxt),
          Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl x) (h ▸ hxt), htK⟩⟩⟩
    have hvK : v ∈ K1 := by rw [hK1_eq5]; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; rcases hv with rfl | rfl | rfl | rfl <;> simp
    have hwK : w ∈ K1 := by rw [hK1_eq5]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; rcases hw with rfl | rfl | rfl | rfl <;> simp
    have hvx : v ≠ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl <;> [exact hxa0.symm; exact hxa1.symm; exact hxb.symm; exact hxb'.symm]
    have hwx : w ≠ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> [exact hxa0.symm; exact hxa1.symm; exact hxb.symm; exact hxb'.symm]
    have hc := Finset.card_le_card hsub
    have h1 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwx, hwK⟩⟩)
    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvx, hvK⟩)
    have h3' := Finset.card_erase_of_mem hxK
    omega
  by_cases exa0 : G.Adj x a0
  · by_cases exa1 : G.Adj x a1
    · by_cases exb : G.Adj x b
      · by_cases exb' : G.Adj x b'
        · have hb_hitA : G.Adj b b' ∨ G.Adj b a0 ∨ G.Adj b a1 := by
            by_contra hno; push Not at hno
            have h2_b := hdeg2 b hbK (Or.inr hb_in)
            have hsub : G.neighborFinset b ∩ K1 ⊆ {x} := fun t ht => by
              have hbt := (G.mem_neighborFinset b t).mp (Finset.mem_inter.mp ht).1
              have htK := (Finset.mem_inter.mp ht).2
              rw [hK1_eq5] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
              rcases htK with rfl | rfl | rfl | rfl | rfl
              · exact absurd hbt hno.2.1
              · exact absurd hbt hno.2.2
              · exact absurd hbt (G.loopless.irrefl _)
              · exact absurd hbt hno.1
              · simp
            have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
          rcases hb_hitA with ebb' | hba0 | hba1
          · by_cases ea01 : G.Adj a0 a1
            · exact mk_K1 a0 a1 x b b' ha0A hb'_in ha0K ha1K hxK hbK hb'K ha01 hxa0.symm ha0b ha0b' hxa1.symm ha1b ha1b' hxb hxb' hb'b.symm ea01 exa1.symm exb ebb'
            · have ha0_hit : G.Adj a0 b ∨ G.Adj a0 b' := by
                by_contra hno; push Not at hno
                have h2_a0 := hdeg2 a0 ha0K (Or.inl ha0A)
                have hsub : G.neighborFinset a0 ∩ K1 ⊆ {x} := fun t ht => by
                  have ha0t := (G.mem_neighborFinset a0 t).mp (Finset.mem_inter.mp ht).1
                  have htK := (Finset.mem_inter.mp ht).2
                  rw [hK1_eq5] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
                  rcases htK with rfl | rfl | rfl | rfl | rfl
                  · exact absurd ha0t (G.loopless.irrefl _)
                  · exact absurd ha0t ea01
                  · exact absurd ha0t hno.1
                  · exact absurd ha0t hno.2
                  · simp
                have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
              rcases ha0_hit with ha0b_e | ha0b'_e
              · exact mk_K1 a1 x a0 b b' ha1A hb'_in ha1K hxK ha0K hbK hb'K hxa1.symm ha01.symm ha1b ha1b' hxa0 hxb hxb' ha0b ha0b' hb'b.symm exa1.symm exa0 ha0b_e ebb'
              · exact mk_K1 a1 x a0 b' b ha1A hb_in ha1K hxK ha0K hb'K hbK hxa1.symm ha01.symm ha1b' ha1b hxa0 hxb' hxb ha0b' ha0b hb'b exa1.symm exa0 ha0b'_e ebb'.symm
          · have hb'_hit : G.Adj b' a0 ∨ G.Adj b' a1 ∨ G.Adj b' b := by
              by_contra hno; push Not at hno
              have h2_b' := hdeg2 b' hb'K (Or.inr hb'_in)
              have hsub : G.neighborFinset b' ∩ K1 ⊆ {x} := fun t ht => by
                have hb't := (G.mem_neighborFinset b' t).mp (Finset.mem_inter.mp ht).1
                have htK := (Finset.mem_inter.mp ht).2
                rw [hK1_eq5] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
                rcases htK with rfl | rfl | rfl | rfl | rfl
                · exact absurd hb't hno.1
                · exact absurd hb't hno.2.1
                · exact absurd hb't hno.2.2
                · exact absurd hb't (G.loopless.irrefl _)
                · simp
              have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
            rcases hb'_hit with hb'a0 | hb'a1 | hb'b_e
            · exact mk_K1 a1 x b a0 b' ha1A hb'_in ha1K hxK hbK ha0K hb'K hxa1.symm ha1b ha01.symm ha1b' hxb hxa0 hxb' ha0b.symm hb'b.symm ha0b' exa1.symm exb hba0 hb'a0.symm
            · exact mk_K1 a0 b x a1 b' ha0A hb'_in ha0K hbK hxK ha1K hb'K ha0b hxa0.symm ha01 ha0b' hxb.symm ha1b.symm hb'b.symm hxa1 hxb' ha1b' hba0.symm exb.symm exa1 hb'a1.symm
            · exact mk_K1 a1 x a0 b b' ha1A hb'_in ha1K hxK ha0K hbK hb'K hxa1.symm ha01.symm ha1b ha1b' hxa0 hxb hxb' ha0b ha0b' hb'b.symm exa1.symm exa0 hba0.symm hb'b_e.symm
          · have hb'_hit : G.Adj b' a0 ∨ G.Adj b' a1 ∨ G.Adj b' b := by
              by_contra hno; push Not at hno
              have h2_b' := hdeg2 b' hb'K (Or.inr hb'_in)
              have hsub : G.neighborFinset b' ∩ K1 ⊆ {x} := fun t ht => by
                have hb't := (G.mem_neighborFinset b' t).mp (Finset.mem_inter.mp ht).1
                have htK := (Finset.mem_inter.mp ht).2
                rw [hK1_eq5] at htK; simp only [Finset.mem_insert, Finset.mem_singleton] at htK
                rcases htK with rfl | rfl | rfl | rfl | rfl
                · exact absurd hb't hno.1
                · exact absurd hb't hno.2.1
                · exact absurd hb't hno.2.2
                · exact absurd hb't (G.loopless.irrefl _)
                · simp
              have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
            rcases hb'_hit with hb'a0 | hb'a1 | hb'b_e
            · exact mk_K1 a1 b x a0 b' ha1A hb'_in ha1K hbK hxK ha0K hb'K ha1b hxa1.symm ha01.symm ha1b' hxb.symm ha0b.symm hb'b.symm hxa0 hxb' ha0b' hba1.symm exb.symm exa0 hb'a0.symm
            · exact mk_K1 a0 x b a1 b' ha0A hb'_in ha0K hxK hbK ha1K hb'K hxa0.symm ha0b ha01 ha0b' hxb hxa1 hxb' ha1b.symm hb'b.symm ha1b' exa0.symm exb hba1 hb'a1.symm
            · exact mk_K1 a0 x a1 b b' ha0A hb'_in ha0K hxK ha1K hbK hb'K hxa0.symm ha01 ha0b ha0b' hxa1 hxb hxb' ha1b ha1b' hb'b.symm exa0.symm exa1 hba1.symm hb'b_e.symm
        · exact comp5_A2_B2_disj_stepB K1 A B1 hK1_5 hA2 hB1_2 hdeg2 x a0 a1 b b' hxK ha0A ha1A hb_in hb'_in ha0K ha1K hbK hb'K ha01 ha0b ha0b' ha1b ha1b' hb'b.symm hxa0.symm hxa1.symm hxb.symm hxb'.symm exa0 exa1 exb exb'
      · have exb' := hmiss_1 b (by simp) exb b' (by simp) hb'b
        exact comp5_A2_B2_disj_stepB K1 A B1 hK1_5 hA2 hB1_2 hdeg2 x a0 a1 b' b hxK ha0A ha1A hb'_in hb_in ha0K ha1K hb'K hbK ha01 ha0b' ha0b ha1b' ha1b hb'b hxa0.symm hxa1.symm hxb'.symm hxb.symm exa0 exa1 exb' exb
    · have exb := hmiss_1 a1 (by simp) exa1 b (by simp) ha1b.symm
      have exb' := hmiss_1 a1 (by simp) exa1 b' (by simp) ha1b'.symm
      exact comp5_A2_B2_disj_stepA K1 A B1 hK1_5 hA2 hB1_2 hdeg2 x a0 a1 b b' hxK ha0A ha1A hb_in hb'_in ha0K ha1K hbK hb'K ha01 ha0b ha0b' ha1b ha1b' hb'b.symm hxa0.symm hxa1.symm hxb.symm hxb'.symm exa0 exb exb' exa1
  · have exa1 := hmiss_1 a0 (by simp) exa0 a1 (by simp) ha01.symm
    have exb := hmiss_1 a0 (by simp) exa0 b (by simp) ha0b.symm
    have exb' := hmiss_1 a0 (by simp) exa0 b' (by simp) ha0b'.symm
    exact comp5_A2_B2_disj_stepA K1 A B1 hK1_5 hA2 hB1_2 hdeg2 x a1 a0 b b' hxK ha1A ha0A hb_in hb'_in ha1K ha0K hbK hb'K ha01.symm ha1b ha1b' ha0b ha0b' hb'b.symm hxa1.symm hxa0.symm hxb.symm hxb'.symm exa1 exb exb' exa0

private lemma h11k_k1 {G : SimpleGraph V} [DecidableRel G.Adj]
    {z u : V} {C1 S : Finset V} (hres : ResidHyps G z u C1) (hC1 : C1.card = 9)
    (hSsub : S ⊆ C1) (hS1 : S.card = 1)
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
  classical
  by_cases hc3 : 3 ≤ comps.card
  · exact absurd (h11k_k1_ge3 hres hSsub hS1 hA2 comps hcomps hdisj hsum hc3) id
  · have hc2 : comps.card = 2 := by omega
    obtain ⟨s0, hs0_eq⟩ := Finset.card_eq_one.mp hS1
    have hs0S : s0 ∈ S := hs0_eq ▸ Finset.mem_singleton_self s0
    have hs0C := hSsub hs0S
    let A := G.neighborFinset u ∩ C1
    by_cases hs0A : s0 ∈ A
    · exact h11k_k1_s0_inA hres hC1 hSsub hS1 hA2 comps hcomps hdisj hbiU hc2 hs0_eq hs0A
    · have hA_subF : A ⊆ C1 \ S := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.inter_subset_right hv, fun h =>
          hs0A ((Finset.mem_singleton.mp (hs0_eq ▸ h)) ▸ hv)⟩
      obtain ⟨Ka, Kb, hKab, hceq⟩ := Finset.card_eq_two.mp hc2
      have hKa_in : Ka ∈ comps := by rw [hceq]; simp
      have hKb_in : Kb ∈ comps := by rw [hceq]; simp
      have hge2 := k1_comp_ge2 hres hS1 comps hcomps
      have hKa_2 := hge2 Ka hKa_in; have hKb_2 := hge2 Kb hKb_in
      have hsum8 : Ka.card + Kb.card = 8 := by
        have h : ∑ K ∈ comps, K.card = 8 := by omega
        rw [hceq, Finset.sum_pair hKab] at h; exact h
      have hK01_eqF : ∀ K0 K1 : Finset V, K0 ∈ comps → K1 ∈ comps → K0 ≠ K1 → K0 ∪ K1 = C1 \ S := by
        intro K0 K1 h0 h1 h01
        have hceq' : comps = {K0, K1} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩)
          (by rw [Finset.card_pair h01, hc2])).symm
        rw [← hbiU, hceq']; ext v; simp [Finset.mem_union]
      have hK_hitS_nonempty : ∀ K ∈ comps, (G.neighborFinset s0 ∩ K).Nonempty := fun K hK => by
        obtain ⟨s', hs'S, y, hyK, hs'y⟩ := (hcomps K hK).2.2.2.2
        exact ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 y).mpr ((Finset.mem_singleton.mp (hs0_eq ▸ hs'S)) ▸ hs'y), hyK⟩⟩
      have hK_deg_split : ∀ K ∈ comps, ∀ v ∈ K,
          (if v ∈ A then 2 else 3) ≤ (G.neighborFinset v ∩ K).card + (if v ∈ G.neighborFinset s0 ∩ K then 1 else 0) := by
        intro K hK v hv
        have hvC := (Finset.mem_sdiff.mp ((hcomps K hK).1 hv)).1
        have hbd := resid_degC_bounds hres hvC; dsimp [degC] at hbd
        have hsub : G.neighborFinset v ∩ C1 ⊆ (G.neighborFinset v ∩ K) ∪ (G.neighborFinset v ∩ S) := fun w hw => by
          have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
          have hwC := (Finset.mem_inter.mp hw).2
          by_cases hwS : w ∈ S
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwS⟩)
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
              (hcomps K hK).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hS_le : (G.neighborFinset v ∩ S).card ≤ (if v ∈ G.neighborFinset s0 ∩ K then 1 else 0) := by
          split_ifs with hvB
          · exact (Finset.card_le_card Finset.inter_subset_right).trans_eq hS1
          · have h0 : G.neighborFinset v ∩ S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw => by
              have hwS : w = s0 := Finset.mem_singleton.mp (hs0_eq ▸ (Finset.mem_inter.mp hw).2)
              exact hvB (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr
                (hwS ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).symm, hv⟩)
            rw [h0, Finset.card_empty]
        by_cases hvA : v ∈ A
        · rw [if_pos hvA]; have := hbd.1; omega
        · rw [if_neg hvA]; have := hbd.2.2.1 hvA; omega
      -- Case 1: `(2, 6)`
      have h26 : ∀ K0 K1 : Finset V, K0 ∈ comps → K1 ∈ comps → K0 ≠ K1 →
          K0.card = 2 → K1.card = 6 → RuleB_loc G u C1 ∨ RuleC_loc G u C1 := by
        intro K0 K1 hK0_in hK1_in h01 hK0_2 hK1_6
        have hK0_eqA : K0 = A := Finset.eq_of_subset_of_card_le (k1_size2_in_A hres hS1 comps hcomps K0 hK0_in hK0_2)
          (by rw [hK0_2, hA2])
        have hK1_noA : ∀ v ∈ K1, v ∉ A := fun v hv hvA =>
          Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01) (hK0_eqA.symm ▸ hvA) hv
        let B1 := G.neighborFinset s0 ∩ K1
        have hB1_sub : B1 ⊆ K1 := Finset.inter_subset_right
        have hB1_ne : B1.Nonempty := hK_hitS_nonempty K1 hK1_in
        by_cases hB1_4 : 4 ≤ B1.card
        · refine Or.inr ?_
          obtain ⟨a0, ha0_in⟩ := hK_hitS_nonempty K0 hK0_in
          have ha0K0 := (Finset.mem_inter.mp ha0_in).2
          have hs0a0 : G.Adj s0 a0 := (G.mem_neighborFinset s0 a0).mp (Finset.mem_inter.mp ha0_in).1
          have ha0A : a0 ∈ A := hK0_eqA ▸ ha0K0
          have ha0C := (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 ha0K0)).1
          have hdisj1 : Disjoint K0 {s0} := Finset.disjoint_singleton_right.mpr
            (fun h => (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 h)).2 hs0S)
          have hdisj2 : Disjoint (K0 ∪ {s0}) B1 := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hvK1 := hB1_sub hv2
            rcases Finset.mem_union.mp hv1 with hv0 | hvS
            · exact Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01) hv0 hvK1
            · rw [Finset.mem_singleton.mp hvS] at hvK1
              exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hvK1)).2 hs0S
          have hsub7 : (K0 ∪ {s0}) ∪ B1 ⊆
              (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset a0 ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) := fun v hv => by
            rcases Finset.mem_union.mp hv with hv0S | hvB
            · rcases Finset.mem_union.mp hv0S with hv0 | hvS
              · rw [hK0_eqA] at hv0; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv0)
              · rw [Finset.mem_singleton.mp hvS]
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 s0).mpr hs0a0.symm, hs0C⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvB).1,
                (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hB1_sub hvB))).1⟩)
          exact ruleC_loc_of_sub7 ha0C hs0C ((G.mem_neighborFinset u a0).mp (Finset.mem_inter.mp ha0A).1)
            hs0a0.symm _ hsub7
            (by rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
                  Finset.card_singleton, hK0_2]; omega)
        · exfalso
          have hB1_le3 : B1.card ≤ 3 := by omega
          have hdeg6 : ∀ v ∈ K1, (if v ∈ B1 then 2 else 3) ≤ (G.neighborFinset v ∩ K1).card := fun v hv => by
            have h := hK_deg_split K1 hK1_in v hv
            rw [if_neg (hK1_noA v hv)] at h
            by_cases hvB : v ∈ B1
            · rw [if_pos hvB] at h ⊢; omega
            · rw [if_neg hvB] at h ⊢; omega
          obtain ⟨p, hpinj, hpmem, hp0B, hpadj⟩ := comp6_ham_from_B K1 B1 hK1_6 (hcomps K1 hK1_in).2.2.1 hB1_sub hB1_ne hB1_le3 hdeg6
          obtain ⟨a1, ha1_in⟩ := hK_hitS_nonempty K0 hK0_in
          have ha1K0 := (Finset.mem_inter.mp ha1_in).2
          have hs0a1 : G.Adj s0 a1 := (G.mem_neighborFinset s0 a1).mp (Finset.mem_inter.mp ha1_in).1
          obtain ⟨a0, ha0K0, ha01⟩ := Finset.exists_mem_ne (by omega : 1 < K0.card) a1
          have ha0a1 : G.Adj a0 a1 := by
            obtain ⟨w, hwK, ha0w⟩ := conn_ge2_exists_adj (hcomps K0 hK0_in).2.2.1 ha0K0 ha1K0 ha01
            have hK0_eq2 : K0 = {a0, a1} := (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨ha0K0, Finset.singleton_subset_iff.mpr ha1K0⟩)
              (by rw [Finset.card_pair ha01, hK0_2])).symm
            rw [hK0_eq2] at hwK; simp only [Finset.mem_insert, Finset.mem_singleton] at hwK
            rcases hwK with rfl | rfl
            · exact absurd ha0w (G.loopless.irrefl _)
            · exact ha0w
          have hK0_eq2 : K0 = {a0, a1} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨ha0K0, Finset.singleton_subset_iff.mpr ha1K0⟩)
            (by rw [Finset.card_pair ha01, hK0_2])).symm
          have hK1_cov : ∀ v ∈ K1, ∃ i : Fin 6, p i = v := fun v hv => by
            have hsub : Finset.univ.image p ⊆ K1 := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hpmem i
            have hu6 : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
            have heq : Finset.univ.image p = K1 := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_image_of_injective _ hpinj, hu6, hK1_6])
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (heq ▸ hv); exact ⟨i, rfl⟩
          let g : Fin 9 → V := ![a0, a1, s0, p 0, p 1, p 2, p 3, p 4, p 5]
          have hmem : ∀ i : Fin 9, g i ∈ C1 := fun i => by
            fin_cases i
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 ha0K0)).1
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 ha1K0)).1
            · exact hs0C
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hpmem 0))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hpmem 1))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hpmem 2))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hpmem 3))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hpmem 4))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hpmem 5))).1
          have hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v := fun v hv => by
            by_cases hvS : v ∈ S
            · rw [hs0_eq] at hvS; exact ⟨2, (Finset.mem_singleton.mp hvS).symm⟩
            · have hvF := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
              rcases Finset.mem_union.mp (hK01_eqF K0 K1 hK0_in hK1_in h01 ▸ hvF) with hv0 | hv1
              · rw [hK0_eq2] at hv0; simp only [Finset.mem_insert, Finset.mem_singleton] at hv0
                rcases hv0 with rfl | rfl
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
              · obtain ⟨i, hi⟩ := hK1_cov v hv1
                fin_cases i
                · exact ⟨3, hi⟩
                · exact ⟨4, hi⟩
                · exact ⟨5, hi⟩
                · exact ⟨6, hi⟩
                · exact ⟨7, hi⟩
                · exact ⟨8, hi⟩
          have hu0 : G.Adj u (g 0) := (G.mem_neighborFinset u a0).mp (Finset.mem_inter.mp (hK0_eqA ▸ ha0K0)).1
          have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := fun i => by
            fin_cases i
            · exact ha0a1
            · exact hs0a1.symm
            · exact (G.mem_neighborFinset s0 (p 0)).mp (Finset.mem_inter.mp hp0B).1
            · exact hpadj 0
            · exact hpadj 1
            · exact hpadj 2
            · exact hpadj 3
            · exact hpadj 4
          exact hnoHam (hamPath9_of_cover hC1 g hmem hcov hu0 hadj)
      -- Case 2: `(3, 5)`
      have h35 : ∀ K0 K1 : Finset V, K0 ∈ comps → K1 ∈ comps → K0 ≠ K1 →
          K0.card = 3 → K1.card = 5 → RuleB_loc G u C1 ∨ RuleC_loc G u C1 := by
        intro K0 K1 hK0_in hK1_in h01 hK0_3 hK1_5
        by_cases hAK0 : (A ∩ K0).Nonempty
        · exfalso
          let A0 := A ∩ K0
          let B0 := G.neighborFinset s0 ∩ K0
          have hB0_ne := hK_hitS_nonempty K0 hK0_in
          have hAB0_ge2 : 2 ≤ (A0 ∪ B0).card := by
            have hrem : (K0 \ A0).card = 3 - A0.card := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hK0_3]
            have hA0_le2 : A0.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hA2
            have hsub_B0 : K0 \ A0 ⊆ B0 := fun v hv => by
              have hvK := (Finset.mem_sdiff.mp hv).1
              have hv_notA : v ∉ A := fun hvA => (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨hvA, hvK⟩)
              by_contra hvB
              have h := hK_deg_split K0 hK0_in v hvK
              rw [if_neg hv_notA, if_neg hvB] at h
              have hle2 : (G.neighborFinset v ∩ K0).card ≤ 2 := by
                have hsub_er : G.neighborFinset v ∩ K0 ⊆ K0.erase v := fun w hw => Finset.mem_erase.mpr ⟨fun h' => by
                  have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
                  rw [h'] at hvw; exact (G.loopless.irrefl v) hvw,
                  (Finset.mem_inter.mp hw).2⟩
                have hc := Finset.card_le_card hsub_er
                rw [Finset.card_erase_of_mem hvK, hK0_3] at hc; exact hc
              omega
            by_cases hA0_1 : A0.card = 1
            · obtain ⟨x, hx_in⟩ := Finset.card_pos.mp (by omega : 0 < (K0 \ A0).card)
              obtain ⟨y, hy_in, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < (K0 \ A0).card) x
              have hpair : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy.symm
              exact hpair ▸ Finset.card_le_card
                (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (hsub_B0 hx_in),
                  Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (hsub_B0 hy_in))⟩)
            · have hA0_2 : A0.card = 2 := by
                have hpos : 0 < A0.card := Finset.card_pos.mpr hAK0
                have hle : A0.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hA2
                omega
              exact hA0_2 ▸ Finset.card_le_card Finset.subset_union_left
          obtain ⟨p0, hp0inj, hp0mem, hp0A, hp0B, hp0adj⟩ :=
            comp3_ham_AB K0 A0 B0 hK0_3 (hcomps K0 hK0_in).2.2.1 Finset.inter_subset_right Finset.inter_subset_right
              hAK0 hB0_ne hAB0_ge2 (fun v hv => by
                have h := hK_deg_split K0 hK0_in v hv
                by_cases hvA : v ∈ A0 <;> by_cases hvB : v ∈ B0
                · have hvB' : v ∈ G.neighborFinset s0 ∩ K0 := hvB
                  rw [if_pos hvA, if_pos hvB]; rw [if_pos (Finset.mem_inter.mp hvA).1, if_pos hvB'] at h; omega
                · have hvB' : v ∉ G.neighborFinset s0 ∩ K0 := hvB
                  rw [if_pos hvA, if_neg hvB]; rw [if_pos (Finset.mem_inter.mp hvA).1, if_neg hvB'] at h; omega
                · have hvB' : v ∈ G.neighborFinset s0 ∩ K0 := hvB
                  rw [if_neg hvA, if_pos hvB]; rw [if_neg (fun hA => hvA (Finset.mem_inter.mpr ⟨hA, hv⟩)), if_pos hvB'] at h; omega
                · have hvB' : v ∉ G.neighborFinset s0 ∩ K0 := hvB
                  rw [if_neg hvA, if_neg hvB]; rw [if_neg (fun hA => hvA (Finset.mem_inter.mpr ⟨hA, hv⟩)), if_neg hvB'] at h; omega)
          have hAK1 : (A ∩ K1).card ≤ 1 := by
            obtain ⟨a0, ha0⟩ := hAK0
            have ha0_not : a0 ∉ A ∩ K1 := fun h => Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01)
              (Finset.mem_inter.mp ha0).2 (Finset.mem_inter.mp h).2
            have hsub : insert a0 (A ∩ K1) ⊆ A := Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp ha0).1, Finset.inter_subset_left⟩
            have hc := (Finset.card_le_card hsub).trans_eq hA2
            rw [Finset.card_insert_of_notMem ha0_not] at hc; omega
          let B1 := G.neighborFinset s0 ∩ K1
          have hB1_ne := hK_hitS_nonempty K1 hK1_in
          obtain ⟨p1, hp1inj, hp1mem, hp1B, hp1adj⟩ :=
            comp5_ham_from_B K1 A B1 hK1_5 (hcomps K1 hK1_in).2.2.1 hAK1 Finset.inter_subset_right hB1_ne (hK_deg_split K1 hK1_in)
          have hK0_cov : ∀ v ∈ K0, ∃ i : Fin 3, p0 i = v := fun v hv => by
            have hsub : Finset.univ.image p0 ⊆ K0 := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hp0mem i
            have hu3 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
            have heq : Finset.univ.image p0 = K0 := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_image_of_injective _ hp0inj, hu3, hK0_3])
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (heq ▸ hv); exact ⟨i, rfl⟩
          have hK1_cov : ∀ v ∈ K1, ∃ i : Fin 5, p1 i = v := fun v hv => by
            have hsub : Finset.univ.image p1 ⊆ K1 := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hp1mem i
            have hu5 : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
            have heq : Finset.univ.image p1 = K1 := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_image_of_injective _ hp1inj, hu5, hK1_5])
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (heq ▸ hv); exact ⟨i, rfl⟩
          let g : Fin 9 → V := ![p0 0, p0 1, p0 2, s0, p1 0, p1 1, p1 2, p1 3, p1 4]
          have hmem : ∀ i : Fin 9, g i ∈ C1 := fun i => by
            fin_cases i
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hp0mem 0))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hp0mem 1))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hp0mem 2))).1
            · exact hs0C
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 0))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 1))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 2))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 3))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 4))).1
          have hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v := fun v hv => by
            by_cases hvS : v ∈ S
            · rw [hs0_eq] at hvS; exact ⟨3, (Finset.mem_singleton.mp hvS).symm⟩
            · have hvF := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
              rcases Finset.mem_union.mp (hK01_eqF K0 K1 hK0_in hK1_in h01 ▸ hvF) with hv0 | hv1
              · obtain ⟨i, hi⟩ := hK0_cov v hv0
                fin_cases i
                · exact ⟨0, hi⟩
                · exact ⟨1, hi⟩
                · exact ⟨2, hi⟩
              · obtain ⟨i, hi⟩ := hK1_cov v hv1
                fin_cases i
                · exact ⟨4, hi⟩
                · exact ⟨5, hi⟩
                · exact ⟨6, hi⟩
                · exact ⟨7, hi⟩
                · exact ⟨8, hi⟩
          have hu0 : G.Adj u (g 0) := (G.mem_neighborFinset u (p0 0)).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hp0A).1).1
          have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := fun i => by
            fin_cases i
            · exact hp0adj 0
            · exact hp0adj 1
            · exact ((G.mem_neighborFinset s0 (p0 2)).mp (Finset.mem_inter.mp hp0B).1).symm
            · exact (G.mem_neighborFinset s0 (p1 0)).mp (Finset.mem_inter.mp hp1B).1
            · exact hp1adj 0
            · exact hp1adj 1
            · exact hp1adj 2
            · exact hp1adj 3
          exact hnoHam (hamPath9_of_cover hC1 g hmem hcov hu0 hadj)
        · have hA_sub_K1 : A ⊆ K1 := fun v hv => by
            rcases Finset.mem_union.mp (hK01_eqF K0 K1 hK0_in hK1_in h01 ▸ hA_subF hv) with hv0 | hv1
            · exact absurd ⟨v, Finset.mem_inter.mpr ⟨hv, hv0⟩⟩ hAK0
            · exact hv1
          have hK0_noA : ∀ v ∈ K0, v ∉ A := fun v hv hvA => hAK0 ⟨v, Finset.mem_inter.mpr ⟨hvA, hv⟩⟩
          have hK0_all_s0 : K0 ⊆ G.neighborFinset s0 ∩ K0 := fun v hv => by
            by_contra hvB
            have h := hK_deg_split K0 hK0_in v hv
            rw [if_neg (hK0_noA v hv), if_neg hvB] at h
            have hsub_er : G.neighborFinset v ∩ K0 ⊆ K0.erase v := fun w hw => Finset.mem_erase.mpr ⟨fun h' => by
              have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
              rw [h'] at hvw; exact (G.loopless.irrefl v) hvw,
              (Finset.mem_inter.mp hw).2⟩
            have hc := Finset.card_le_card hsub_er
            rw [Finset.card_erase_of_mem hv, hK0_3] at hc; omega
          have hK0_path : ∃ q : Fin 3 → V, Function.Injective q ∧ (∀ i, q i ∈ K0) ∧
              ∀ i : Fin 2, G.Adj (q i.castSucc) (q i.succ) := by
            obtain ⟨x0, x1, x2, hx01, hx02, hx12, hK0_eq⟩ := Finset.card_eq_three.mp hK0_3
            have hx0 : x0 ∈ K0 := by rw [hK0_eq]; simp
            have hx1 : x1 ∈ K0 := by rw [hK0_eq]; simp
            have hx2 : x2 ∈ K0 := by rw [hK0_eq]; simp
            have mk3' : ∀ p0 p1 p2 : V, p0 ∈ K0 → p1 ∈ K0 → p2 ∈ K0 →
                p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 → G.Adj p0 p1 → G.Adj p1 p2 →
                ∃ q : Fin 3 → V, Function.Injective q ∧ (∀ i, q i ∈ K0) ∧
                  ∀ i : Fin 2, G.Adj (q i.castSucc) (q i.succ) := fun p0 p1 p2 hp0 hp1 hp2 h01' h02' h12' e01 e12 => by
              refine ⟨![p0, p1, p2], fun i j hij => ?_, fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> simpa⟩
              fin_cases i <;> fin_cases j <;> dsimp at hij
              all_goals first | rfl | exact absurd hij h01' | exact absurd hij.symm h01' | exact absurd hij h02' | exact absurd hij.symm h02' | exact absurd hij h12' | exact absurd hij.symm h12'
            by_cases e01 : G.Adj x0 x1
            · by_cases e12 : G.Adj x1 x2
              · exact mk3' x0 x1 x2 hx0 hx1 hx2 hx01 hx02 hx12 e01 e12
              · have hK0_eq' : K0 = {x1, x2, x0} := by rw [hK0_eq]; ext v; simp [or_comm, or_left_comm]
                obtain ⟨e10, e20⟩ := conn_card3_missing_adj (hcomps K0 hK0_in).2.2.1 hK0_eq' hx12 hx01.symm hx02.symm e12
                exact mk3' x1 x0 x2 hx1 hx0 hx2 hx01.symm hx12 hx02 e01.symm e20.symm
            · obtain ⟨e02, e12⟩ := conn_card3_missing_adj (hcomps K0 hK0_in).2.2.1 hK0_eq hx01 hx02 hx12 e01
              exact mk3' x0 x2 x1 hx0 hx2 hx1 hx02 hx01 hx12.symm e02 e12.symm
          have hwin_K1_to_b : ∀ b ∈ K1, G.Adj s0 b →
              (∃ p1 : Fin 5 → V, Function.Injective p1 ∧ (∀ i, p1 i ∈ K1) ∧ p1 0 ∈ A ∧ p1 4 = b ∧
                ∀ i : Fin 4, G.Adj (p1 i.castSucc) (p1 i.succ)) → False := fun b hbK hs0b ⟨p1, hp1inj, hp1mem, hp1A, hp1_4, hp1adj⟩ => by
            obtain ⟨q, hqinj, hqmem, hqadj⟩ := hK0_path
            have hK0_cov : ∀ v ∈ K0, ∃ i : Fin 3, q i = v := fun v hv => by
              have hsub : Finset.univ.image q ⊆ K0 := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hqmem i
              have hu3 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
              have heq : Finset.univ.image q = K0 := Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_image_of_injective _ hqinj, hu3, hK0_3])
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (heq ▸ hv); exact ⟨i, rfl⟩
            have hK1_cov : ∀ v ∈ K1, ∃ i : Fin 5, p1 i = v := fun v hv => by
              have hsub : Finset.univ.image p1 ⊆ K1 := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hp1mem i
              have hu5 : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
              have heq : Finset.univ.image p1 = K1 := Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_image_of_injective _ hp1inj, hu5, hK1_5])
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (heq ▸ hv); exact ⟨i, rfl⟩
            let g : Fin 9 → V := ![p1 0, p1 1, p1 2, p1 3, p1 4, s0, q 0, q 1, q 2]
            have hmem : ∀ i : Fin 9, g i ∈ C1 := fun i => by
              fin_cases i
              · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 0))).1
              · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 1))).1
              · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 2))).1
              · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 3))).1
              · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 4))).1
              · exact hs0C
              · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hqmem 0))).1
              · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hqmem 1))).1
              · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hqmem 2))).1
            have hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v := fun v hv => by
              by_cases hvS : v ∈ S
              · rw [hs0_eq] at hvS; exact ⟨5, (Finset.mem_singleton.mp hvS).symm⟩
              · have hvF := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
                rcases Finset.mem_union.mp (hK01_eqF K0 K1 hK0_in hK1_in h01 ▸ hvF) with hv0 | hv1
                · obtain ⟨i, hi⟩ := hK0_cov v hv0
                  fin_cases i
                  · exact ⟨6, hi⟩
                  · exact ⟨7, hi⟩
                  · exact ⟨8, hi⟩
                · obtain ⟨i, hi⟩ := hK1_cov v hv1
                  fin_cases i
                  · exact ⟨0, hi⟩
                  · exact ⟨1, hi⟩
                  · exact ⟨2, hi⟩
                  · exact ⟨3, hi⟩
                  · exact ⟨4, hi⟩
            have hu0 : G.Adj u (g 0) := (G.mem_neighborFinset u (p1 0)).mp (Finset.mem_inter.mp hp1A).1
            have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := fun i => by
              fin_cases i
              · exact hp1adj 0
              · exact hp1adj 1
              · exact hp1adj 2
              · exact hp1adj 3
              · exact (hp1_4 ▸ hs0b).symm
              · exact (G.mem_neighborFinset s0 (q 0)).mp (Finset.mem_inter.mp (hK0_all_s0 (hqmem 0))).1
              · exact hqadj 0
              · exact hqadj 1
            exact hnoHam (hamPath9_of_cover hC1 g hmem hcov hu0 hadj)
          let B1 := G.neighborFinset s0 ∩ K1
          have hB1_le2 : B1.card ≤ 2 := by
            have hdisj01 : Disjoint K0 B1 := Disjoint.mono Subset.rfl Finset.inter_subset_right (hdisj K0 hK0_in K1 hK1_in h01)
            have hsub : K0 ∪ B1 ⊆ G.neighborFinset s0 ∩ C1 := fun v hv => by
              rcases Finset.mem_union.mp hv with hv0 | hvB
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hK0_all_s0 hv0)).1, (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).1⟩
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvB).1, (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (Finset.mem_inter.mp hvB).2)).1⟩
            have hle5 := (resid_degC_bounds hres hs0C).2.1; dsimp [degC] at hle5
            have hc := (Finset.card_le_card hsub).trans hle5
            rw [Finset.card_union_of_disjoint hdisj01, hK0_3] at hc; omega
          by_cases hex_rc : ∃ a0 ∈ A ∩ B1, ∃ y ∈ G.neighborFinset a0 ∩ K1, y ∉ A
          · refine Or.inr ?_
            obtain ⟨a0, ha0_in, y, hy_in, hy_notA⟩ := hex_rc
            have ha0A := (Finset.mem_inter.mp ha0_in).1
            have ha0B := (Finset.mem_inter.mp ha0_in).2
            have ha0K := (Finset.mem_inter.mp ha0B).2
            have hs0a0 := (G.mem_neighborFinset s0 a0).mp (Finset.mem_inter.mp ha0B).1
            have hyK := (Finset.mem_inter.mp hy_in).2
            have ha0y := (G.mem_neighborFinset a0 y).mp (Finset.mem_inter.mp hy_in).1
            have ha0C := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 ha0K)).1
            have hyC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyK)).1
            have hs0y_ne : s0 ≠ y := fun h => (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyK)).2 (h ▸ hs0S)
            have hdisj1 : Disjoint K0 {s0, y} := by
              rw [Finset.disjoint_left]; intro v hv0 hvy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvy
              rcases hvy with rfl | rfl
              · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).2 hs0S
              · exact Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01) hv0 hyK
            have hdisj2 : Disjoint (K0 ∪ {s0, y}) A := by
              rw [Finset.disjoint_left]; intro v hv1 hvA
              have hvK1 := hA_sub_K1 hvA
              rcases Finset.mem_union.mp hv1 with hv0 | hvy
              · exact Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01) hv0 hvK1
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hvy
                rcases hvy with rfl | rfl
                · exact hs0A hvA
                · exact hy_notA hvA
            have hsub7 : (K0 ∪ {s0, y}) ∪ A ⊆
                (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset a0 ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) := fun v hv => by
              rcases Finset.mem_union.mp hv with hv0y | hvA
              · rcases Finset.mem_union.mp hv0y with hv0 | hvy
                · exact Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr
                      ((G.mem_neighborFinset s0 v).mp (Finset.mem_inter.mp (hK0_all_s0 hv0)).1),
                      (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).1⟩)
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hvy
                  rcases hvy with h1 | h1
                  · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 s0).mpr hs0a0.symm, hs0C⟩))
                  · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 y).mpr ha0y, hyC⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvA)
            exact ruleC_loc_of_sub7 ha0C hs0C ((G.mem_neighborFinset u a0).mp (Finset.mem_inter.mp ha0A).1)
              hs0a0.symm _ hsub7
              (by rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
                    Finset.card_pair hs0y_ne, hK0_3, hA2])
          · by_cases hex_b_out : ∃ b ∈ B1, b ∉ A
            · exfalso
              obtain ⟨b, hb_in, hb_notA⟩ := hex_b_out
              have hbK := (Finset.mem_inter.mp hb_in).2
              have hs0b := (G.mem_neighborFinset s0 b).mp (Finset.mem_inter.mp hb_in).1
              by_cases hB1_1 : B1.card = 1
              · have hB1_eq : B1 = {b} := (Finset.eq_of_subset_of_card_le
                  (Finset.singleton_subset_iff.mpr hb_in) (by rw [Finset.card_singleton]; omega)).symm
                have hdeg5 : ∀ v ∈ K1, 3 ≤ (G.neighborFinset v ∩ K1).card + (if v ∈ A then 1 else 0) + (if v = b then 1 else 0) := fun v hv => by
                  have h := hK_deg_split K1 hK1_in v hv
                  by_cases hvb : v = b
                  · rw [if_pos hvb, if_neg (hvb ▸ hb_notA)]; rw [if_neg (hvb ▸ hb_notA), if_pos (hvb ▸ hb_in)] at h; omega
                  · have hv_notB : v ∉ B1 := fun hvB => hvb (Finset.mem_singleton.mp (hB1_eq ▸ hvB))
                    have hv_notB' : v ∉ G.neighborFinset s0 ∩ K1 := hv_notB
                    rw [if_neg hvb]; rw [if_neg hv_notB'] at h
                    by_cases hvA : v ∈ A <;> [rw [if_pos hvA] at h ⊢; rw [if_neg hvA] at h ⊢] <;> omega
                obtain ⟨p1, hp1inj, hp1mem, hp1A, hp1_4, hp1adj⟩ :=
                  comp5_ham_AB K1 A b hK1_5 (hcomps K1 hK1_in).2.2.1 hA_sub_K1 hA2 hbK (Or.inl hb_notA) hdeg5
                exact hwin_K1_to_b b hbK hs0b ⟨p1, hp1inj, hp1mem, hp1A, hp1_4, hp1adj⟩
              · have hB1_2 : B1.card = 2 := by have := Finset.card_pos.mpr ⟨b, hb_in⟩; omega
                obtain ⟨b', hb'_in, hb'b⟩ := Finset.exists_mem_ne (by omega : 1 < B1.card) b
                have hB1_eq2 : B1 = {b, b'} := (Finset.eq_of_subset_of_card_le
                  (Finset.insert_subset_iff.mpr ⟨hb_in, Finset.singleton_subset_iff.mpr hb'_in⟩)
                  (by rw [Finset.card_pair hb'b.symm, hB1_2])).symm
                have hb'K := (Finset.mem_inter.mp hb'_in).2
                by_cases hb'A : b' ∈ A
                · obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hb'A, hA2] : (A.erase b').card = 1)
                  have ha1_er := ha1_eq ▸ Finset.mem_singleton_self a1
                  have ha1b' : a1 ≠ b' := (Finset.mem_erase.mp ha1_er).1
                  have ha1A := (Finset.mem_erase.mp ha1_er).2
                  have ha1K := hA_sub_K1 ha1A
                  have ha1b : a1 ≠ b := fun h => hb_notA (h ▸ ha1A)
                  have hb'b_ne : b' ≠ b := hb'b
                  have hb'a1 : G.Adj b' a1 := by
                    have hpos : 1 ≤ (G.neighborFinset b' ∩ K1).card := by
                      obtain ⟨w, hw, hbw⟩ := Finset.exists_mem_ne (by omega : 1 < K1.card) b'
                      obtain ⟨y, hyK, hby⟩ := conn_ge2_exists_adj (hcomps K1 hK1_in).2.2.1 hb'K hw hbw.symm
                      exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b' y).mpr hby, hyK⟩⟩
                    obtain ⟨y, hy_in⟩ := Finset.card_pos.mp hpos
                    have hyA : y ∈ A := by
                      by_contra hno
                      exact hex_rc ⟨b', Finset.mem_inter.mpr ⟨hb'A, hb'_in⟩, y, hy_in, hno⟩
                    have hA_eq2 : A = {b', a1} := (Finset.eq_of_subset_of_card_le
                      (Finset.insert_subset_iff.mpr ⟨hb'A, Finset.singleton_subset_iff.mpr ha1A⟩)
                      (by rw [Finset.card_pair ha1b'.symm, hA2])).symm
                    rw [hA_eq2] at hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
                    rcases hyA with rfl | rfl
                    · exact absurd ((G.mem_neighborFinset y y).mp (Finset.mem_inter.mp hy_in).1) (G.loopless.irrefl y)
                    · exact (G.mem_neighborFinset b' y).mp (Finset.mem_inter.mp hy_in).1
                  obtain ⟨z1, z2, hz12, hz_eq⟩ := Finset.card_eq_two.mp (by
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha1b.symm, Finset.mem_erase.mpr ⟨hb'b.symm, hbK⟩⟩),
                        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha1b', ha1K⟩),
                        Finset.card_erase_of_mem hb'K, hK1_5] : (((K1.erase b').erase a1).erase b).card = 2)
                  have hz1_er : z1 ∈ ((K1.erase b').erase a1).erase b := by rw [hz_eq]; simp
                  have hz2_er : z2 ∈ ((K1.erase b').erase a1).erase b := by rw [hz_eq]; simp
                  have hz1_b : z1 ≠ b := (Finset.mem_erase.mp hz1_er).1
                  have hz2_b : z2 ≠ b := (Finset.mem_erase.mp hz2_er).1
                  have hz1_a1 : z1 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).1
                  have hz2_a1 : z2 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2_er).2).1
                  have hz1_b' : z1 ≠ b' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).2).1
                  have hz2_b' : z2 ≠ b' := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz2_er).2).2).1
                  have hz1K : z1 ∈ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).2).2
                  have hz2K : z2 ∈ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz2_er).2).2).2
                  have hz_all : ∀ z ∈ K1, z ≠ b' → z ≠ a1 → z ≠ b → ∀ w ∈ K1, w ≠ z → w ≠ b' → G.Adj z w := by
                    intro z hz hzb' hza1 hzb w hw hwz hwb'
                    have hz_notA : z ∉ A := fun hzA => by
                      have hA_eq2 : A = {b', a1} := (Finset.eq_of_subset_of_card_le
                        (Finset.insert_subset_iff.mpr ⟨hb'A, Finset.singleton_subset_iff.mpr ha1A⟩)
                        (by rw [Finset.card_pair ha1b'.symm, hA2])).symm
                      rw [hA_eq2] at hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
                      rcases hzA with rfl | rfl <;> contradiction
                    have hz_notB : z ∉ B1 := fun hzB => by
                      rw [hB1_eq2] at hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hzB
                      rcases hzB with rfl | rfl <;> contradiction
                    have hz_deg := hK_deg_split K1 hK1_in z hz
                    rw [if_neg hz_notA, if_neg hz_notB] at hz_deg
                    have hz_no_b' : ¬ G.Adj z b' := fun hzb'_adj => by
                      have hz_in : z ∈ G.neighborFinset b' ∩ K1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b' z).mpr hzb'_adj.symm, hz⟩
                      exact hex_rc ⟨b', Finset.mem_inter.mpr ⟨hb'A, hb'_in⟩, z, hz_in, hz_notA⟩
                    have hsub : G.neighborFinset z ∩ K1 ⊆ (K1.erase b').erase z := fun t ht =>
                      Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl z) (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1),
                        Finset.mem_erase.mpr ⟨fun h => hz_no_b' (h ▸ (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1),
                          (Finset.mem_inter.mp ht).2⟩⟩
                    have heq : G.neighborFinset z ∩ K1 = (K1.erase b').erase z := Finset.eq_of_subset_of_card_le hsub
                      (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzb', hz⟩), Finset.card_erase_of_mem hb'K, hK1_5]; omega)
                    have hin : w ∈ G.neighborFinset z ∩ K1 := by
                      rw [heq]; exact Finset.mem_erase.mpr ⟨hwz, Finset.mem_erase.mpr ⟨hwb', hw⟩⟩
                    exact (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hin).1
                  have ha1z1 : G.Adj a1 z1 := (hz_all z1 hz1K hz1_b' hz1_a1 hz1_b a1 ha1K hz1_a1.symm ha1b').symm
                  have hz1z2 : G.Adj z1 z2 := hz_all z1 hz1K hz1_b' hz1_a1 hz1_b z2 hz2K hz12.symm hz2_b'
                  have hz2b : G.Adj z2 b := hz_all z2 hz2K hz2_b' hz2_a1 hz2_b b hbK hz2_b.symm hb'b.symm
                  let p1 : Fin 5 → V := ![b', a1, z1, z2, b]
                  refine hwin_K1_to_b b hbK hs0b ⟨p1, fun i j hij => ?_, fun i => by fin_cases i <;> assumption, hb'A, rfl, fun i => by fin_cases i <;> simpa [p1]⟩
                  fin_cases i <;> fin_cases j <;> dsimp [p1] at hij
                  all_goals first
                    | rfl | exact absurd hij ha1b'.symm | exact absurd hij.symm ha1b'.symm
                    | exact absurd hij hz1_b'.symm | exact absurd hij.symm hz1_b'.symm
                    | exact absurd hij hz2_b'.symm | exact absurd hij.symm hz2_b'.symm
                    | exact absurd hij hb'b | exact absurd hij.symm hb'b
                    | exact absurd hij hz1_a1.symm | exact absurd hij.symm hz1_a1.symm
                    | exact absurd hij hz2_a1.symm | exact absurd hij.symm hz2_a1.symm
                    | exact absurd hij ha1b | exact absurd hij.symm ha1b
                    | exact absurd hij hz12 | exact absurd hij.symm hz12
                    | exact absurd hij hz1_b | exact absurd hij.symm hz1_b
                    | exact absurd hij hz2_b | exact absurd hij.symm hz2_b
                · -- `B1 = {b, b'}` disjoint from `A`
                  have hdisj_AB : Disjoint A B1 := by
                    rw [Finset.disjoint_left]; intro v hvA hvB
                    rw [hB1_eq2] at hvB; simp only [Finset.mem_insert, Finset.mem_singleton] at hvB
                    rcases hvB with rfl | rfl <;> contradiction
                  have hdeg_all : ∀ v ∈ K1, (if v ∈ A ∨ v ∈ B1 then 2 else 3) ≤ (G.neighborFinset v ∩ K1).card := fun v hv => by
                    have h := hK_deg_split K1 hK1_in v hv
                    by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B1
                    · rw [if_pos (Or.inl hvA)]; rw [if_pos hvA] at h; exact absurd (Finset.disjoint_left.mp hdisj_AB hvA hvB) id
                    · have hvB' : v ∉ G.neighborFinset s0 ∩ K1 := hvB
                      rw [if_pos (Or.inl hvA)]; rw [if_pos hvA, if_neg hvB'] at h; exact h
                    · have hvB' : v ∈ G.neighborFinset s0 ∩ K1 := hvB
                      rw [if_pos (Or.inr hvB)]; rw [if_neg hvA, if_pos hvB'] at h; omega
                    · have hvB' : v ∉ G.neighborFinset s0 ∩ K1 := hvB
                      rw [if_neg (not_or.mpr ⟨hvA, hvB⟩)]; rw [if_neg hvA, if_neg hvB'] at h; exact h
                  obtain ⟨p1, hp1inj, hp1mem, hp1A, hp1_4B, hp1adj⟩ :=
                    comp5_A2_B2_disj K1 A B1 hK1_5 hA_sub_K1 hA2 (fun v hv => (Finset.mem_inter.mp hv).2) hB1_2 hdisj_AB hdeg_all
                  exact hwin_K1_to_b (p1 4) (hp1mem 4) ((G.mem_neighborFinset s0 (p1 4)).mp (Finset.mem_inter.mp hp1_4B).1)
                    ⟨p1, hp1inj, hp1mem, hp1A, rfl, hp1adj⟩
            · push Not at hex_b_out
              -- `B1 ⊆ A`, so every `b ∈ B1` has `b ∈ A` and `(N(b) ∩ K1).card ≤ 1` (`hex_rc` failed)!
              have hex_good_b : ∀ b ∈ B1, b ∈ A ∧ (G.neighborFinset b ∩ K1).card < 2 := fun b hbB => by
                have hbA := hex_b_out b hbB
                have hsub : G.neighborFinset b ∩ K1 ⊆ A.erase b := fun t ht =>
                  Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl b) (h ▸ (G.mem_neighborFinset b t).mp (Finset.mem_inter.mp ht).1),
                    by_contra fun htA => hex_rc ⟨b, Finset.mem_inter.mpr ⟨hbA, hbB⟩, t, ht, htA⟩⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hbA, hA2] at hc
                exact ⟨hbA, by omega⟩
            -- Every `b ∈ G.neighborFinset s0 ∩ K1` has `b ∈ A` and `(G.neighborFinset b ∩ K1).card < 2`!
              obtain ⟨b0, hb0_in⟩ := hK_hitS_nonempty K1 hK1_in
              have hb0K := (Finset.mem_inter.mp hb0_in).2
              have hs0b0 := (G.mem_neighborFinset s0 b0).mp (Finset.mem_inter.mp hb0_in).1
              have hb0A := (hex_good_b b0 hb0_in).1
              have hb0_lt2 := (hex_good_b b0 hb0_in).2
              have hb0_pos : 1 ≤ (G.neighborFinset b0 ∩ K1).card := by
                obtain ⟨w, hw, hwb⟩ := Finset.exists_mem_ne (by omega : 1 < K1.card) b0
                obtain ⟨y, hyK, hby⟩ := conn_ge2_exists_adj (hcomps K1 hK1_in).2.2.1 hb0K hw hwb.symm
                exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b0 y).mpr hby, hyK⟩⟩
              have hb0_1 : (G.neighborFinset b0 ∩ K1).card = 1 := by omega
              obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hb0_1
              have hy_in : y ∈ G.neighborFinset b0 ∩ K1 := hy_eq ▸ Finset.mem_singleton_self y
              have hyK := (Finset.mem_inter.mp hy_in).2
              have hb0y : G.Adj b0 y := (G.mem_neighborFinset b0 y).mp (Finset.mem_inter.mp hy_in).1
              have hyb0 : y ≠ b0 := hb0y.ne.symm
              have hb0C := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hb0K)).1
              have hyC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyK)).1
              by_cases hother_s0 : ∃ b1 ∈ G.neighborFinset s0 ∩ K1, b1 ≠ b0
              · refine Or.inr ?_
                obtain ⟨b1, hb1_in, hb10⟩ := hother_s0
                have hb1A := (hex_good_b b1 hb1_in).1
                have hb1K := (Finset.mem_inter.mp hb1_in).2
                have hs0b1 := (G.mem_neighborFinset s0 b1).mp (Finset.mem_inter.mp hb1_in).1
                have hb1C := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hb1K)).1
                have hA_eq2 : A = {b0, b1} := (Finset.eq_of_subset_of_card_le
                  (Finset.insert_subset_iff.mpr ⟨hb0A, Finset.singleton_subset_iff.mpr hb1A⟩)
                  (by rw [Finset.card_pair hb10.symm, hA2])).symm
                have hwin_RC_pair : ∀ bi b_oth yi : V, bi ∈ A → bi ∈ K1 → b_oth ∈ A → b_oth ∈ K1 →
                    yi ∈ K1 → bi ≠ b_oth → yi ≠ bi → yi ≠ b_oth →
                    G.Adj s0 bi → G.Adj s0 b_oth → G.Adj bi yi → RuleC_loc G u C1 := by
                  intro bi b_oth yi hbiA hbiK hboA hboK hyiK hio hybi hybo hs0bi hs0bo hbiyi
                  have hbiC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hbiK)).1
                  have hyiC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyiK)).1
                  have hA_eq' : A = {bi, b_oth} := (Finset.eq_of_subset_of_card_le
                    (Finset.insert_subset_iff.mpr ⟨hbiA, Finset.singleton_subset_iff.mpr hboA⟩)
                    (by rw [Finset.card_pair hio, hA2])).symm
                  have hdisj1 : Disjoint K0 {s0, yi} := by
                    rw [Finset.disjoint_left]; intro v hv0 hvy
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hvy
                    rcases hvy with rfl | rfl
                    · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).2 hs0S
                    · exact Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01) hv0 hyiK
                  have hdisj2 : Disjoint (K0 ∪ {s0, yi}) {bi, b_oth} := by
                    rw [Finset.disjoint_left]; intro v hv1 hv2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
                    rcases Finset.mem_union.mp hv1 with hv0 | hvy
                    · rcases hv2 with rfl | rfl
                      · exact Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01) hv0 hbiK
                      · exact Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01) hv0 hboK
                    · simp only [Finset.mem_insert, Finset.mem_singleton] at hvy
                      rcases hvy with rfl | rfl
                      · rcases hv2 with rfl | rfl
                        · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hbiK)).2 hs0S
                        · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hboK)).2 hs0S
                      · rcases hv2 with rfl | rfl
                        · exact hybi rfl
                        · exact hybo rfl
                  have hs0_ne_yi : s0 ≠ yi := fun h => (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hyiK)).2 (h ▸ hs0S)
                  have hsub7 : (K0 ∪ {s0, yi}) ∪ {bi, b_oth} ⊆
                      (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset bi ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) := fun v hv => by
                    rcases Finset.mem_union.mp hv with hv0y | hvA
                    · rcases Finset.mem_union.mp hv0y with hv0 | hvy
                      · exact Finset.mem_union_right _
                          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr
                            ((G.mem_neighborFinset s0 v).mp (Finset.mem_inter.mp (hK0_all_s0 hv0)).1),
                            (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).1⟩)
                      · simp only [Finset.mem_insert, Finset.mem_singleton] at hvy
                        rcases hvy with h1 | h1
                        · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset bi s0).mpr hs0bi.symm, hs0C⟩))
                        · rw [h1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset bi yi).mpr hbiyi, hyiC⟩))
                    · rw [← hA_eq'] at hvA; exact Finset.mem_union_left _ (Finset.mem_union_left _ hvA)
                  exact ruleC_loc_of_sub7 hbiC hs0C ((G.mem_neighborFinset u bi).mp (Finset.mem_inter.mp hbiA).1)
                    hs0bi.symm _ hsub7
                    (by rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
                          Finset.card_pair hs0_ne_yi, Finset.card_pair hio, hK0_3])
                by_cases hyb1 : y = b1
                · have hb1_lt2 := (hex_good_b b1 hb1_in).2
                  have hb1_pos : 1 ≤ (G.neighborFinset b1 ∩ K1).card := by
                    obtain ⟨w, hw, hwb⟩ := Finset.exists_mem_ne (by omega : 1 < K1.card) b1
                    obtain ⟨y1, hy1K, hby1⟩ := conn_ge2_exists_adj (hcomps K1 hK1_in).2.2.1 hb1K hw hwb.symm
                    exact Finset.card_pos.mpr ⟨y1, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b1 y1).mpr hby1, hy1K⟩⟩
                  have hb1_1 : (G.neighborFinset b1 ∩ K1).card = 1 := by omega
                  obtain ⟨y1, hy1_eq⟩ := Finset.card_eq_one.mp hb1_1
                  have hy1_in : y1 ∈ G.neighborFinset b1 ∩ K1 := hy1_eq ▸ Finset.mem_singleton_self y1
                  have hy1K := (Finset.mem_inter.mp hy1_in).2
                  have hb1y1 : G.Adj b1 y1 := (G.mem_neighborFinset b1 y1).mp (Finset.mem_inter.mp hy1_in).1
                  have hy1b1 : y1 ≠ b1 := hb1y1.ne.symm
                  have hy1b0 : y1 ≠ b0 := by
                    intro h_eq
                    rw [h_eq] at hy1_eq
                    have hno_out : ∀ v ∈ K1, v ∉ ({b0, b1} : Finset V) → ∀ w ∈ ({b0, b1} : Finset V), ¬ G.Adj w v := by
                      intro v hv hvn w hw hvw
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with h1 | h1
                      · rw [h1] at hvw
                        have hv_in : v ∈ G.neighborFinset b0 ∩ K1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b0 v).mpr hvw, hv⟩
                        rw [hy_eq, hyb1] at hv_in; exact hvn (by simp [Finset.mem_singleton.mp hv_in])
                      · rw [h1] at hvw
                        have hv_in : v ∈ G.neighborFinset b1 ∩ K1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b1 v).mpr hvw, hv⟩
                        rw [hy1_eq] at hv_in; exact hvn (by simp [Finset.mem_singleton.mp hv_in])
                    have hex_z : ∃ z1 ∈ K1, z1 ∉ ({b0, b1} : Finset V) := by
                      by_contra hno; push Not at hno
                      have hc := (Finset.card_le_card hno).trans_eq (Finset.card_pair hb10.symm)
                      omega
                    obtain ⟨z1, hz1K, hz1n⟩ := hex_z
                    obtain ⟨p⟩ := (hcomps K1 hK1_in).2.2.1.preconnected ⟨b0, hb0K⟩ ⟨z1, hz1K⟩
                    have hbad : ∀ (x w : K1) (q : (G.induce (K1 : Set V)).Walk x w),
                        x.1 ∈ ({b0, b1} : Finset V) → w.1 = z1 → False := fun x w q hx hw => by
                      induction q with
                      | nil => exact hz1n (hw ▸ hx)
                      | @cons u_w v_w w_w h_adj q_rest ih =>
                        by_cases hv_in : v_w.1 ∈ ({b0, b1} : Finset V)
                        · exact ih hv_in hw
                        · exact hno_out v_w.1 v_w.2 hv_in u_w.1 hx h_adj
                    exact hbad ⟨b0, hb0K⟩ ⟨z1, hz1K⟩ p (by simp) rfl
                  exact hwin_RC_pair b1 b0 y1 hb1A hb1K hb0A hb0K hy1K hb10 hy1b1 hy1b0 hs0b1 hs0b0 hb1y1
                · exact hwin_RC_pair b0 b1 y hb0A hb0K hb1A hb1K hyK hb10.symm hyb0 hyb1 hs0b0 hs0b1 hb0y
              · push Not at hother_s0
                -- `N(s0) ∩ K1 = {b0}`, `N(b0) ∩ K1 = {y}` (`b0 ∈ A`, `a1 ∈ A \ {b0}`)
                obtain ⟨a1, ha1_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hb0A, hA2] : (A.erase b0).card = 1)
                have ha1_er := ha1_eq ▸ Finset.mem_singleton_self a1
                have ha10 : a1 ≠ b0 := (Finset.mem_erase.mp ha1_er).1
                have ha1A := (Finset.mem_erase.mp ha1_er).2
                have ha1K := hA_sub_K1 ha1A
                have hs0_no_K1 : ∀ v ∈ K1, v ≠ b0 → ¬ G.Adj s0 v := fun v hv hvb0 hsv =>
                  hvb0 (hother_s0 v (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr hsv, hv⟩))
                by_cases hya1 : y = a1
                · refine Or.inl ?_
                  have ha1y : y = a1 := hya1
                  have hy_all : ∀ v ∈ K1, v ≠ b0 → v ≠ a1 → G.Adj a1 v := fun v hv hvb0 hva1 => by
                    have hv_notA : v ∉ A := fun hvA => by
                      have hA_eq2 : A = {b0, a1} := (Finset.eq_of_subset_of_card_le
                        (Finset.insert_subset_iff.mpr ⟨hb0A, Finset.singleton_subset_iff.mpr ha1A⟩)
                        (by rw [Finset.card_pair ha10.symm, hA2])).symm
                      rw [hA_eq2] at hvA; simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
                      rcases hvA with rfl | rfl <;> contradiction
                    have hvC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hv)).1
                    have h3 := (resid_degC_bounds hres hvC).2.2.1 hv_notA; dsimp [degC] at h3
                    have hsub : G.neighborFinset v ∩ C1 ⊆ (K1.erase v).erase b0 := fun w hw => by
                      have hvw := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1
                      have hwC := (Finset.mem_inter.mp hw).2
                      by_cases hwS : w ∈ S
                      · rw [hs0_eq] at hwS; exact absurd (Finset.mem_singleton.mp hwS ▸ hvw).symm (hs0_no_K1 v hv hvb0)
                      · have hwK := (hcomps K1 hK1_in).2.2.2.1 v hv w (Finset.mem_sdiff.mpr ⟨hwC, hwS⟩) hvw
                        exact Finset.mem_erase.mpr ⟨fun h => hvb0 (by
                          have hwb0 : G.Adj b0 v := (h ▸ hvw).symm
                          have hv_in : v ∈ G.neighborFinset b0 ∩ K1 := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b0 v).mpr hwb0, hv⟩
                          rw [hy_eq, hya1] at hv_in; exact absurd (Finset.mem_singleton.mp hv_in) hva1),
                          Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl v) (h ▸ hvw), hwK⟩⟩
                    have heq : G.neighborFinset v ∩ K1 = (K1.erase v).erase b0 := Finset.eq_of_subset_of_card_le
                      (fun w hw => (hsub (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
                        (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (Finset.mem_inter.mp hw).2)).1⟩)))
                      (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvb0.symm, hb0K⟩), Finset.card_erase_of_mem hv, hK1_5]
                          exact h3.trans (Finset.card_le_card fun w hw => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
                            by have := hsub hw; exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).2⟩))
                    exact ((G.mem_neighborFinset v a1).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨ha10,
                      Finset.mem_erase.mpr ⟨hva1.symm, ha1K⟩⟩)).1).symm
                  have hs0a1_ne : s0 ≠ a1 := fun h => (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 ha1K)).2 (h ▸ hs0S)
                  have hsub9 : C1 ⊆ (G.neighborFinset a1 ∩ C1) ∪ (G.neighborFinset b0 ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) := fun v hv => by
                    by_cases hvS : v ∈ S
                    · rw [hs0_eq] at hvS; rw [Finset.mem_singleton.mp hvS]
                      exact Finset.mem_union_left _ (Finset.mem_union_right _
                        (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b0 s0).mpr hs0b0.symm, hs0C⟩))
                    · have hvF := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
                      rcases Finset.mem_union.mp (hK01_eqF K0 K1 hK0_in hK1_in h01 ▸ hvF) with hv0 | hv1
                      · exact Finset.mem_union_right _
                          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr
                            ((G.mem_neighborFinset s0 v).mp (Finset.mem_inter.mp (hK0_all_s0 hv0)).1), hv⟩)
                      · by_cases hvb0 : v = b0
                        · rw [hvb0]; exact Finset.mem_union_left _ (Finset.mem_union_left _
                            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 b0).mpr (hya1 ▸ hb0y).symm, hb0C⟩))
                        · by_cases hva1 : v = a1
                          · rw [hva1]; exact Finset.mem_union_left _ (Finset.mem_union_right _
                              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b0 a1).mpr (hya1 ▸ hb0y), (hya1 ▸ hyC)⟩))
                          · exact Finset.mem_union_left _ (Finset.mem_union_left _
                              (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a1 v).mpr (hy_all v hv1 hvb0 hva1), hv⟩))
                  exact ruleB_loc_of_sub (hya1 ▸ hyC) hb0C hs0C (hya1 ▸ hb0y).symm hs0b0.symm hs0a1_ne.symm _ hsub9
                    (by rw [if_pos (Or.inl ((G.mem_neighborFinset u a1).mp (Finset.mem_inter.mp ha1A).1)), hC1]; omega)
                · exfalso
                  let K' := K1.erase b0
                  have hK'4 : K'.card = 4 := by rw [Finset.card_erase_of_mem hb0K, hK1_5]
                  have hyK' : y ∈ K' := Finset.mem_erase.mpr ⟨hyb0, hyK⟩
                  have ha1K' : a1 ∈ K' := Finset.mem_erase.mpr ⟨ha10, ha1K⟩
                  have hK'_no_b0 : ∀ v ∈ K', v ≠ y → ¬ G.Adj v b0 := fun v hv hvy hvb =>
                    hvy (Finset.mem_singleton.mp (hy_eq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b0 v).mpr hvb.symm, (Finset.mem_erase.mp hv).2⟩))
                  have hK'er2 : ((K'.erase a1).erase y).card = 2 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hya1, hyK'⟩), Finset.card_erase_of_mem ha1K', hK'4]
                  obtain ⟨z1, z2, hz12, hz_eq⟩ := Finset.card_eq_two.mp hK'er2
                  have hz1_er : z1 ∈ (K'.erase a1).erase y := by rw [hz_eq]; simp
                  have hz2_er : z2 ∈ (K'.erase a1).erase y := by rw [hz_eq]; simp
                  have hz1_y : z1 ≠ y := (Finset.mem_erase.mp hz1_er).1
                  have hz2_y : z2 ≠ y := (Finset.mem_erase.mp hz2_er).1
                  have hz1_a1 : z1 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).1
                  have hz2_a1 : z2 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2_er).2).1
                  have hz1_b0 : z1 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).2).1
                  have hz2_b0 : z2 ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz2_er).2).2).1
                  have hz1K : z1 ∈ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).2).2
                  have hz2K : z2 ∈ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz2_er).2).2).2
                  have hz1K' : z1 ∈ K' := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1_er).2).2
                  have hz2K' : z2 ∈ K' := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2_er).2).2
                  have hA_eq2 : A = {b0, a1} := (Finset.eq_of_subset_of_card_le
                    (Finset.insert_subset_iff.mpr ⟨hb0A, Finset.singleton_subset_iff.mpr ha1A⟩)
                    (by rw [Finset.card_pair ha10.symm, hA2])).symm
                  have hz_all_K' : ∀ z ∈ K', z ≠ y → z ≠ a1 → ∀ w ∈ K', w ≠ z → G.Adj z w := fun z hz hzy hza1 w hw hwz => by
                    have hzK := (Finset.mem_erase.mp hz).2
                    have hzb0 := (Finset.mem_erase.mp hz).1
                    have hz_notA : z ∉ A := fun hzA => by
                      rw [hA_eq2] at hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
                      rcases hzA with rfl | rfl <;> contradiction
                    have hzC := (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hzK)).1
                    have h3 := (resid_degC_bounds hres hzC).2.2.1 hz_notA; dsimp [degC] at h3
                    have hsub : G.neighborFinset z ∩ C1 ⊆ K'.erase z := fun t ht => by
                      have hzt := (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1
                      have htC := (Finset.mem_inter.mp ht).2
                      by_cases htS : t ∈ S
                      · rw [hs0_eq] at htS; exact absurd (Finset.mem_singleton.mp htS ▸ hzt).symm (hs0_no_K1 z hzK hzb0)
                      · have htK := (hcomps K1 hK1_in).2.2.2.1 z hzK t (Finset.mem_sdiff.mpr ⟨htC, htS⟩) hzt
                        exact Finset.mem_erase.mpr ⟨fun h => (G.loopless.irrefl z) (h ▸ hzt),
                          Finset.mem_erase.mpr ⟨fun h => hK'_no_b0 z hz hzy (h ▸ hzt), htK⟩⟩
                    have heq : G.neighborFinset z ∩ C1 = K'.erase z := Finset.eq_of_subset_of_card_le hsub
                      (by rw [Finset.card_erase_of_mem hz, hK'4]; exact h3)
                    have hin : w ∈ G.neighborFinset z ∩ C1 := by
                      rw [heq]; exact Finset.mem_erase.mpr ⟨hwz, hw⟩
                    exact (G.mem_neighborFinset z w).mp (Finset.mem_inter.mp hin).1
                  have ha1z1 : G.Adj a1 z1 := (hz_all_K' z1 hz1K' hz1_y hz1_a1 a1 ha1K' hz1_a1.symm).symm
                  have hz1z2 : G.Adj z1 z2 := hz_all_K' z1 hz1K' hz1_y hz1_a1 z2 hz2K' hz12.symm
                  have hz2y : G.Adj z2 y := hz_all_K' z2 hz2K' hz2_y hz2_a1 y hyK' hz2_y.symm
                  let p1 : Fin 5 → V := ![a1, z1, z2, y, b0]
                  refine hwin_K1_to_b b0 hb0K hs0b0 ⟨p1, fun i j hij => ?_, fun i => by fin_cases i <;> assumption, ha1A, rfl, fun i => by fin_cases i <;> simp [p1, hb0y.symm, ha1z1, hz1z2, hz2y]⟩
                  fin_cases i <;> fin_cases j <;> dsimp [p1] at hij
                  all_goals first
                    | rfl | exact absurd hij ha10 | exact absurd hij.symm ha10
                    | exact absurd hij hz1_a1.symm | exact absurd hij.symm hz1_a1.symm
                    | exact absurd hij hz2_a1.symm | exact absurd hij.symm hz2_a1.symm
                    | exact absurd hij (Ne.symm hya1) | exact absurd hij.symm (Ne.symm hya1)
                    | exact absurd hij hz12 | exact absurd hij.symm hz12
                    | exact absurd hij hz1_y | exact absurd hij.symm hz1_y
                    | exact absurd hij hz1_b0 | exact absurd hij.symm hz1_b0
                    | exact absurd hij hz2_y | exact absurd hij.symm hz2_y
                    | exact absurd hij hz2_b0 | exact absurd hij.symm hz2_b0
                    | exact absurd hij hyb0 | exact absurd hij.symm hyb0
      -- Case 3: `(4, 4)`
      have h44 : ∀ K0 K1 : Finset V, K0 ∈ comps → K1 ∈ comps → K0 ≠ K1 →
          K0.card = 4 → K1.card = 4 → (A ∩ K0).Nonempty → RuleB_loc G u C1 ∨ RuleC_loc G u C1 := by
        intro K0 K1 hK0_in hK1_in h01 hK0_4 hK1_4 hAK0
        have hno_star : ∀ K ∈ comps, K.card = 4 →
            ∀ c ∈ K, ¬ (∀ v ∈ K, v ≠ c → (G.neighborFinset v ∩ K).card = 1) := fun K hK hK4 c hc hstar => by
          have hsub : K.erase c ⊆ A := fun v hv => by
            have hvK := (Finset.mem_erase.mp hv).2
            have h1 := hstar v hvK (Finset.mem_erase.mp hv).1
            have h := hK_deg_split K hK v hvK
            by_contra hvA
            rw [if_neg hvA] at h
            by_cases hvB : v ∈ G.neighborFinset s0 ∩ K <;> [rw [if_pos hvB] at h; rw [if_neg hvB] at h] <;> omega
          have hc' := (Finset.card_le_card hsub).trans_eq hA2
          rw [Finset.card_erase_of_mem hc, hK4] at hc'; omega
        let B1 := G.neighborFinset s0 ∩ K1
        have hB1_ne := hK_hitS_nonempty K1 hK1_in
        have hB1_sub : B1 ⊆ K1 := Finset.inter_subset_right
        have hB1_rem : ∀ v ∈ K1, v ∉ B1 → 2 ≤ (G.neighborFinset v ∩ K1).card := fun v hv hvB => by
          have h := hK_deg_split K1 hK1_in v hv
          rw [if_neg hvB] at h
          split_ifs at h <;> omega
        obtain ⟨p1, hp1inj, hp1mem, hp1B, hp1adj⟩ :=
          comp4_ham_from_B_gen K1 B1 hK1_4 (hcomps K1 hK1_in).2.2.1 hB1_sub hB1_ne hB1_rem (hno_star K1 hK1_in hK1_4)
        let A0 := A ∩ K0
        let B0 := G.neighborFinset s0 ∩ K0
        have hB0_ne := hK_hitS_nonempty K0 hK0_in
        by_cases hAB0_ge2 : 2 ≤ (A0 ∪ B0).card
        · exfalso
          obtain ⟨p0, hp0inj, hp0mem, hp0A, hp0B, hp0adj⟩ :=
            comp4_ham_AB K0 A0 B0 hK0_4 (hcomps K0 hK0_in).2.2.1 Finset.inter_subset_right Finset.inter_subset_right
              hAK0 hB0_ne hAB0_ge2 (fun v hv => by
                have h := hK_deg_split K0 hK0_in v hv
                by_cases hvA : v ∈ A0 <;> by_cases hvB : v ∈ B0
                · have hvB' : v ∈ G.neighborFinset s0 ∩ K0 := hvB
                  rw [if_pos hvA, if_pos hvB]; rw [if_pos (Finset.mem_inter.mp hvA).1, if_pos hvB'] at h; omega
                · have hvB' : v ∉ G.neighborFinset s0 ∩ K0 := hvB
                  rw [if_pos hvA, if_neg hvB]; rw [if_pos (Finset.mem_inter.mp hvA).1, if_neg hvB'] at h; omega
                · have hvB' : v ∈ G.neighborFinset s0 ∩ K0 := hvB
                  rw [if_neg hvA, if_pos hvB]; rw [if_neg (fun hA => hvA (Finset.mem_inter.mpr ⟨hA, hv⟩)), if_pos hvB'] at h; omega
                · have hvB' : v ∉ G.neighborFinset s0 ∩ K0 := hvB
                  rw [if_neg hvA, if_neg hvB]; rw [if_neg (fun hA => hvA (Finset.mem_inter.mpr ⟨hA, hv⟩)), if_neg hvB'] at h; omega)
              (hno_star K0 hK0_in hK0_4)
          have hK0_cov : ∀ v ∈ K0, ∃ i : Fin 4, p0 i = v := fun v hv => by
            have hsub : Finset.univ.image p0 ⊆ K0 := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hp0mem i
            have hu4 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
            have heq : Finset.univ.image p0 = K0 := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_image_of_injective _ hp0inj, hu4, hK0_4])
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (heq ▸ hv); exact ⟨i, rfl⟩
          have hK1_cov : ∀ v ∈ K1, ∃ i : Fin 4, p1 i = v := fun v hv => by
            have hsub : Finset.univ.image p1 ⊆ K1 := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hp1mem i
            have hu4 : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
            have heq : Finset.univ.image p1 = K1 := Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_image_of_injective _ hp1inj, hu4, hK1_4])
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (heq ▸ hv); exact ⟨i, rfl⟩
          let g : Fin 9 → V := ![p0 0, p0 1, p0 2, p0 3, s0, p1 0, p1 1, p1 2, p1 3]
          have hmem : ∀ i : Fin 9, g i ∈ C1 := fun i => by
            fin_cases i
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hp0mem 0))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hp0mem 1))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hp0mem 2))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 (hp0mem 3))).1
            · exact hs0C
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 0))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 1))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 2))).1
            · exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hp1mem 3))).1
          have hcov : ∀ v ∈ C1, ∃ i : Fin 9, g i = v := fun v hv => by
            by_cases hvS : v ∈ S
            · rw [hs0_eq] at hvS; exact ⟨4, (Finset.mem_singleton.mp hvS).symm⟩
            · have hvF := Finset.mem_sdiff.mpr ⟨hv, hvS⟩
              rcases Finset.mem_union.mp (hK01_eqF K0 K1 hK0_in hK1_in h01 ▸ hvF) with hv0 | hv1
              · obtain ⟨i, hi⟩ := hK0_cov v hv0
                fin_cases i
                · exact ⟨0, hi⟩
                · exact ⟨1, hi⟩
                · exact ⟨2, hi⟩
                · exact ⟨3, hi⟩
              · obtain ⟨i, hi⟩ := hK1_cov v hv1
                fin_cases i
                · exact ⟨5, hi⟩
                · exact ⟨6, hi⟩
                · exact ⟨7, hi⟩
                · exact ⟨8, hi⟩
          have hu0 : G.Adj u (g 0) := (G.mem_neighborFinset u (p0 0)).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hp0A).1).1
          have hadj : ∀ i : Fin 8, G.Adj (g i.castSucc) (g i.succ) := fun i => by
            fin_cases i
            · exact hp0adj 0
            · exact hp0adj 1
            · exact hp0adj 2
            · exact ((G.mem_neighborFinset s0 (p0 3)).mp (Finset.mem_inter.mp hp0B).1).symm
            · exact (G.mem_neighborFinset s0 (p1 0)).mp (Finset.mem_inter.mp hp1B).1
            · exact hp1adj 0
            · exact hp1adj 1
            · exact hp1adj 2
          exact hnoHam (hamPath9_of_cover hC1 g hmem hcov hu0 hadj)
        · refine Or.inr ?_
          have hAB0_1 : (A0 ∪ B0).card = 1 := by
            have h1 : 0 < (A0 ∪ B0).card := Finset.card_pos.mpr (Finset.Nonempty.mono Finset.subset_union_left hAK0)
            omega
          obtain ⟨a0, ha0_eq⟩ := Finset.card_eq_one.mp hAB0_1
          have ha0_A0 : a0 ∈ A0 := by
            obtain ⟨x, hx⟩ := hAK0
            have hxU : x ∈ A0 ∪ B0 := Finset.mem_union_left _ hx
            rw [ha0_eq] at hxU; rw [Finset.mem_singleton.mp hxU] at hx; exact hx
          have ha0_B0 : a0 ∈ B0 := by
            obtain ⟨x, hx⟩ := hB0_ne
            have hxU : x ∈ A0 ∪ B0 := Finset.mem_union_right _ hx
            rw [ha0_eq] at hxU; rw [Finset.mem_singleton.mp hxU] at hx; exact hx
          have ha0A := (Finset.mem_inter.mp ha0_A0).1
          have ha0K0 := (Finset.mem_inter.mp ha0_A0).2
          have hs0a0 := (G.mem_neighborFinset s0 a0).mp (Finset.mem_inter.mp ha0_B0).1
          have ha0C := (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 ha0K0)).1
          have ha0_covK0 : ∀ v ∈ K0, v ≠ a0 → G.Adj a0 v := fun v hv hva0 => by
            have hv_notA : v ∉ A := fun hvA => hva0 (Finset.mem_singleton.mp (ha0_eq ▸ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvA, hv⟩)))
            have hv_notB : v ∉ B0 := fun hvB => hva0 (Finset.mem_singleton.mp (ha0_eq ▸ Finset.mem_union_right _ hvB))
            have h := hK_deg_split K0 hK0_in v hv
            rw [if_neg hv_notA, if_neg hv_notB] at h
            have heq : G.neighborFinset v ∩ K0 = K0.erase v := Finset.eq_of_subset_of_card_le
              (fun w hw => Finset.mem_erase.mpr ⟨fun h' => (G.loopless.irrefl v) (h' ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1),
                (Finset.mem_inter.mp hw).2⟩)
              (by rw [Finset.card_erase_of_mem hv, hK0_4]; omega)
            exact ((G.mem_neighborFinset v a0).mp (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hva0.symm, ha0K0⟩)).1).symm
          have hs0_no_K0 : ∀ v ∈ K0, v ≠ a0 → ¬ G.Adj s0 v := fun v hv hva0 hsv =>
            hva0 (Finset.mem_singleton.mp (ha0_eq ▸ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s0 v).mpr hsv, hv⟩)))
          have hB1_2 : 2 ≤ B1.card := by
            have h3 := (resid_degC_bounds hres hs0C).2.2.1 hs0A; dsimp [degC] at h3
            have hsub : G.neighborFinset s0 ∩ C1 ⊆ {a0} ∪ B1 := fun v hv => by
              have hsv := (G.mem_neighborFinset s0 v).mp (Finset.mem_inter.mp hv).1
              have hvC := (Finset.mem_inter.mp hv).2
              have hv_notS : v ∉ S := fun hvS => (G.loopless.irrefl s0) ((Finset.mem_singleton.mp (hs0_eq ▸ hvS)) ▸ hsv)
              rcases Finset.mem_union.mp (hK01_eqF K0 K1 hK0_in hK1_in h01 ▸ Finset.mem_sdiff.mpr ⟨hvC, hv_notS⟩) with hv0 | hv1
              · by_cases hva0 : v = a0
                · simp [hva0]
                · exact absurd hsv (hs0_no_K0 v hv0 hva0)
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hv1⟩)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [Finset.card_singleton] at hc; omega
          have hdisj_K0_s0 : Disjoint K0 {s0} := Finset.disjoint_singleton_right.mpr
            (fun h => (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 h)).2 hs0S)
          have hdisj_B1 : Disjoint (K0 ∪ {s0}) B1 := by
            rw [Finset.disjoint_left]; intro v hv1 hv2
            have hvK1 := hB1_sub hv2
            rcases Finset.mem_union.mp hv1 with hv0 | hvS
            · exact Finset.disjoint_left.mp (hdisj K0 hK0_in K1 hK1_in h01) hv0 hvK1
            · rw [Finset.mem_singleton.mp hvS] at hvK1
              exact (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 hvK1)).2 hs0S
          have hsub7 : (K0 ∪ {s0}) ∪ B1 ⊆
              (G.neighborFinset u ∩ C1) ∪ (G.neighborFinset a0 ∩ C1) ∪ (G.neighborFinset s0 ∩ C1) := fun v hv => by
            rcases Finset.mem_union.mp hv with hv0S | hvB
            · rcases Finset.mem_union.mp hv0S with hv0 | hvS
              · by_cases hva0 : v = a0
                · rw [hva0]; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha0A)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 v).mpr (ha0_covK0 v hv0 hva0),
                      (Finset.mem_sdiff.mp ((hcomps K0 hK0_in).1 hv0)).1⟩))
              · rw [Finset.mem_singleton.mp hvS]
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a0 s0).mpr hs0a0.symm, hs0C⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvB).1,
                (Finset.mem_sdiff.mp ((hcomps K1 hK1_in).1 (hB1_sub hvB))).1⟩)
          exact ruleC_loc_of_sub7 ha0C hs0C ((G.mem_neighborFinset u a0).mp (Finset.mem_inter.mp ha0A).1)
            hs0a0.symm _ hsub7
            (by rw [Finset.card_union_of_disjoint hdisj_B1, Finset.card_union_of_disjoint hdisj_K0_s0,
                  Finset.card_singleton, hK0_4]; omega)
      -- Dispatch `(Ka.card, Kb.card)`!
      have hcases : (Ka.card = 2 ∧ Kb.card = 6) ∨ (Kb.card = 2 ∧ Ka.card = 6) ∨
          (Ka.card = 3 ∧ Kb.card = 5) ∨ (Kb.card = 3 ∧ Ka.card = 5) ∨ (Ka.card = 4 ∧ Kb.card = 4) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h26 Ka Kb hKa_in hKb_in hKab h1 h2
      · exact h26 Kb Ka hKb_in hKa_in hKab.symm h1 h2
      · exact h35 Ka Kb hKa_in hKb_in hKab h1 h2
      · exact h35 Kb Ka hKb_in hKa_in hKab.symm h1 h2
      · obtain ⟨a, haA⟩ := Finset.card_pos.mp (by dsimp [A]; omega : 0 < A.card)
        rcases Finset.mem_union.mp (hK01_eqF Ka Kb hKa_in hKb_in hKab ▸ hA_subF haA) with ha0 | ha1
        · exact h44 Ka Kb hKa_in hKb_in hKab h1 h2 ⟨a, Finset.mem_inter.mpr ⟨haA, ha0⟩⟩
        · exact h44 Kb Ka hKb_in hKa_in hKab.symm h2 h1 ⟨a, Finset.mem_inter.mpr ⟨haA, ha1⟩⟩

/-- **`h11Kernel_proved : H11Kernel G z`** unconditionally (`0 sorry`, `[propext, Classical.choice, Quot.sound]`). -/
theorem h11Kernel_proved {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} :
    H11Kernel G z := by
  classical
  intro u C1 hres hn11 hntough hHP
  have hC1 : C1.card = 9 := by have := resid_C1_card hres; omega
  have hA2 : (G.neighborFinset u ∩ C1).card = 2 := by
    have h1 := hres.2.2.2.2.2.2.2.1
    have h2 := hres.2.2.2.2.2.2.2.2
    omega
  have h_not_tough : ∃ (S_ind : Finset (C1 : Set V)), S_ind.Nonempty ∧
      ∃ f_ind : {w : (C1 : Set V) // w ∉ S_ind} → Fin (S_ind.card + 1),
        Function.Surjective f_ind ∧
        ∀ x y : {w : (C1 : Set V) // w ∉ S_ind}, (G.induce (C1 : Set V)).Adj x y → f_ind x = f_ind y := by
    by_contra hno; push Not at hno
    apply hntough
    intro S_ind hSne f_ind hsurj
    obtain ⟨x, y, hxy, hfne⟩ := hno S_ind hSne f_ind hsurj
    exact ⟨x, y, hxy, hfne⟩
  obtain ⟨S_ind, hSne, f_ind, hsurj_ind, hno_ind⟩ := h_not_tough
  let S : Finset V := S_ind.image Subtype.val
  have hSsub : S ⊆ C1 := fun v hv => by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv; exact w.2
  have hScard : S.card = S_ind.card := Finset.card_image_of_injective S_ind Subtype.val_injective
  have hSpos : 1 ≤ S.card := hScard ▸ Finset.card_pos.mpr hSne
  have hS_le4 : S.card ≤ 4 := by
    have hcard_dom : Fintype.card {w : (C1 : Set V) // w ∉ S_ind} = 9 - S.card := by
      rw [Fintype.card_subtype_compl]; simp only [Finset.coe_sort_coe, Fintype.card_coe, hC1, hScard]
    have hle := Fintype.card_le_of_surjective f_ind hsurj_ind
    rw [Fintype.card_fin, hcard_dom] at hle; omega
  let toInd : {v : V // v ∈ C1 \ S} → {w : (C1 : Set V) // w ∉ S_ind} := fun v =>
    ⟨⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩, fun h =>
      (Finset.mem_sdiff.mp v.2).2 (Finset.mem_image_of_mem Subtype.val h)⟩
  have htoInd_bij : Function.Bijective toInd := by
    refine ⟨fun a b hab => Subtype.ext (congrArg (fun x => x.1.1) hab), fun b => ?_⟩
    have hbC : b.1.1 ∈ C1 := b.1.2
    have hbS : b.1.1 ∉ S := fun h => by
      obtain ⟨w, hwS, hwv⟩ := Finset.mem_image.mp h
      exact b.2 (Subtype.ext hwv.symm ▸ hwS)
    exact ⟨⟨b.1.1, Finset.mem_sdiff.mpr ⟨hbC, hbS⟩⟩, rfl⟩
  let f : {v : V // v ∈ C1 \ S} → Fin (S.card + 1) := fun v =>
    Fin.cast (by omega : S_ind.card + 1 = S.card + 1) (f_ind (toInd v))
  have hf : Function.Surjective f := fun k => by
    obtain ⟨x, hx⟩ := hsurj_ind (Fin.cast (by omega : S.card + 1 = S_ind.card + 1) k)
    obtain ⟨v, rfl⟩ := htoInd_bij.2 x
    exact ⟨v, Fin.ext (by simp [f, hx])⟩
  have hno : ∀ a b : {v : V // v ∈ C1 \ S}, G.Adj a.1 b.1 → f a = f b := fun a b hab => by
    have := hno_ind (toInd a) (toInd b) hab
    exact Fin.ext (by simp [f, this])
  obtain ⟨comps, hcomps, hdisj, hbiU, hsum, hge⟩ :=
    cut_comps_props hres hC1 hSsub (Finset.card_pos.mp (by omega)) f hf hno
  rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4) with h1 | h2 | h3 | h4
  · exact h11k_k1 hres hC1 hSsub h1 hA2 hHP comps hcomps hdisj hbiU hsum hge
  · exact h11k_k2 hres hC1 hSsub h2 hA2 hHP comps hcomps hdisj hbiU hsum hge
  · exact h11k_k3 hres hC1 hSsub h3 hA2 hHP comps hcomps hdisj hbiU hsum hge
  · exact h11k_k4 hres hC1 hSsub h4 hA2 comps hcomps hdisj hbiU hsum hge

/-- **`h11L_proved : H11L G z`** unconditionally (`0 sorry`, `[propext, Classical.choice, Quot.sound]`). -/
theorem h11L_proved {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} : H11L G z :=
  h11L_of_kernel h11Kernel_proved

end WOWII190
