module

public import Upper.Sound

@[expose] public section

open Finset SimpleGraph

namespace Erdos934.Upper

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma mem_subsetsLe : ∀ (k : ℕ) (l S : List ℕ), S.Sublist l → S.length ≤ k → S ∈ subsetsLe k l
  | _, [], S, h, _ => by rw [List.sublist_nil.1 h]; cases ‹ℕ› <;> simp [subsetsLe]
  | 0, y :: l, S, h, hk => by
      have : S = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simp [subsetsLe]
  | k + 1, y :: l, S, h, hk => by
      simp only [subsetsLe, List.mem_append, List.mem_map]
      cases h with
      | cons _ h => exact Or.inl (mem_subsetsLe (k + 1) l S h hk)
      | cons_cons _ h => exact Or.inr ⟨_, mem_subsetsLe k l _ h (by simpa using hk), rfl⟩

namespace Match

variable {u v : Fin n} {φ : ℕ → Fin n} {s : St}

lemma E_congr {φ φ' : ℕ → Fin n} {p : ℕ} (h : ∀ i < p, φ' i = φ i) : E G φ' p = E G φ p := by
  ext e
  simp only [E, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨he, i, hi, hm⟩; exact ⟨he, i, hi, h i hi ▸ hm⟩
  · rintro ⟨he, i, hi, hm⟩; exact ⟨he, i, hi, (h i hi).symm ▸ hm⟩

/-- The branch taken by `G`: its child is in the search and matches `G`. -/
theorem branch [DecidableRel G.Adj] (hM : Match G u v φ s)
    (hreg : ∀ w y, G.Adj w y → (univ.filter (G.Adj w)).card = 3)
    (hx : s.proc < s.nv) :
    ∃ S ∈ branches s, ∀ _ : s.nv + (3 - s.deg s.proc - S.length) ≤ 32,
      ∃ φ', Match G u v φ' (child s S (3 - s.deg s.proc - S.length)) := by
  classical
  set x := s.proc with hxdef
  set cands := (List.range s.nv).filter fun y => decide (x < y) && !s.adj x y with hcands
  set SG := cands.filter fun j => decide (G.Adj (φ x) (φ j)) with hSG
  set A := (List.range s.nv).filter (s.adj x) with hA
  set U := univ.filter (fun w => G.Adj (φ x) w ∧ ∀ j < s.nv, φ j ≠ w) with hU
  set N := univ.filter (G.Adj (φ x)) with hNdef
  have hN : N.card = 3 := by
    obtain ⟨j, hj⟩ := hM.nonisol x hx
    exact hreg _ _ (hM.sound x j hj).2.2
  have memA : ∀ j, j ∈ A ↔ j < s.nv ∧ s.adj x j = true := by intro j; simp [hA]
  have memSG : ∀ j, j ∈ SG ↔
      (j < s.nv ∧ x < j ∧ s.adj x j = false) ∧ G.Adj (φ x) (φ j) := by
    intro j; simp [hSG, hcands]; tauto
  have memU : ∀ w, w ∈ U ↔ G.Adj (φ x) w ∧ ∀ j < s.nv, φ j ≠ w := by intro w; simp [hU]
  have hUN : U ⊆ N := fun w hw => by
    rw [memU] at hw; simpa [hNdef] using hw.1
  have hle : (A ++ SG).length ≤ (N \ U).card := by
    apply hM.length_le
    · refine List.Nodup.append ((List.nodup_range).filter _)
        (((List.nodup_range).filter _).filter _) ?_
      intro j hjA hjS
      rw [memA] at hjA; rw [memSG] at hjS
      rw [hjA.2] at hjS; exact Bool.false_ne_true hjS.1.2.2.symm
    · intro j hj
      rcases List.mem_append.1 hj with h | h
      · exact ((memA j).1 h).1
      · exact ((memSG j).1 h).1.1
    · intro j hj
      have hj' : j < s.nv ∧ G.Adj (φ x) (φ j) := by
        rcases List.mem_append.1 hj with h | h
        · have := (memA j).1 h; exact ⟨this.1, (hM.sound x j this.2).2.2⟩
        · have := (memSG j).1 h; exact ⟨this.1.1, this.2⟩
      rw [Finset.mem_sdiff, memU]
      refine ⟨by simpa [hNdef] using hj'.2, fun h => h.2 j hj'.1 rfl⟩
  have hge : 3 ≤ A.length + SG.length + U.card := by
    rw [← hN]
    calc N.card ≤ ((A.map φ).toFinset ∪ (SG.map φ).toFinset ∪ U).card := by
          apply Finset.card_le_card
          intro w hw
          have hw' : G.Adj (φ x) w := by simpa [hNdef] using hw
          by_cases hl : ∃ j < s.nv, φ j = w
          · obtain ⟨j, hj, rfl⟩ := hl
            by_cases hxj : s.adj x j = true
            · simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
              exact Or.inl (Or.inl ⟨j, (memA j).2 ⟨hj, hxj⟩, rfl⟩)
            · have hxj' : s.adj x j = false := by simpa using hxj
              rcases lt_trichotomy j x with hlt | rfl | hgt
              · exact absurd (hM.adj_symm (hM.exact j x hlt hx hw'.symm)) hxj
              · exact absurd hw' (SimpleGraph.irrefl G)
              · simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
                exact Or.inl (Or.inr ⟨j, (memSG j).2 ⟨⟨hj, hgt, hxj'⟩, hw'⟩, rfl⟩)
          · push Not at hl
            exact Finset.mem_union_right _ ((memU w).2 ⟨hw', hl⟩)
      _ ≤ (A.map φ).toFinset.card + (SG.map φ).toFinset.card + U.card := by
          refine (Finset.card_union_le _ _).trans ?_
          exact Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ A.length + SG.length + U.card := by
          have h1 := List.toFinset_card_le (A.map φ)
          have h2 := List.toFinset_card_le (SG.map φ)
          simp only [List.length_map] at h1 h2
          omega
  have hsd : (N \ U).card = 3 - U.card := by rw [Finset.card_sdiff_of_subset hUN, hN]
  have hdegx : s.deg x = A.length := deg_eq_length s x
  have hUc : U.card ≤ 3 := hN ▸ Finset.card_le_card hUN
  rw [List.length_append, hsd] at hle
  have hlenSG : SG.length ≤ 3 - s.deg x := by omega
  have hnw : 3 - s.deg x - SG.length = U.card := by omega
  refine ⟨SG, mem_subsetsLe _ _ _ List.filter_sublist hlenSG, ?_⟩
  intro h32
  rw [hnw] at h32 ⊢
  have hnv32 := hM.nv_le
  have hS32 : ∀ y ∈ SG, y < 32 := fun y hy => by have := ((memSG y).1 hy).1.1; omega
  have hcadj := child_adj s SG U.card (by omega) hS32 h32
  have hcnv : (child s SG U.card).nv = s.nv + U.card := rfl
  have hcproc : (child s SG U.card).proc = x + 1 := rfl
  have hLlen : U.toList.length = U.card := Finset.length_toList U
  have hLnd : U.toList.Nodup := Finset.nodup_toList U
  set φ' : ℕ → Fin n := fun j => if j < s.nv then φ j else U.toList.getD (j - s.nv) u with hφ'
  have old : ∀ j < s.nv, φ' j = φ j := fun j hj => by simp [hφ', hj]
  have newget : ∀ j, s.nv ≤ j → (h : j - s.nv < U.toList.length) → φ' j = U.toList[j - s.nv] := by
    intro j hj h
    simp only [hφ', show ¬ j < s.nv by omega, ite_false]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  have newU : ∀ j, s.nv ≤ j → j < s.nv + U.card → φ' j ∈ U := by
    intro j hj hj'
    rw [newget j hj (by omega), ← Finset.mem_toList]
    exact List.getElem_mem _
  have newnot : ∀ j, s.nv ≤ j → j < s.nv + U.card → ∀ k < s.nv, φ k ≠ φ' j :=
    fun j hj hj' => ((memU _).1 (newU j hj hj')).2
  have surj : ∀ w ∈ U, ∃ j, s.nv ≤ j ∧ j < s.nv + U.card ∧ φ' j = w := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 ((Finset.mem_toList).2 hw)
    refine ⟨s.nv + t, by omega, by omega, ?_⟩
    rw [newget _ (by omega) (by omega)]
    congr 1; omega
  have hlt0 : 0 < s.nv := by have := hM.two_le; omega
  have hlt1 : 1 < s.nv := by have := hM.two_le; omega
  -- adjacency of the child, as a disjunction
  have cadj : ∀ i j, (child s SG U.card).adj i j = true ↔ s.adj i j = true ∨
      (i = x ∧ (j ∈ SG ∨ (s.nv ≤ j ∧ j < s.nv + U.card))) ∨
      (j = x ∧ (i ∈ SG ∨ (s.nv ≤ i ∧ i < s.nv + U.card))) := hcadj
  -- soundness of child adjacency
  have csound : ∀ i j, (child s SG U.card).adj i j = true →
      i < s.nv + U.card ∧ j < s.nv + U.card ∧ G.Adj (φ' i) (φ' j) := by
    intro i j h
    rcases (cadj i j).1 h with h | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
    · obtain ⟨hi, hj, ha⟩ := hM.sound i j h
      exact ⟨by omega, by omega, by rw [old i hi, old j hj]; exact ha⟩
    · have := (memSG j).1 h
      exact ⟨by omega, by omega, by rw [old _ hx, old j this.1.1]; exact this.2⟩
    · have := (memU _).1 (newU j h.1 h.2)
      exact ⟨by omega, h.2, by rw [old _ hx]; exact this.1⟩
    · have := (memSG i).1 h
      exact ⟨by omega, by omega, by rw [old _ hx, old i this.1.1]; exact this.2.symm⟩
    · have := (memU _).1 (newU i h.1 h.2)
      exact ⟨h.2, by omega, by rw [old _ hx]; exact this.1.symm⟩
  refine ⟨φ', ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x + 1 ≤ s.nv + U.card; omega
  · exact h32
  · show 2 ≤ s.nv + U.card; have := hM.two_le; omega
  · -- injectivity
    intro i j hi hj h
    change i < s.nv + U.card at hi; change j < s.nv + U.card at hj
    by_cases hi' : i < s.nv <;> by_cases hj' : j < s.nv
    · rw [old i hi', old j hj'] at h; exact hM.inj i j hi' hj' h
    · exact absurd (by rw [old i hi'] at h; exact h) (newnot j (by omega) hj i hi')
    · exact absurd (by rw [old j hj'] at h; exact h.symm) (newnot i (by omega) hi j hj')
    · rw [newget i (by omega) (by omega), newget j (by omega) (by omega)] at h
      have := (hLnd.getElem_inj_iff).1 h
      omega
  · intro i j h; exact csound i j h
  · -- exactness at processed labels
    intro i j hi hj ha
    change i < x + 1 at hi; change j < s.nv + U.card at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have hi' : i < s.nv := by omega
      rw [old i hi'] at ha
      by_cases hj' : j < s.nv
      · rw [old j hj'] at ha
        exact (cadj i j).2 (Or.inl (hM.exact i j hi hj' ha))
      · obtain ⟨k, hk, hk'⟩ := hM.closed i _ hi ha
        exact absurd hk' (newnot j (by omega) hj k hk)
    · rw [old _ hx] at ha
      by_cases hj' : j < s.nv
      · rw [old j hj'] at ha
        by_cases hxj : s.adj x j = true
        · exact (cadj x j).2 (Or.inl hxj)
        · rcases lt_trichotomy j x with hlt | rfl | hgt
          · exact absurd (hM.adj_symm (hM.exact j x hlt hx ha.symm)) hxj
          · exact absurd ha (SimpleGraph.irrefl G)
          · exact (cadj x j).2 (Or.inr (Or.inl ⟨rfl, Or.inl
              ((memSG j).2 ⟨⟨hj', hgt, by simpa using hxj⟩, ha⟩)⟩))
      · exact (cadj x j).2 (Or.inr (Or.inl ⟨rfl, Or.inr ⟨by omega, hj⟩⟩))
  · -- closedness at processed labels
    intro i w hi ha
    change i < x + 1 at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [old i (by omega)] at ha
      obtain ⟨k, hk, rfl⟩ := hM.closed i w hi ha
      exact ⟨k, by change k < s.nv + U.card; omega, old k hk⟩
    · rw [old _ hx] at ha
      by_cases hl : ∃ k < s.nv, φ k = w
      · obtain ⟨k, hk, rfl⟩ := hl
        exact ⟨k, by change k < s.nv + U.card; omega, old k hk⟩
      · push Not at hl
        obtain ⟨j, hj1, hj2, hj3⟩ := surj w ((memU w).2 ⟨ha, hl⟩)
        exact ⟨j, hj2, hj3⟩
  · -- symmetry
    intro i j
    apply Bool.eq_iff_iff.2
    rw [cadj i j, cadj j i, hM.symm i j]
    tauto
  · -- no edges between unprocessed labels except the root edge
    intro i j h
    change i < x + 1 ∨ j < x + 1 ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    rcases (cadj i j).1 h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases hM.noUU i j h with h | h | h
      · left; omega
      · right; left; omega
      · right; right; exact h
    · left; omega
    · right; left; omega
  · -- no isolated labels
    intro i hi
    change i < s.nv + U.card at hi
    by_cases hi' : i < s.nv
    · obtain ⟨j, hj⟩ := hM.nonisol i hi'
      exact ⟨j, (cadj i j).2 (Or.inl hj)⟩
    · exact ⟨x, (cadj i x).2 (Or.inr (Or.inr ⟨rfl, Or.inr ⟨by omega, hi⟩⟩))⟩
  · -- listed edges are edges
    intro p hp
    simp only [child, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with (hp | ⟨y, hy, rfl⟩) | ⟨t, ht, rfl⟩
    · exact (cadj _ _).2 (Or.inl (hM.es_adj p hp))
    · exact (cadj _ _).2 (Or.inr (Or.inl ⟨rfl, Or.inl hy⟩))
    · exact (cadj _ _).2 (Or.inr (Or.inl ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩))
  · -- the edge count
    have hE : E G φ' (x + 1) = E G φ (x + 1) := E_congr (fun i hi => old i (by omega))
    change (E G φ' (x + 1) ∪ {s(u, v)}).ncard ≤ (child s SG U.card).es.length
    rw [hE]
    set T : Finset (Sym2 (Fin n)) :=
      (SG.map (fun j => s(φ x, φ j))).toFinset ∪ U.image (fun w => s(φ x, w)) with hT
    have hsub : E G φ (x + 1) ∪ {s(u, v)} ⊆ (E G φ x ∪ {s(u, v)}) ∪ (T : Set (Sym2 (Fin n))) := by
      intro e he
      rcases he with ⟨he, i, hi, hie⟩ | he
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inl (Or.inl ⟨he, i, hi, hie⟩)
        · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hie
          have ha : G.Adj (φ x) w := he
          by_cases hl : ∃ k < s.nv, φ k = w
          · obtain ⟨k, hk, rfl⟩ := hl
            by_cases hxk : s.adj x k = true
            · rcases hM.noUU x k hxk with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · omega
              · exact Or.inl (Or.inl ⟨he, k, h, Sym2.mem_mk_right _ _⟩)
              · refine Or.inl (Or.inr ?_)
                rw [Set.mem_singleton_iff, h1, h2, hM.root0, hM.root1]
              · refine Or.inl (Or.inr ?_)
                rw [Set.mem_singleton_iff, h1, h2, hM.root0, hM.root1, Sym2.eq_swap]
            · rcases lt_trichotomy k x with hlt | rfl | hgt
              · exact Or.inl (Or.inl ⟨he, k, hlt, Sym2.mem_mk_right _ _⟩)
              · exact absurd ha (SimpleGraph.irrefl G)
              · refine Or.inr ?_
                simp only [hT, Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset,
                  List.mem_map]
                exact Or.inl ⟨k, (memSG k).2 ⟨⟨hk, hgt, by simpa using hxk⟩, ha⟩, rfl⟩
          · push Not at hl
            refine Or.inr ?_
            simp only [hT, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image]
            exact Or.inr ⟨w, (memU w).2 ⟨ha, hl⟩, rfl⟩
      · exact Or.inl (Or.inr he)
    have hTc : T.card ≤ SG.length + U.card := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 := List.toFinset_card_le (SG.map (fun j => s(φ x, φ j)))
      have h2 := Finset.card_image_le (s := U) (f := fun w => s(φ x, w))
      simp only [List.length_map] at h1
      omega
    have hlen : (child s SG U.card).es.length = s.es.length + SG.length + U.card := by
      simp [child]; omega
    calc (E G φ (x + 1) ∪ {s(u, v)}).ncard
        ≤ ((E G φ x ∪ {s(u, v)}) ∪ (T : Set (Sym2 (Fin n)))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (E G φ x ∪ {s(u, v)}).ncard + (T : Set (Sym2 (Fin n))).ncard := Set.ncard_union_le _ _
      _ ≤ s.es.length + (SG.length + U.card) := by
          rw [Set.ncard_coe_finset]; have hc := hM.count; rw [← hxdef] at hc; omega
      _ = (child s SG U.card).es.length := by rw [hlen]; omega
  · rw [old 0 hlt0]; exact hM.root0
  · rw [old 1 hlt1]; exact hM.root1

end Match

end Erdos934.Upper
