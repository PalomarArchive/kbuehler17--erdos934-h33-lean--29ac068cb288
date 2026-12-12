module

public import Upper.Branch

@[expose] public section

open Finset SimpleGraph

namespace Erdos934.Upper

variable {n : ℕ} {G : SimpleGraph (Fin n)}

namespace Match

variable {u v : Fin n} {φ : ℕ → Fin n} {s : St}

lemma nbr_of_closed (hM : Match G u v φ s) {i : ℕ} (hi : i < s.proc) {w : Fin n}
    (h : G.Adj (φ i) w) : ∃ a, a ∈ s.nbrs i ∧ φ a = w := by
  obtain ⟨a, ha, rfl⟩ := hM.closed i w hi h
  exact ⟨a, mem_nbrs.2 ⟨ha, hM.exact i a hi ha h⟩, rfl⟩

lemma rootOK_true {mode : ℕ} (hM : Match G u v φ s) (hH : Hyp G u v mode) :
    rootOK mode s = true := by
  unfold rootOK
  split
  case isFalse => rfl
  case isTrue hg =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨h2, hm0⟩, hm1⟩ := hg
  have h0 : 0 < s.proc := by omega
  have h1 : 1 < s.proc := by omega
  have r0 := hM.root0
  have r1 := hM.root1
  have hne : ∀ {a b : ℕ}, a ∈ s.nbrs 0 → φ a ≠ φ b → a ≠ b := fun _ h e => h (e ▸ rfl)
  obtain _ | _ | _ | _ | _ | k := mode
  · rfl
  · rfl
  · obtain ⟨w, huw, hwv⟩ := hH.r2 rfl
    rw [← r0] at huw
    obtain ⟨a, ha, rfl⟩ := hM.nbr_of_closed h0 huw
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨a, ha, ?_, ?_⟩
    · rintro rfl; rw [r1] at hwv; exact SimpleGraph.irrefl G hwv
    · rw [← r1] at hwv; exact hM.exact 1 a h1 (mem_nbrs.1 ha).1 hwv.symm
  · obtain ⟨w, z, huw, hwz, hzv, hwv, hzu⟩ := hH.r3 rfl
    rw [← r0] at huw
    rw [← r1] at hzv
    obtain ⟨a, ha, rfl⟩ := hM.nbr_of_closed h0 huw
    obtain ⟨b, hb, rfl⟩ := hM.nbr_of_closed h1 hzv.symm
    have hap : a < s.proc := lt_proc_of_mask hm0 (mem_nbrs.1 ha).2
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨a, ha, ?_, b, hb, ?_, hM.exact a b hap (mem_nbrs.1 hb).1 hwz⟩
    · rintro rfl; exact hwv r1
    · rintro rfl; exact hzu r0
  · obtain ⟨w, c, z, huw, hwc, hcz, hzv, huc, huz, hwz, hwv, hcv⟩ := hH.r4 rfl
    rw [← r0] at huw huc huz
    rw [← r1] at hzv hwv hcv
    obtain ⟨a, ha, rfl⟩ := hM.nbr_of_closed h0 huw
    obtain ⟨b, hb, rfl⟩ := hM.nbr_of_closed h1 hzv.symm
    have hap : a < s.proc := lt_proc_of_mask hm0 (mem_nbrs.1 ha).2
    have hbp : b < s.proc := lt_proc_of_mask hm1 (mem_nbrs.1 hb).2
    obtain ⟨c', hc', rfl⟩ := hM.nbr_of_closed hap hwc
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨a, ha, ?_, b, hb, ⟨?_, ?_⟩, c', hc', ⟨?_, ?_⟩,
      hM.exact b c' hbp (mem_nbrs.1 hc').1 hcz.symm⟩
    · rintro rfl; exact hwv rfl
    · rintro rfl; exact huz rfl
    · rintro rfl; exact hwz rfl
    · rintro rfl; exact huc rfl
    · rintro rfl; exact hcv rfl
  · rfl

lemma adj_of_nbrs (hM : Match G u v φ s) {i j : ℕ} (h : j ∈ s.nbrs i) :
    i < s.nv ∧ j < s.nv ∧ G.Adj (φ i) (φ j) := hM.sound i j (mem_nbrs.1 h).2

lemma cyc3_false {x : ℕ} (hM : Match G u v φ s)
    (ht : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False) : cyc3 s x = false := by
  by_contra hc
  simp only [Bool.not_eq_false, cyc3, List.any_eq_true] at hc
  obtain ⟨y, hy, z, hz, hxz⟩ := hc
  exact ht _ _ _ (hM.adj_of_nbrs hy).2.2 (hM.adj_of_nbrs hz).2.2 (hM.sound x z hxz).2.2.symm

lemma cyc4_false {x : ℕ} (hM : Match G u v φ s)
    (ht : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False) :
    cyc4 s x = false := by
  by_contra hc
  simp only [Bool.not_eq_false, cyc4, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at hc
  obtain ⟨y, hy, z, hz, hyz, w, hw, hwx, hzw⟩ := hc
  obtain ⟨hx, hy', hxy⟩ := hM.adj_of_nbrs hy
  obtain ⟨-, hz', hxz⟩ := hM.adj_of_nbrs hz
  obtain ⟨-, hw', hyw⟩ := hM.adj_of_nbrs hw
  exact ht _ _ _ _ hxy hyw (hM.sound z w hzw).2.2.symm hxz.symm
    (fun e => hwx (hM.inj w x hw' hx e.symm)) (fun e => hyz (hM.inj y z hy' hz' e))

lemma cyc5_false {x : ℕ} (hM : Match G u v φ s)
    (ht : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
      a ≠ c → a ≠ d → b ≠ d → b ≠ e → c ≠ e → False) :
    cyc5 s x = false := by
  by_contra hc
  simp only [Bool.not_eq_false, cyc5, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at hc
  obtain ⟨y, hy, z, hz, hyz, a, ha, ⟨hax, haz⟩, c, hc, ⟨hcx, hcy⟩, hzc⟩ := hc
  obtain ⟨hx, hy', hxy⟩ := hM.adj_of_nbrs hy
  obtain ⟨-, hz', hxz⟩ := hM.adj_of_nbrs hz
  obtain ⟨-, ha', hya⟩ := hM.adj_of_nbrs ha
  obtain ⟨-, hc', hac⟩ := hM.adj_of_nbrs hc
  have I := hM.inj
  exact ht _ _ _ _ _ hxy hya hac (hM.sound z c hzc).2.2.symm hxz.symm
    (fun e => hax (I a x ha' hx e.symm)) (fun e => hcx (I c x hc' hx e.symm))
    (fun e => hcy (I c y hc' hy' e.symm)) (fun e => hyz (I y z hy' hz' e))
    (fun e => haz (I a z ha' hz' e))

lemma cycBad_false {mode x : ℕ} (hM : Match G u v φ s) (hH : Hyp G u v mode) :
    cycBad mode s x = false := by
  simp only [cycBad, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases h : 3 ≤ mode
    · exact Or.inr (hM.cyc3_false (hH.t3 h))
    · exact Or.inl (by omega)
  · by_cases h : 4 ≤ mode
    · exact Or.inr (hM.cyc4_false (hH.t4 h))
    · exact Or.inl (by omega)
  · by_cases h : 5 ≤ mode
    · exact Or.inr (hM.cyc5_false (hH.t5 h))
    · exact Or.inl (by omega)

end Match

/-- Soundness of the checker. -/
theorem refute_sound [DecidableRel G.Adj] {u v : Fin n} {mode : ℕ} (hH : Hyp G u v mode)
    (huv : G.Adj u v) (hdeg : ∀ w, (univ.filter (G.Adj w)).card ≤ 3)
    (hreg : ∀ w y, G.Adj w y → (univ.filter (G.Adj w)).card = 3)
    (hnf : ¬ Erdos934.HasFarEdges G 3) (hm : 23 ≤ G.edgeSet.ncard) :
    ∀ (f : ℕ) (s : St) (φ : ℕ → Fin n), Match G u v φ s → refute mode f s = true → False := by
  intro f
  induction f with
  | zero => intro s φ _ h; simp [refute] at h
  | succ f ih =>
    intro s φ hM h
    simp only [refute, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | h) | h
    · exact hnf (hM.pruneFar_far h)
    · rw [hM.rootOK_true hH] at h; exact Bool.false_ne_true h.symm
    · split at h
      case isTrue hp =>
        have hp' : s.proc = s.nv := by simpa using hp
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · have := hM.leaf_card huv hp' hnf; omega
        · exact hnf (hM.allFar_far h)
      case isFalse hp =>
        have hx : s.proc < s.nv := by
          have := hM.proc_le
          have : s.proc ≠ s.nv := by simpa using hp
          omega
        obtain ⟨S, hS, hchild⟩ := hM.branch hreg hx
        rw [List.all_eq_true] at h
        have hS' := h S hS
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hS'
        obtain ⟨h32, hS'⟩ := hS'
        obtain ⟨φ', hM'⟩ := hchild h32
        rcases hS' with hbad | hr
        · simp only [childBad, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hbad
          rcases hbad with ⟨y, -, hy⟩ | hc
          · have := hM'.deg_le hdeg y; omega
          · rw [hM'.cycBad_false hH] at hc; exact Bool.false_ne_true hc
        · exact ih _ φ' hM' hr

end Erdos934.Upper
