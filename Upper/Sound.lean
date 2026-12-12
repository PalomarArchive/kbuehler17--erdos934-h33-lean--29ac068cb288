module

public import Upper.Bits
public import H33
public import Mathlib.Tactic.IntervalCases

@[expose] public section

open Finset SimpleGraph

namespace Erdos934.Upper

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The edges of `G` meeting `φ` of a label `< p`. -/
def E (φ : ℕ → Fin n) (p : ℕ) : Set (Sym2 (Fin n)) := {e | e ∈ G.edgeSet ∧ ∃ i < p, φ i ∈ e}

/-- `φ` embeds the labelled graph of state `s` into `G`, exactly at processed labels. -/
structure Match (u v : Fin n) (φ : ℕ → Fin n) (s : St) : Prop where
  proc_le : s.proc ≤ s.nv
  nv_le : s.nv ≤ 32
  two_le : 2 ≤ s.nv
  inj : ∀ i j, i < s.nv → j < s.nv → φ i = φ j → i = j
  sound : ∀ i j, s.adj i j = true → i < s.nv ∧ j < s.nv ∧ G.Adj (φ i) (φ j)
  exact : ∀ i j, i < s.proc → j < s.nv → G.Adj (φ i) (φ j) → s.adj i j = true
  closed : ∀ i w, i < s.proc → G.Adj (φ i) w → ∃ j < s.nv, φ j = w
  symm : ∀ i j, s.adj i j = s.adj j i
  noUU : ∀ i j, s.adj i j = true → i < s.proc ∨ j < s.proc ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  nonisol : ∀ i < s.nv, ∃ j, s.adj i j = true
  es_adj : ∀ p ∈ s.es, s.adj p.1 p.2 = true
  count : (E G φ s.proc ∪ {s(u, v)}).ncard ≤ s.es.length
  root0 : φ 0 = u
  root1 : φ 1 = v

variable {G}

lemma root_adj (i j : ℕ) : root.adj i j = true ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  have e : root.M = 2 ^ 1 ||| 2 ^ 32 := rfl
  simp only [St.adj, e, Nat.testBit_or, Nat.testBit_two_pow, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true]
  omega

lemma match_root {u v : Fin n} (huv : G.Adj u v) :
    Match G u v (fun k => if k = 1 then v else u) root := by
  have hne : u ≠ v := huv.ne
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro i j hi hj h
    change i < 2 at hi; change j < 2 at hj
    interval_cases i <;> interval_cases j <;> simp_all [eq_comm]
  · intro i j h
    rw [root_adj] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, by decide, by simpa using huv⟩
    · exact ⟨by decide, by decide, by simpa using huv.symm⟩
  · intro i j hi; exact absurd hi (Nat.not_lt_zero _)
  · intro i w hi; exact absurd hi (Nat.not_lt_zero _)
  · intro i j
    have h1 := root_adj i j
    have h2 := root_adj j i
    cases h : root.adj i j <;> cases h' : root.adj j i <;> simp_all <;> omega
  · intro i j h
    rw [root_adj] at h; tauto
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · exact ⟨1, (root_adj 0 1).2 (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨0, (root_adj 1 0).2 (Or.inr ⟨rfl, rfl⟩)⟩
  · intro p hp
    simp only [root, List.mem_singleton] at hp
    subst hp; exact (root_adj 0 1).2 (Or.inl ⟨rfl, rfl⟩)
  · have : E G (fun k => if k = 1 then v else u) root.proc = ∅ := by
      ext e; simp [E, root]
    rw [this, Set.empty_union, Set.ncard_singleton]; rfl

namespace Match

variable {u v : Fin n} {φ : ℕ → Fin n} {s : St}

lemma adj_symm (hM : Match G u v φ s) {i j : ℕ} (h : s.adj i j = true) : s.adj j i = true := by
  rwa [hM.symm]

/-- A nodup list of labels whose images lie in `T` has length at most `T.card`. -/
lemma length_le (hM : Match G u v φ s) (L : List ℕ) (hnd : L.Nodup) (hlt : ∀ j ∈ L, j < s.nv)
    (T : Finset (Fin n)) (hT : ∀ j ∈ L, φ j ∈ T) : L.length ≤ T.card := by
  classical
  have hnd' : (L.map φ).Nodup := by
    refine hnd.map_on ?_
    intro x hx y hy hxy
    exact hM.inj x y (hlt x hx) (hlt y hy) hxy
  rw [← List.length_map (f := φ), ← List.toFinset_card_of_nodup hnd']
  apply Finset.card_le_card
  intro w hw
  simp only [List.mem_toFinset, List.mem_map] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  exact hT j hj

lemma deg_eq_length (s : St) (i : ℕ) : s.deg i = ((List.range s.nv).filter (s.adj i)).length := by
  simp [St.deg, List.countP_eq_length_filter]

lemma deg_le [DecidableRel G.Adj] (hM : Match G u v φ s)
    (hdeg : ∀ w, (univ.filter (G.Adj w)).card ≤ 3) (i : ℕ) : s.deg i ≤ 3 := by
  rw [deg_eq_length]
  refine le_trans (hM.length_le _ ((List.nodup_range).filter _) ?_ _ ?_) (hdeg (φ i))
  · intro j hj; simp at hj; exact hj.1
  · intro j hj
    simp only [List.mem_filter, List.mem_range] at hj
    simpa using (hM.sound i j hj.2).2.2

end Match

lemma le_two_of_not_three_le {d : ℕ∞} (h : ¬ (3 : ℕ∞) ≤ d) : d ≤ 2 := by
  have : d < 3 := not_le.1 h
  induction d using ENat.recTopCoe with
  | top => simp at this
  | coe k =>
    have : k < 3 := by exact_mod_cast this
    exact_mod_cast (by omega : k ≤ 2)

lemma mem_nbrs {s : St} {i j : ℕ} : j ∈ s.nbrs i ↔ j < s.nv ∧ s.adj i j = true := by
  simp [St.nbrs]

lemma lt_proc_of_mask {s : St} {a b : ℕ} (hm : s.m a < 2 ^ s.proc) (h : s.adj a b = true) :
    b < s.proc := by
  rw [← St.testBit_m] at h
  have := Nat.ge_two_pow_of_testBit h
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt this hm)

/-- Hypotheses of a search mode about `G` and the root edge `uv`. -/
structure Hyp (G : SimpleGraph (Fin n)) (u v : Fin n) (mode : ℕ) : Prop where
  r2 : mode = 2 → ∃ w, G.Adj u w ∧ G.Adj w v
  r3 : mode = 3 → ∃ w z, G.Adj u w ∧ G.Adj w z ∧ G.Adj z v ∧ w ≠ v ∧ z ≠ u
  r4 : mode = 4 → ∃ w c z, G.Adj u w ∧ G.Adj w c ∧ G.Adj c z ∧ G.Adj z v ∧ u ≠ c ∧ u ≠ z ∧
    w ≠ z ∧ w ≠ v ∧ c ≠ v
  t3 : 3 ≤ mode → ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False
  t4 : 4 ≤ mode → ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d →
    False
  t5 : 5 ≤ mode → ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
    a ≠ c → a ≠ d → b ≠ d → b ≠ e → c ≠ e → False

namespace Match

variable {u v : Fin n} {φ : ℕ → Fin n} {s : St}

lemma farc_sound (hM : Match G u v φ s) {a c : ℕ} (h : farc s a c = true) (hc : c < s.nv) :
    (3 : ℕ∞) ≤ G.edist (φ a) (φ c) := by
  simp only [farc, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hac⟩, hadj⟩, hmask⟩, hor⟩ := h
  have ha' : a < s.nv := lt_of_lt_of_le ha hM.proc_le
  by_contra hlt
  rcases Erdos934.near2 G _ _ (le_two_of_not_three_le hlt) with heq | hadj' | ⟨w, h1, h2⟩
  · exact hac (hM.inj a c ha' hc heq.symm)
  · rw [hM.exact a c ha hc hadj'] at hadj; exact Bool.false_ne_true hadj.symm
  · obtain ⟨b, hb, rfl⟩ := hM.closed a w ha h1
    have hab : s.adj a b = true := hM.exact a b ha hb h1
    have hcb : s.adj c b = true := by
      rcases hor with hcp | hm
      · exact hM.exact c b hcp hb h2.symm
      · have hbp := lt_proc_of_mask hm hab
        exact hM.adj_symm (hM.exact b c hbp hc h2)
    have : (s.m a &&& s.m c).testBit b = true := by
      rw [Nat.testBit_land, St.testBit_m, St.testBit_m, hab, hcb]; rfl
    rw [hmask] at this; simp at this

lemma fc_sound (hM : Match G u v φ s) {a c : ℕ} (h : fc s a c = true) (ha : a < s.nv)
    (hc : c < s.nv) : (3 : ℕ∞) ≤ G.edist (φ a) (φ c) := by
  simp only [fc, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hM.farc_sound h hc
  · rw [SimpleGraph.edist_comm]; exact hM.farc_sound h ha

lemma doomed_far (hM : Match G u v φ s) {e f : ℕ × ℕ} (he : e ∈ s.es) (hf : f ∈ s.es)
    (h : doomed s e f = true) : Erdos934.HasFarEdges G 3 := by
  obtain ⟨he1, he2, hea⟩ := hM.sound _ _ (hM.es_adj e he)
  obtain ⟨hf1, hf2, hfa⟩ := hM.sound _ _ (hM.es_adj f hf)
  simp only [doomed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h11, h12⟩, h21⟩, h22⟩ := h
  refine ⟨φ e.1, φ e.2, φ f.1, φ f.2, hea, hfa, ?_⟩
  intro a ha b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hM.fc_sound h11 he1 hf1
  · exact hM.fc_sound h12 he1 hf2
  · exact hM.fc_sound h21 he2 hf1
  · exact hM.fc_sound h22 he2 hf2

lemma pruneFar_far (hM : Match G u v φ s) (h : pruneFar s = true) :
    Erdos934.HasFarEdges G 3 := by
  unfold pruneFar at h
  split at h
  · exact absurd h (by decide)
  · simp only [List.any_eq_true, List.mem_filter] at h
    obtain ⟨e, ⟨he, -⟩, f, hf, hd⟩ := h
    exact hM.doomed_far he hf hd

lemma allFar_far (hM : Match G u v φ s) (h : allFar s = true) : Erdos934.HasFarEdges G 3 := by
  simp only [allFar, List.any_eq_true] at h
  obtain ⟨e, he, f, hf, hd⟩ := h
  exact hM.doomed_far he hf hd

lemma walk_closed (hM : Match G u v φ s) (hp : s.proc = s.nv) :
    ∀ {x y : Fin n} (p : G.Walk x y), (∃ i < s.nv, φ i = x) → ∃ j < s.nv, φ j = y := by
  intro x y p
  induction p with
  | nil => exact id
  | cons h p ih =>
    rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hj'⟩ := hM.closed i _ (hp ▸ hi) h
    exact ih ⟨j, hj, hj'⟩

lemma leaf_card (hM : Match G u v φ s) (huv : G.Adj u v) (hp : s.proc = s.nv)
    (hnf : ¬ Erdos934.HasFarEdges G 3) :
    G.edgeSet.ncard ≤ s.es.length := by
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hM.count
  intro e he
  left
  refine ⟨he, ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := he
  by_contra hno
  push Not at hno
  have hna : ∀ i < s.nv, φ i ≠ a := fun i hi h => hno i (hp ▸ hi) (h ▸ Sym2.mem_mk_left _ _)
  have hnb : ∀ i < s.nv, φ i ≠ b := fun i hi h => hno i (hp ▸ hi) (h ▸ Sym2.mem_mk_right _ _)
  apply hnf
  have hu : φ 0 = u := hM.root0
  have hv : φ 1 = v := hM.root1
  have h2 := hM.two_le
  have far : ∀ i < s.nv, ∀ y, (∀ j < s.nv, φ j ≠ y) → (3 : ℕ∞) ≤ G.edist (φ i) y := by
    intro i hi y hy
    rw [SimpleGraph.edist_eq_top_of_not_reachable]
    · exact le_top
    · rintro ⟨p⟩
      obtain ⟨j, hj, hj'⟩ := hM.walk_closed hp p ⟨i, hi, rfl⟩
      exact hy j hj hj'
  refine ⟨u, v, a, b, huv, hab, ?_⟩
  intro x hx y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  have hy' : ∀ j < s.nv, φ j ≠ y := by rcases hy with rfl | rfl; exact hna; exact hnb
  rcases hx with rfl | rfl
  · rw [← hu]; exact far 0 (by omega) y hy'
  · rw [← hv]; exact far 1 (by omega) y hy'

end Match

end Erdos934.Upper
