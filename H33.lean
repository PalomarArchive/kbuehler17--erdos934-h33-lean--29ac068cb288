module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Erdős Problem 934: `23 ≤ h 3 3`

The extremal graph of Cambie, Cames van Batenburg, de Joannis de Verclos and Kang [CCJK22,
Section 4]: the point-line incidence graph of the Fano plane (the Heawood graph, 14 vertices,
21 edges) with one edge subdivided. It has 15 vertices, 22 edges, maximum degree 3, and any two
of its edges are at distance at most 2 (some endpoint of one is within graph distance 2 of some
endpoint of the other). Hence `22 < h 3 3`.

Vertices `0..6` are the points of the Fano plane, `7..13` the lines `L_i = {i, i+1, i+3} mod 7`
(vertex `7 + i`), and `14` subdivides the incidence edge `0 — L_0`.
-/

open Finset SimpleGraph

namespace Erdos934

/-- The graph `G` has two edges at distance at least `t` (copied from formal-conjectures). -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` (copied from formal-conjectures). -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

/-! ### The extremal graph -/

/-- The 22 edges of the Fano incidence graph with the edge `0 — 7` subdivided by vertex `14`. -/
def edgesL : List (Fin 15 × Fin 15) :=
  [(0, 11), (0, 13), (0, 14), (1, 7), (1, 8), (1, 12), (2, 8), (2, 9), (2, 13), (3, 7), (3, 9),
   (3, 10), (4, 8), (4, 10), (4, 11), (5, 9), (5, 11), (5, 12), (6, 10), (6, 12), (6, 13),
   (7, 14)]

def adjB (a b : Fin 15) : Bool :=
  edgesL.any fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

lemma adjB_symm : ∀ a b : Fin 15, adjB a b = adjB b a := by decide

lemma adjB_irrefl : ∀ a : Fin 15, adjB a a = false := by decide

/-- The extremal graph `F₁₅`. -/
def F : SimpleGraph (Fin 15) where
  Adj a b := adjB a b = true
  symm := ⟨fun a b h => by rw [adjB_symm]; exact h⟩
  loopless := ⟨fun a h => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel F.Adj := fun a b => inferInstanceAs (Decidable (adjB a b = true))

lemma deg_le : ∀ v : Fin 15, (univ.filter (F.Adj v)).card ≤ 3 := by decide

lemma edge_card : F.edgeFinset.card = 22 := by decide

lemma F_edgeSet_ncard : F.edgeSet.ncard = 22 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, edge_card]

lemma F_neighborSet_ncard_le (v : Fin 15) : (F.neighborSet v).ncard ≤ 3 := by
  have e : F.neighborSet v = ↑(univ.filter (F.Adj v)) := by ext; simp
  rw [e, Set.ncard_coe_finset]
  exact deg_le v

/-- `a` and `b` are at distance at most 2 in `F`. -/
def nearB (a b : Fin 15) : Bool :=
  a == b || adjB a b || (List.finRange 15).any fun c => adjB a c && adjB c b

/-- The finite check: any two of the 22 listed edges have endpoints at distance `≤ 2`. -/
lemma all_near : ∀ e ∈ edgesL, ∀ f ∈ edgesL,
    (nearB e.1 f.1 || nearB e.1 f.2 || nearB e.2 f.1 || nearB e.2 f.2) = true := by
  decide +kernel

lemma edist_le_two_of_nearB {a b : Fin 15} (h : nearB a b = true) : F.edist a b ≤ 2 := by
  simp only [nearB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with (rfl | h) | ⟨c, -, hc⟩
  · simp
  · have : F.edist a b = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr h
    rw [this]; decide
  · rw [Bool.and_eq_true] at hc
    have hac : F.Adj a c := hc.1
    have hcb : F.Adj c b := hc.2
    have := SimpleGraph.edist_le (Walk.cons hac (Walk.cons hcb Walk.nil))
    simpa using this

lemma mem_edgesL_of_adj {a b : Fin 15} (h : F.Adj a b) :
    (a, b) ∈ edgesL ∨ (b, a) ∈ edgesL := by
  change adjB a b = true at h
  simp only [adjB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨p1, p2⟩, hp, h⟩ := h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hp
  · exact Or.inr hp

lemma not_three_le_of_le_two {a b : Fin 15} (h : F.edist a b ≤ 2) : ¬ (3 : ℕ∞) ≤ F.edist a b :=
  fun h3 => absurd (h3.trans h) (by decide)

lemma F_not_far : ¬ HasFarEdges F 3 := by
  rintro ⟨u, v, w, x, huv, hwx, H⟩
  have hu : u ∈ ({u, v} : Set (Fin 15)) := by simp
  have hv : v ∈ ({u, v} : Set (Fin 15)) := by simp
  have hw : w ∈ ({w, x} : Set (Fin 15)) := by simp
  have hx : x ∈ ({w, x} : Set (Fin 15)) := by simp
  -- reduce to the two listed edges, in some orientation
  have key : ∀ p q r s : Fin 15, ({p, q} : Set (Fin 15)) = {u, v} → ({r, s} : Set (Fin 15)) = {w, x} →
      (p, q) ∈ edgesL → (r, s) ∈ edgesL → False := by
    intro p q r s hpq hrs hp hr
    have hc := all_near _ hp _ hr
    simp only [Bool.or_eq_true] at hc
    have mp : p ∈ ({u, v} : Set (Fin 15)) := hpq ▸ (by simp)
    have mq : q ∈ ({u, v} : Set (Fin 15)) := hpq ▸ (by simp)
    have mr : r ∈ ({w, x} : Set (Fin 15)) := hrs ▸ (by simp)
    have ms : s ∈ ({w, x} : Set (Fin 15)) := hrs ▸ (by simp)
    rcases hc with ((h | h) | h) | h
    · exact not_three_le_of_le_two (edist_le_two_of_nearB h) (H _ mp _ mr)
    · exact not_three_le_of_le_two (edist_le_two_of_nearB h) (H _ mp _ ms)
    · exact not_three_le_of_le_two (edist_le_two_of_nearB h) (H _ mq _ mr)
    · exact not_three_le_of_le_two (edist_le_two_of_nearB h) (H _ mq _ ms)
  rcases mem_edgesL_of_adj huv with h1 | h1 <;> rcases mem_edgesL_of_adj hwx with h2 | h2
  · exact key u v w x rfl rfl h1 h2
  · exact key u v x w rfl (Set.pair_comm _ _) h1 h2
  · exact key v u w x (Set.pair_comm _ _) rfl h1 h2
  · exact key v u x w (Set.pair_comm _ _) (Set.pair_comm _ _) h1 h2

/-! ### Nonemptiness of the defining set -/

lemma near2 {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (h : G.edist a b ≤ 2) :
    b = a ∨ G.Adj a b ∨ ∃ c, G.Adj a c ∧ G.Adj c b := by
  have hr : G.Reachable a b := by
    by_contra hn
    rw [SimpleGraph.edist_eq_top_of_not_reachable hn] at h
    exact absurd h (by simp)
  obtain ⟨W, hW⟩ := hr.exists_walk_length_eq_edist
  rw [← hW] at h
  have h2 : W.length ≤ 2 := by exact_mod_cast h
  cases W with
  | nil => exact Or.inl rfl
  | cons h1 p =>
    cases p with
    | nil => exact Or.inr (Or.inl h1)
    | cons h2' q =>
      cases q with
      | nil => exact Or.inr (Or.inr ⟨_, h1, h2'⟩)
      | cons h3 r => simp at h2

/-- Adapted from `nonempty_far` in erdos934-kmp-lean (Kevin Buehler), for maximum degree 3:
every edge of a graph without far edges meets the radius-2 ball around a fixed edge. -/
lemma nonempty_far3 (n : ℕ) (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 3) (hm : 100 ≤ G.edgeSet.ncard) :
    HasFarEdges G 3 := by
  classical
  have hnb : ∀ x, (univ.filter (G.Adj x)).card ≤ 3 := by
    intro x
    have := hdeg x
    have e : (G.neighborSet x) = ↑(univ.filter (G.Adj x)) := by ext; simp
    rw [e, Set.ncard_coe_finset] at this
    exact this
  set nb : Fin n → Finset (Fin n) := fun x => univ.filter (G.Adj x) with hnbdef
  have hmem : ∀ x y, y ∈ nb x ↔ G.Adj x y := by intro x y; simp [hnbdef]
  let ball : Fin n → Finset (Fin n) := fun a => insert a (nb a ∪ (nb a).biUnion nb)
  have hball : ∀ a, (ball a).card ≤ 13 := by
    intro a
    have h1 : ((nb a).biUnion nb).card ≤ 9 := by
      refine (Finset.card_biUnion_le_card_mul _ _ 3 (fun x _ => hnb x)).trans ?_
      have : (nb a).card ≤ 3 := hnb a
      omega
    show (insert a (nb a ∪ (nb a).biUnion nb)).card ≤ 13
    have h2 := Finset.card_insert_le a (nb a ∪ (nb a).biUnion nb)
    have h3 := Finset.card_union_le (nb a) ((nb a).biUnion nb)
    have : (nb a).card ≤ 3 := hnb a
    omega
  -- an edge
  have hpos : G.edgeSet.Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero; omega
  obtain ⟨e, he⟩ := hpos
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := Sym2.ind (fun u v => ⟨u, v, rfl⟩) e
  have huv : G.Adj u v := he
  let B : Finset (Fin n) := ball u ∪ ball v
  have hB : B.card ≤ 26 := (Finset.card_union_le _ _).trans (by have := hball u; have := hball v; omega)
  let T : Finset (Sym2 (Fin n)) := B.biUnion fun x => (nb x).image (fun y => s(x, y))
  have hT : T.card ≤ 78 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 3 (fun x _ => ?_)).trans (by omega)
    exact (Finset.card_image_le).trans (hnb x)
  by_contra hcon
  have hsub : G.edgeSet ⊆ ↑T := by
    intro s hs
    obtain ⟨w, x, rfl⟩ : ∃ w x, s = s(w, x) := Sym2.ind (fun u v => ⟨u, v, rfl⟩) s
    have hwx : G.Adj w x := hs
    by_contra hnot
    apply hcon
    refine ⟨u, v, w, x, huv, hwx, ?_⟩
    have hw : w ∈ B → s(w, x) ∈ T := fun hwB =>
      Finset.mem_biUnion.2 ⟨w, hwB, Finset.mem_image.2 ⟨x, (hmem w x).2 hwx, rfl⟩⟩
    have hx : x ∈ B → s(w, x) ∈ T := fun hxB =>
      Finset.mem_biUnion.2 ⟨x, hxB, Finset.mem_image.2 ⟨w, (hmem x w).2 hwx.symm, Sym2.eq_swap⟩⟩
    have hwB : w ∉ B := fun h => hnot (hw h)
    have hxB : x ∉ B := fun h => hnot (hx h)
    have inball : ∀ a, (a = u ∨ a = v) → ∀ b, G.edist a b ≤ 2 → b ∈ B := by
      intro a ha b hab
      have hbb : b ∈ ball a := by
        rcases near2 G a b hab with h | h | ⟨c, h1, h2⟩
        · subst h; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((hmem a b).2 h))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨c, (hmem a c).2 h1, (hmem c b).2 h2⟩))
      rcases ha with rfl | rfl
      · exact Finset.mem_union_left _ hbb
      · exact Finset.mem_union_right _ hbb
    have far : ∀ a, (a = u ∨ a = v) → ∀ b, (b = w ∨ b = x) → (3 : ℕ∞) ≤ G.edist a b := by
      intro a ha b hb
      by_contra hlt
      have h2 : G.edist a b ≤ 2 := by
        have : G.edist a b < 3 := not_le.1 hlt
        generalize G.edist a b = d at this ⊢
        induction d using ENat.recTopCoe with
        | top => simp at this
        | coe k =>
          have : k < 3 := by exact_mod_cast this
          exact_mod_cast (by omega : k ≤ 2)
      have := inball a ha b h2
      rcases hb with rfl | rfl
      · exact hwB this
      · exact hxB this
    intro a ha b hb
    exact far a (by simpa using ha) b (by simpa using hb)
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
  rw [Set.ncard_coe_finset] at this
  omega



/-! ### The lower bound -/

theorem h_three_three_ge : 23 ≤ h 3 3 := by
  unfold h
  refine le_csInf ⟨100, ?_⟩ ?_
  · intro n G hd hm; exact nonempty_far3 n G hd hm
  intro m hm
  by_contra hlt
  have := hm 15 F F_neighborSet_ncard_le (by rw [F_edgeSet_ncard]; omega)
  exact F_not_far this

end Erdos934
