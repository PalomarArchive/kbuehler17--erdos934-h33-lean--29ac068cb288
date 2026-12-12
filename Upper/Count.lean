module

public import H33

@[expose] public section

/-!
# Counting: a vertex of degree at most 2 on an edge forces at most 22 edges

If `G` is subcubic, has no two edges at distance `≥ 3`, and `uv` is an edge with `deg u ≤ 2`,
then every edge lies within distance 2 of `{u, v}`. Counting non-backtracking walks of length
`≤ 3` from the edge gives `|E| ≤ 1 + 7 + 14 = 22` [CCJK22, Claim 16].
-/

open Finset SimpleGraph

namespace Erdos934.Upper

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Neighbours of `a` other than `p`. -/
def N' (a p : Fin n) : Finset (Fin n) := univ.filter fun b => G.Adj a b ∧ b ≠ p

/-- Edges on non-backtracking walks of length `≤ 3` from `r`, starting away from `q`. -/
def Br (r q : Fin n) : Finset (Sym2 (Fin n)) :=
  (N' G r q).biUnion fun a => {s(r, a)} ∪ (N' G a r).biUnion fun b =>
    {s(a, b)} ∪ (N' G b a).biUnion fun c => {s(b, c)}

def T (r q : Fin n) : Finset (Sym2 (Fin n)) := {s(r, q)} ∪ Br G r q ∪ Br G q r

variable {G}

lemma mem_N' {a p b : Fin n} : b ∈ N' G a p ↔ G.Adj a b ∧ b ≠ p := by simp [N']

lemma card_N'_le (hdeg : ∀ w, (univ.filter (G.Adj w)).card ≤ 3) {a p : Fin n} (h : G.Adj a p) :
    (N' G a p).card ≤ 2 := by
  have hsub : N' G a p ⊆ (univ.filter (G.Adj a)).erase p := by
    intro b hb; rw [mem_N'] at hb; simp [hb.1, hb.2]
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simpa using h)] at this
  have := hdeg a; omega

lemma card_Br_le (hdeg : ∀ w, (univ.filter (G.Adj w)).card ≤ 3) (r q : Fin n) :
    (Br G r q).card ≤ (N' G r q).card * 7 := by
  refine Finset.card_biUnion_le_card_mul _ _ _ fun a ha => ?_
  have ha' := (mem_N'.1 ha).1
  refine (Finset.card_union_le _ _).trans ?_
  have : ((N' G a r).biUnion fun b => {s(a, b)} ∪ (N' G b a).biUnion fun c => {s(b, c)}).card
      ≤ 6 := by
    refine (Finset.card_biUnion_le_card_mul _ _ 3 fun b hb => ?_).trans ?_
    · have hb' := (mem_N'.1 hb).1
      refine (Finset.card_union_le _ _).trans ?_
      have : ((N' G b a).biUnion fun c => {s(b, c)}).card ≤ 2 := by
        refine (Finset.card_biUnion_le_card_mul _ _ 1 fun c _ => by simp).trans ?_
        have := card_N'_le hdeg hb'.symm; omega
      simp only [Finset.card_singleton]; omega
    · have := card_N'_le hdeg ha'.symm; omega
  simp only [Finset.card_singleton]; omega

lemma T_comm (r q : Fin n) : T G q r = T G r q := by
  unfold T; rw [Sym2.eq_swap, Finset.union_assoc, Finset.union_assoc, Finset.union_comm (Br G q r)]

lemma lvl0 {r q z : Fin n} (hz : G.Adj r z) : s(r, z) ∈ T G r q := by
  by_cases h : z = q
  · subst h; simp [T]
  · simp only [T, Br, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
    exact Or.inl (Or.inr ⟨z, mem_N'.2 ⟨hz, h⟩, Or.inl rfl⟩)

lemma lvl1 {r q a z : Fin n} (ha : a ∈ N' G r q) (hz : G.Adj a z) : s(a, z) ∈ T G r q := by
  by_cases h : z = r
  · subst h; rw [Sym2.eq_swap]; exact lvl0 (mem_N'.1 ha).1
  · simp only [T, Br, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
    exact Or.inl (Or.inr ⟨a, ha, Or.inr ⟨z, mem_N'.2 ⟨hz, h⟩, Or.inl rfl⟩⟩)

lemma lvl2 {r q a b z : Fin n} (ha : a ∈ N' G r q) (hb : b ∈ N' G a r) (hz : G.Adj b z) :
    s(b, z) ∈ T G r q := by
  by_cases h : z = a
  · subst h; rw [Sym2.eq_swap]; exact lvl1 ha (mem_N'.1 hb).1
  · simp only [T, Br, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
    exact Or.inl (Or.inr ⟨a, ha, Or.inr ⟨b, hb, Or.inr ⟨z, mem_N'.2 ⟨hz, h⟩, rfl⟩⟩⟩)

/-- An edge `yz` with `y` within distance 2 of `r`, where `rq` is an edge, is in `T r q`. -/
lemma covered {r q y z : Fin n} (hrq : G.Adj r q) (hyz : G.Adj y z) (h : G.edist r y ≤ 2) :
    s(y, z) ∈ T G r q := by
  rcases Erdos934.near2 G r y h with rfl | hry | ⟨c, hrc, hcy⟩
  · exact lvl0 hyz
  · by_cases hyq : y = q
    · subst hyq; rw [← T_comm]; exact lvl0 hyz
    · exact lvl1 (mem_N'.2 ⟨hry, hyq⟩) hyz
  · by_cases hyr : y = r
    · subst hyr; exact lvl0 hyz
    by_cases hcq : c = q
    · subst hcq
      rw [← T_comm]
      exact lvl1 (mem_N'.2 ⟨hcy, hyr⟩) hyz
    · exact lvl2 (mem_N'.2 ⟨hrc, hcq⟩) (mem_N'.2 ⟨hcy, hyr⟩) hyz

theorem card_le_22 (hdeg : ∀ w, (univ.filter (G.Adj w)).card ≤ 3)
    (hnf : ¬ Erdos934.HasFarEdges G 3) {u v : Fin n} (huv : G.Adj u v)
    (hu : (univ.filter (G.Adj u)).card ≤ 2) : G.edgeSet.ncard ≤ 22 := by
  have hsub : G.edgeSet ⊆ ↑(T G u v) := by
    intro e he
    induction e using Sym2.ind with
    | _ w x =>
    have hwx : G.Adj w x := he
    have : ∃ a ∈ ({u, v} : Set (Fin n)), ∃ b ∈ ({w, x} : Set (Fin n)), G.edist a b ≤ 2 := by
      by_contra hc
      push Not at hc
      apply hnf
      refine ⟨u, v, w, x, huv, hwx, fun a ha b hb => ?_⟩
      have := hc a ha b hb
      exact Order.add_one_le_of_lt (by simpa using this)
    obtain ⟨a, ha, b, hb, hab⟩ := this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rw [Finset.mem_coe]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact covered huv hwx hab
    · rw [Sym2.eq_swap]; exact covered huv hwx.symm hab
    · rw [← T_comm]; exact covered huv.symm hwx hab
    · rw [← T_comm, Sym2.eq_swap]; exact covered huv.symm hwx.symm hab
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  have h1 := card_Br_le hdeg u v
  have h2 := card_Br_le hdeg v u
  have h3 := card_N'_le hdeg huv.symm
  have h4 : (N' G u v).card ≤ 1 := by
    have hsub : N' G u v ⊆ (univ.filter (G.Adj u)).erase v := by
      intro b hb; rw [mem_N'] at hb; simp [hb.1, hb.2]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (by simpa using huv)] at this
    omega
  unfold T
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le {s(u, v)} (Br G u v)
  simp only [Finset.card_singleton] at this
  omega

end Erdos934.Upper
