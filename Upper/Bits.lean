module

public import Upper.Check

@[expose] public section

namespace Erdos934.Upper

lemma testBit_maskOf (S : List ℕ) (k : ℕ) : (maskOf S).testBit k = true ↔ k ∈ S := by
  induction S with
  | nil => simp [maskOf]
  | cons y l ih =>
    simp only [maskOf, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons,
      decide_eq_true_eq]
    tauto

lemma testBit_newMask (nv k j : ℕ) : (newMask nv k).testBit j = true ↔ nv ≤ j ∧ j < nv + k := by
  induction k with
  | zero => simp [newMask]
  | succ k ih =>
    simp only [newMask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq]
    omega

lemma testBit_colMask (x : ℕ) (S : List ℕ) (t : ℕ) :
    (colMask x S).testBit t = true ↔ ∃ y ∈ S, 32 * y + x = t := by
  induction S with
  | nil => simp [colMask]
  | cons y l ih =>
    simp only [colMask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨z, hz, rfl⟩ | rfl)
      · exact ⟨z, Or.inr hz, rfl⟩
      · exact ⟨y, Or.inl rfl, rfl⟩
    · rintro ⟨z, rfl | hz, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨z, hz, rfl⟩

lemma testBit_newCol (nv x k t : ℕ) :
    (newCol nv x k).testBit t = true ↔ ∃ i < k, 32 * (nv + i) + x = t := by
  induction k with
  | zero => simp [newCol]
  | succ k ih =>
    simp only [newCol, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr rfl

lemma St.testBit_m (s : St) (i j : ℕ) : (s.m i).testBit j = s.adj i j := by
  unfold St.m St.adj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

lemma St.adj_lt (s : St) {i j : ℕ} (h : s.adj i j = true) : j < 32 := by
  simp [St.adj] at h; exact h.1

/-- Adjacency in a child. -/
lemma child_adj (s : St) (S : List ℕ) (nw : ℕ) (hx : s.proc < 32) (hS : ∀ y ∈ S, y < 32)
    (hnv : s.nv + nw ≤ 32) (i j : ℕ) :
    (child s S nw).adj i j = true ↔ s.adj i j = true ∨
      (i = s.proc ∧ (j ∈ S ∨ (s.nv ≤ j ∧ j < s.nv + nw))) ∨
      (j = s.proc ∧ (i ∈ S ∨ (s.nv ≤ i ∧ i < s.nv + nw))) := by
  simp only [St.adj, child, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, testBit_colMask, testBit_newCol, testBit_maskOf,
    testBit_newMask]
  constructor
  · rintro ⟨hj, (((h | ⟨hle, h | h⟩) | ⟨y, hy, hyt⟩) | ⟨t, ht, hte⟩)⟩
    · exact Or.inl ⟨hj, h⟩
    · have hi : i = s.proc := by
        by_contra hne
        have : 32 ≤ 32 * i + j - 32 * s.proc := by
          have : s.proc < i := by omega
          omega
        have := hS _ h; omega
      subst hi
      refine Or.inr (Or.inl ⟨rfl, Or.inl ?_⟩)
      have e : 32 * s.proc + j - 32 * s.proc = j := by omega
      rwa [e] at h
    · have hi : i = s.proc := by
        by_contra hne
        have : s.proc < i := by omega
        omega
      subst hi
      refine Or.inr (Or.inl ⟨rfl, Or.inr ?_⟩)
      have e : 32 * s.proc + j - 32 * s.proc = j := by omega
      rwa [e] at h
    · have h1 : j = s.proc := by omega
      have h2 : i = y := by omega
      subst h1 h2
      exact Or.inr (Or.inr ⟨rfl, Or.inl hy⟩)
    · have h1 : j = s.proc := by omega
      have h2 : i = s.nv + t := by omega
      subst h1 h2
      exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)
  · rintro (⟨hj, h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩)
    · exact ⟨hj, Or.inl (Or.inl (Or.inl h))⟩
    · have := hS _ h
      refine ⟨this, Or.inl (Or.inl (Or.inr ⟨by omega, Or.inl ?_⟩))⟩
      have e : 32 * s.proc + j - 32 * s.proc = j := by omega
      rwa [e]
    · refine ⟨by omega, Or.inl (Or.inl (Or.inr ⟨by omega, Or.inr ?_⟩))⟩
      have e : 32 * s.proc + j - 32 * s.proc = j := by omega
      rw [e]; omega
    · exact ⟨hx, Or.inl (Or.inr ⟨i, h, rfl⟩)⟩
    · exact ⟨hx, Or.inr ⟨i - s.nv, by omega, by omega⟩⟩

end Erdos934.Upper
