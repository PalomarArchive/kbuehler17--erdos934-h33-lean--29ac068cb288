module

public import Upper.Main

@[expose] public section

/-!
# Splitting the search into separately checked subtrees

Nodes are addressed by paths of branch indices (most recent first). `refuteP` explores the top of
the tree and stops at the paths in `Lp`, whose subtrees are refuted by separate theorems.
-/

open Finset SimpleGraph

namespace Erdos934.Upper

def step (s : St) (i : ℕ) : St :=
  child s ((branches s).getD i []) (3 - s.deg s.proc - ((branches s).getD i []).length)

def nodeAt : List ℕ → St
  | [] => root
  | i :: p => step (nodeAt p) i

def refuteP (mode : ℕ) (Lp : List (List ℕ)) : ℕ → List ℕ → Bool
  | 0, _ => false
  | f + 1, p => Lp.contains p ||
    (pruneFar (nodeAt p) || !rootOK mode (nodeAt p) ||
      (if (nodeAt p).proc == (nodeAt p).nv then (nodeAt p).es.length ≤ 22 || allFar (nodeAt p)
       else (List.range (branches (nodeAt p)).length).all fun i =>
         decide ((step (nodeAt p) i).nv ≤ 32) &&
           (childBad mode (nodeAt p) ((branches (nodeAt p)).getD i []) ||
             refuteP mode Lp f (i :: p))))

/-- Subtree sizes, for choosing the split (not used in proofs). -/
def sizeAt (mode : ℕ) (f : ℕ) (p : List ℕ) : ℕ := count mode f (nodeAt p)

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem refuteP_sound [DecidableRel G.Adj] {u v : Fin n} {mode : ℕ} {Lp : List (List ℕ)}
    (hH : Hyp G u v mode)
    (huv : G.Adj u v) (hdeg : ∀ w, (univ.filter (G.Adj w)).card ≤ 3)
    (hreg : ∀ w y, G.Adj w y → (univ.filter (G.Adj w)).card = 3)
    (hnf : ¬ Erdos934.HasFarEdges G 3) (hm : 23 ≤ G.edgeSet.ncard)
    (hL : ∀ p ∈ Lp, ∀ φ, Match G u v φ (nodeAt p) → False) :
    ∀ (f : ℕ) (p : List ℕ) (φ : ℕ → Fin n), Match G u v φ (nodeAt p) →
      refuteP mode Lp f p = true → False := by
  intro f
  induction f with
  | zero => intro p φ _ h; simp [refuteP] at h
  | succ f ih =>
    intro p φ hM h
    simp only [refuteP, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
    rcases h with h | (h | h) | h
    · exact hL p h φ hM
    · exact hnf (hM.pruneFar_far h)
    · rw [hM.rootOK_true hH] at h; exact Bool.false_ne_true h.symm
    · split at h
      case isTrue hp =>
        have hp' : (nodeAt p).proc = (nodeAt p).nv := by simpa using hp
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with h | h
        · have := hM.leaf_card huv hp' hnf; omega
        · exact hnf (hM.allFar_far h)
      case isFalse hp =>
        have hx : (nodeAt p).proc < (nodeAt p).nv := by
          have := hM.proc_le
          have : (nodeAt p).proc ≠ (nodeAt p).nv := by simpa using hp
          omega
        obtain ⟨S, hS, hchild⟩ := hM.branch hreg hx
        obtain ⟨i, hi, hiS⟩ := List.mem_iff_getElem.1 hS
        have hget : (branches (nodeAt p)).getD i [] = S := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hiS
        rw [List.all_eq_true] at h
        have hS' := h i (List.mem_range.2 hi)
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hS'
        obtain ⟨h32, hS'⟩ := hS'
        have hstep : step (nodeAt p) i =
            child (nodeAt p) S (3 - (nodeAt p).deg (nodeAt p).proc - S.length) := by
          simp only [step, hget]
        rw [hstep] at h32
        obtain ⟨φ', hM'⟩ := hchild h32
        rcases hS' with hbad | hr
        · rw [hget] at hbad
          simp only [childBad, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hbad
          rcases hbad with ⟨y, -, hy⟩ | hc
          · have := hM'.deg_le hdeg y; omega
          · rw [hM'.cycBad_false hH] at hc; exact Bool.false_ne_true hc
        · have hM'' : Match G u v φ' (nodeAt (i :: p)) := by
            show Match G u v φ' (step (nodeAt p) i); rw [hstep]; exact hM'
          exact ih _ φ' hM'' hr

end Erdos934.Upper
