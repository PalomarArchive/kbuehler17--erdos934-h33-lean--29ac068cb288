module

public import Upper.Split

@[expose] public section

/-!
# State-carrying top checker

`refuteT` computes the same Boolean as `refuteP`, but carries the current node instead of
recomputing `nodeAt p` from the root. It is used only to make the kernel check of the top of each
mode cheaper; `refuteT_eq` transfers the result to `refuteP`.
-/

namespace Erdos934.Upper

def refuteT (mode : ℕ) (Lp : List (List ℕ)) : ℕ → List ℕ → St → Bool
  | 0, _, _ => false
  | f + 1, p, s => Lp.contains p ||
    (pruneFar s || !rootOK mode s ||
      (if s.proc == s.nv then s.es.length ≤ 22 || allFar s
       else (List.range (branches s).length).all fun i =>
         decide ((step s i).nv ≤ 32) &&
           (childBad mode s ((branches s).getD i []) ||
             refuteT mode Lp f (i :: p) (step s i))))

theorem refuteT_eq (mode : ℕ) (Lp : List (List ℕ)) :
    ∀ (f : ℕ) (p : List ℕ), refuteT mode Lp f p (nodeAt p) = refuteP mode Lp f p := by
  intro f
  induction f with
  | zero => intro p; simp [refuteT, refuteP]
  | succ f ih =>
    intro p
    simp only [refuteT, refuteP]
    congr 1
    congr 1
    split
    · rfl
    · apply List.all_congr rfl
      intro i
      rw [← ih (i :: p)]
      rfl

/-! ## Paths encoded as numbers

`Lp.contains p` on lists of lists is slow in the kernel. Paths are encoded injectively as natural
numbers, so membership is a scan with the kernel-accelerated `Nat.beq`. -/

def enc : List ℕ → ℕ
  | [] => 0
  | i :: p => Nat.pair i (enc p) + 1

theorem enc_inj : ∀ {p q : List ℕ}, enc p = enc q → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [enc] at h
  | _ :: _, [], h => by simp [enc] at h
  | i :: p, j :: q, h => by
    simp only [enc, Nat.add_right_cancel_iff] at h
    have h' := congrArg Nat.unpair h
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h'
    rw [h'.1, enc_inj h'.2]

def memN (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memN x ys

theorem memN_map (p : List ℕ) : ∀ Lp : List (List ℕ), memN (enc p) (Lp.map enc) = Lp.contains p
  | [] => rfl
  | q :: Lp => by
    simp only [List.map_cons, memN, List.contains_cons, memN_map p Lp]
    congr 1
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]
    exact ⟨fun h => enc_inj h, fun h => by rw [h]⟩

def refuteE (mode : ℕ) (Le : List ℕ) : ℕ → ℕ → St → Bool
  | 0, _, _ => false
  | f + 1, e, s => memN e Le ||
    (pruneFar s || !rootOK mode s ||
      (if s.proc == s.nv then s.es.length ≤ 22 || allFar s
       else (List.range (branches s).length).all fun i =>
         decide ((step s i).nv ≤ 32) &&
           (childBad mode s ((branches s).getD i []) ||
             refuteE mode Le f (Nat.pair i e + 1) (step s i))))

theorem refuteE_eq (mode : ℕ) (Lp : List (List ℕ)) :
    ∀ (f : ℕ) (p : List ℕ), refuteE mode (Lp.map enc) f (enc p) (nodeAt p) = refuteP mode Lp f p := by
  intro f
  induction f with
  | zero => intro p; simp [refuteE, refuteP]
  | succ f ih =>
    intro p
    simp only [refuteE, refuteP, memN_map]
    congr 1
    congr 1
    split
    · rfl
    · apply List.all_congr rfl
      intro i
      rw [← ih (i :: p)]
      rfl

theorem refuteP_of_E {mode : ℕ} {Lp : List (List ℕ)} {Le : List ℕ} (hL : Lp.map enc = Le)
    (h : refuteE mode Le 40 0 root = true) : refuteP mode Lp 40 [] = true := by
  rw [← refuteE_eq, ← hL] at *; exact h

/-! ## Bucketed lookup

For the largest mode the scan over all encoded paths is still too costly in the kernel, so the
encoded paths are split into `K` buckets by residue mod `K`. -/

def bucket (K : ℕ) (Le : List ℕ) : List (List ℕ) :=
  (List.range K).map fun r => Le.filter fun y => y % K == r

theorem memN_filter (e K : ℕ) : ∀ Le : List ℕ,
    memN e (Le.filter fun y => y % K == e % K) = memN e Le
  | [] => rfl
  | y :: ys => by
    by_cases h : y % K = e % K
    · simp [List.filter_cons, h, memN, memN_filter e K ys]
    · have hne : Nat.beq e y = false := by
        cases hb : Nat.beq e y
        · rfl
        · exact absurd (by rw [Nat.eq_of_beq_eq_true hb]) h
      simp [List.filter_cons, h, memN, hne, memN_filter e K ys]

theorem memN_bucket {K : ℕ} (hK : 0 < K) (e : ℕ) (Le : List ℕ) :
    memN e ((bucket K Le).getD (e % K) []) = memN e Le := by
  have hlt : e % K < K := Nat.mod_lt _ hK
  simp only [bucket, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
    Option.map_some, Option.getD_some]
  exact memN_filter e K Le

def refuteB (mode K : ℕ) (B : List (List ℕ)) : ℕ → ℕ → St → Bool
  | 0, _, _ => false
  | f + 1, e, s => memN e (B.getD (e % K) []) ||
    (pruneFar s || !rootOK mode s ||
      (if s.proc == s.nv then s.es.length ≤ 22 || allFar s
       else (List.range (branches s).length).all fun i =>
         decide ((step s i).nv ≤ 32) &&
           (childBad mode s ((branches s).getD i []) ||
             refuteB mode K B f (Nat.pair i e + 1) (step s i))))

theorem refuteB_eq {K : ℕ} (hK : 0 < K) (mode : ℕ) (Le : List ℕ) :
    ∀ (f e : ℕ) (s : St), refuteB mode K (bucket K Le) f e s = refuteE mode Le f e s := by
  intro f
  induction f with
  | zero => intro e s; simp [refuteB, refuteE]
  | succ f ih =>
    intro e s
    simp only [refuteB, refuteE, memN_bucket hK, ih]

theorem refuteP_of_B {mode K : ℕ} {Lp : List (List ℕ)} {B : List (List ℕ)} (hK : 0 < K)
    (hB : bucket K (Lp.map enc) = B)
    (h : refuteB mode K B 40 0 root = true) : refuteP mode Lp 40 [] = true := by
  rw [← refuteE_eq, ← refuteB_eq hK, hB]; exact h

end Erdos934.Upper
