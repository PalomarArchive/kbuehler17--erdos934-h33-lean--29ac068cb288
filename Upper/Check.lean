module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Sublists
public import Mathlib.Tactic.Common

@[expose] public section

/-!
# A search checker for `h 3 3 ≤ 23`

A state is a partially explored subcubic graph on labels `0, …, nv - 1`, grown from the root edge
`0 — 1`. Labels `< proc` are *processed*: all their neighbours are labelled and their adjacency is
exact. `m i` is the adjacency bitmask of label `i`; `es` lists the edges found so far.
-/

namespace Erdos934.Upper

structure St where
  nv : ℕ
  proc : ℕ
  /-- all adjacency masks packed: bit `32 * i + j` is set iff `i ~ j` -/
  M : ℕ
  es : List (ℕ × ℕ)

namespace St

/-- the adjacency mask of label `i` -/
def m (s : St) (i : ℕ) : ℕ := (s.M >>> (32 * i)) % 2 ^ 32

def adj (s : St) (i j : ℕ) : Bool := decide (j < 32) && s.M.testBit (32 * i + j)

/-- The labelled `H`-neighbours of `i`. -/
def nbrs (s : St) (i : ℕ) : List ℕ := (List.range s.nv).filter (s.adj i)

def deg (s : St) (i : ℕ) : ℕ := (List.range s.nv).countP (s.adj i)

end St

def maskOf : List ℕ → ℕ
  | [] => 0
  | y :: l => maskOf l ||| 2 ^ y

def newMask (nv : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => newMask nv k ||| 2 ^ (nv + k)

def colMask (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => colMask x l ||| 2 ^ (32 * y + x)

def newCol (nv x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => newCol nv x k ||| 2 ^ (32 * (nv + k) + x)

/-- Process label `x = s.proc`: join it to the labels in `S` and to `nw` fresh labels. -/
def child (s : St) (S : List ℕ) (nw : ℕ) : St :=
  let x := s.proc
  let sm := maskOf S
  let nm := newMask s.nv nw
  { nv := s.nv + nw
    proc := x + 1
    M := s.M ||| ((sm ||| nm) <<< (32 * x)) ||| colMask x S ||| newCol s.nv x nw
    es := s.es ++ S.map (fun y => (x, y)) ++ (List.range nw).map (fun i => (x, s.nv + i)) }

/-- All sublists of `l` of length at most `k`. -/
def subsetsLe : ℕ → List ℕ → List (List ℕ)
  | _, [] => [[]]
  | 0, _ :: _ => [[]]
  | k + 1, y :: l => subsetsLe (k + 1) l ++ (subsetsLe k l).map (y :: ·)

/-- Certified far: `a` is processed, and `a`, `c` are at distance `> 2` in every completion. -/
def farc (s : St) (a c : ℕ) : Bool :=
  a < s.proc && a != c && !s.adj a c && (s.m a &&& s.m c) == 0 &&
    (c < s.proc || s.m a < 2 ^ s.proc)

def fc (s : St) (a c : ℕ) : Bool := farc s a c || farc s c a

def doomed (s : St) (e f : ℕ × ℕ) : Bool :=
  fc s e.1 f.1 && fc s e.1 f.2 && fc s e.2 f.1 && fc s e.2 f.2

/-- Doomed pairs among edges at the last processed label. -/
def pruneFar (s : St) : Bool :=
  match s.proc with
  | 0 => false
  | x + 1 => (s.es.filter (fun e => e.1 == x || e.2 == x)).any fun e => s.es.any (doomed s e)

def allFar (s : St) : Bool := s.es.any fun e => s.es.any (doomed s e)

/-- Short cycles through label `x` (lengths 3, 4, 5, as enabled by `g`). -/
def cyc3 (s : St) (x : ℕ) : Bool :=
  (s.nbrs x).any fun y => (s.nbrs y).any fun z => s.adj x z
def cyc4 (s : St) (x : ℕ) : Bool :=
  (s.nbrs x).any fun y => (s.nbrs x).any fun z => y != z &&
    (s.nbrs y).any fun w => w != x && s.adj z w
def cyc5 (s : St) (x : ℕ) : Bool :=
  (s.nbrs x).any fun y => (s.nbrs x).any fun z => y != z &&
    (s.nbrs y).any fun a => a != x && a != z &&
      (s.nbrs a).any fun c => c != x && c != y && s.adj z c

/-- Mode `2`: root edge in a triangle; `3`: in a 4-cycle, no triangles; `4`: in a 5-cycle, no
triangles or 4-cycles; `5`: no triangles, 4-cycles or 5-cycles. -/
def rootOK (mode : ℕ) (s : St) : Bool :=
  if 2 ≤ s.proc && s.m 0 < 2 ^ s.proc && s.m 1 < 2 ^ s.proc then
    match mode with
    | 2 => (s.nbrs 0).any fun a => a != 1 && s.adj 1 a
    | 3 => (s.nbrs 0).any fun a => a != 1 && (s.nbrs 1).any fun b => b != 0 && s.adj a b
    | 4 => (s.nbrs 0).any fun a => a != 1 && (s.nbrs 1).any fun b => b != 0 && a != b &&
        (s.nbrs a).any fun c => c != 0 && c != 1 && s.adj b c
    | _ => true
  else true

def cycBad (mode : ℕ) (c : St) (x : ℕ) : Bool :=
  (3 ≤ mode && cyc3 c x) || (4 ≤ mode && cyc4 c x) || (5 ≤ mode && cyc5 c x)

def branches (s : St) : List (List ℕ) :=
  subsetsLe (3 - s.deg s.proc)
    ((List.range s.nv).filter fun y => decide (s.proc < y) && !s.adj s.proc y)

/-- A child is rejected if a label gets degree `> 3` or a forbidden short cycle appears. -/
def childBad (mode : ℕ) (s : St) (S : List ℕ) : Bool :=
  let c := child s S (3 - s.deg s.proc - S.length)
  S.any (fun y => 3 < c.deg y) || cycBad mode c s.proc

def refute (mode : ℕ) : ℕ → St → Bool
  | 0, _ => false
  | f + 1, s =>
    pruneFar s || !rootOK mode s ||
      (if s.proc == s.nv then s.es.length ≤ 22 || allFar s
       else (branches s).all fun S =>
         decide ((child s S (3 - s.deg s.proc - S.length)).nv ≤ 32) &&
           (childBad mode s S || refute mode f (child s S (3 - s.deg s.proc - S.length))))

def root : St where
  nv := 2
  proc := 0
  M := 2 ||| 2 ^ 32
  es := [(0, 1)]

/-- Node counter, for estimates only. -/
def count (mode : ℕ) : ℕ → St → ℕ
  | 0, _ => 1
  | f + 1, s =>
    if pruneFar s || !rootOK mode s then 1 else
      if s.proc == s.nv then 1 else
        1 + ((branches s).map fun S =>
          if childBad mode s S then 0 else count mode f (child s S (3 - s.deg s.proc - S.length))).sum

end Erdos934.Upper
