module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.ByContra
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# The proper hat guessing number of the hourglass is 6

In the proper hat guessing game on a graph `G` with `q` colours, an adversary gives every vertex a
colour so that adjacent vertices get different colours. Each vertex sees the colours of its
neighbours and guesses its own colour. The players fix their strategy in advance and win if, for
every proper colouring, at least one vertex guesses correctly. The proper hat guessing number
`HG_P(G)` is the largest `q` for which the players win.

Adriaensen, Bentley, Bishnoi, Cames van Batenburg, Kreiger, van der Kuil, Mandal, Ramachandran
and Tuite, *Hat guessing with proper colorings* (arXiv:2603.04909), Table 1, give
`5 ≤ HG_P ≤ 7` for the hourglass (two triangles sharing a vertex). The theorem below states that
the value is `6`.

The definitions `Strategy`, `Strategy.IsWinning` and `properHatGuessingNumber` are copied
verbatim from `FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean` in the Google DeepMind
formal-conjectures repository.
-/

namespace HatGuessingHourglass

/-- A strategy for the `q`-colour hat guessing game on `G`: each vertex guesses its own colour from
the colours of its neighbours. -/
def Strategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Type _ :=
  (v : V) → (G.neighborSet v → Fin q) → Fin q

/-- A strategy is winning if, for every proper colouring, some vertex guesses its own colour. -/
def Strategy.IsWinning {V : Type*} {G : SimpleGraph V} {q : ℕ} (s : Strategy G q) : Prop :=
  ∀ c : V → Fin q, (∀ u v, G.Adj u v → c u ≠ c v) → ∃ v, s v (fun u => c u) = c v

/-- The proper hat guessing number of `G`: the largest `q` such that the players have a winning
strategy against an adversary who only plays proper `q`-colourings. -/
noncomputable def properHatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q | ∃ s : Strategy G q, s.IsWinning}

/-- Vertex `2` is joined to every other vertex, and `0 - 1` and `3 - 4` are edges. -/
def hourglassRel (a b : Fin 5) : Prop := (a = 2 ∧ b ≠ 2) ∨ (a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 4)

/-- The hourglass (bowtie): the triangles `0 1 2` and `2 3 4`, sharing vertex `2`. Its six edges
are `01, 02, 12, 23, 24, 34`. -/
def hourglass : SimpleGraph (Fin 5) := SimpleGraph.fromRel hourglassRel

/-- **The proper hat guessing number of the hourglass is 6.** -/
theorem properHatGuessingNumber_hourglass : properHatGuessingNumber hourglass = 6 := by
  sorry

end HatGuessingHourglass
