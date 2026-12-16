# The proper hat guessing number of the hourglass is 6

[![CI](https://github.com/recurshawn/hat-guessing-hourglass/actions/workflows/ci.yml/badge.svg)](https://github.com/recurshawn/hat-guessing-hourglass/actions/workflows/ci.yml)

A Lean 4 proof that `properHatGuessingNumber hourglass = 6`. This settles the hourglass entry of
Table 1 in Adriaensen et al., *Hat guessing with proper colorings*
([arXiv:2603.04909](https://arxiv.org/abs/2603.04909)), which gives `5 ≤ HG_P ≤ 7`.

## Repository map

- `Challenge.lean`: the statement and the definitions it uses. Read this file to audit the claim.
- `Solution.lean`: the same theorem, proved.
- `HatGuessingHourglass/Basic.lean`: the proof development.
- `computation/`: the SAT search that found the 6-colour strategy, and an independent Python check
  of the strategy on every proper colouring.
- `comparator.json`, `formalization.yaml`: metadata for the
  [Palomar registry](https://palomar-registry.org/). Submissions go through
  https://submit.palomar-registry.org/.

## Build

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh   # Linux only; needs bwrap
```

Built with Lean v4.37.0 and Mathlib v4.37.0. The theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. Finite checks use `decide +kernel`, not `native_decide`.

## Statement
Let H be the hourglass (bowtie, the friendship graph F_2): the triangles 0-1-2 and 2-3-4, sharing the vertex 2 (6 edges). In the proper hat guessing game an adversary gives each vertex a colour so that the colouring is proper; each vertex sees its neighbours' colours and guesses its own, and the players win if at least one guess is right for every proper colouring. In the notation of Adriaensen et al., "Hat guessing with proper colorings" (arXiv:2603.04909), Table 1 gives 5 <= HG_P(H) <= 7.

**Theorem.** HG_P(H) = 6.

The value 6 was claimed by R. Yonezu (Zenodo, doi:10.5281/zenodo.23582118, October 2026), in an unrefereed preprint without a formal proof. The upper-bound argument below is Yonezu's. The lower-bound strategy is a different one, found independently. Both bounds are formalised in Lean.

*Upper bound.* Suppose the players win with 7 colours, with hub 2 and triangles {0,1,2} and {3,4,2}. Fix the leaf rules. In one triangle, write L(h, y) for the guess of one leaf when the hub has colour h and the other leaf colour y, and R(h, x) likewise for the other leaf. Say this triangle covers a pair {a, b} of hub colours if for all distinct x, y outside {a, b}, one of L(a, y) = x, R(a, x) = y, L(b, y) = x, R(b, x) = y holds.

- Every pair is covered by some triangle. Otherwise choose leaf colours in each triangle that defeat all four leaves for both hub colours a and b. Both colourings are proper, and the hub sees the same colours in both, so it is wrong in one of them.
- Let {a, b} be covered, and T the 5 colours outside {a, b}. The 20 ordered pairs of distinct colours of T are covered by four events, each holding for at most 5 pairs (for example, L(a, y) = x fixes x once y is chosen). So each event holds for exactly 5 pairs, and no pair satisfies two of them. In particular L(a, t) lies in T \ {t} for every t in T, and the same holds for R.
- Suppose a is covered with four colours B in one triangle, and let {s, t} be the remaining two colours. By the previous point L(a, t) avoids a, t and every colour of B, so L(a, t) = s. In the same way R(a, s) = t. Then for any b in B the pair (s, t) satisfies two of the events for {a, b}, a contradiction.
- So in each triangle every colour is covered with at most 3 others, and each triangle covers at most floor(7*3/2) = 10 pairs. The two triangles cover at most 20 < 21 pairs, contradicting the first point. Since winning is monotone in q, the players lose for all q >= 7.

*Lower bound.* There is a winning strategy with 6 colours. It was found with a SAT solver, restricted to strategies that commute with the colour rotations x -> x + t (mod 6). It is given as five lookup tables, one per vertex, in `computation/hourglass_strategy_6_colours.json`, and guesses correctly on at least one vertex for every one of the 2,400 proper 6-colourings of H.

*Formal proof.* `Solution.lean` proves `properHatGuessingNumber hourglass = 6`. The lemma `hourglass_adj_iff` lists the six edges, so the graph can be checked by eye. The upper bound is proved for arbitrary strategies, with no symmetry assumption.

## Computation

Run these from `computation/`. The search needs `pip install python-sat`.

- `python3 check_hourglass_strategy.py` checks the strategy tables on all 2,400 proper 6-colourings.
- `python3 find_and_check_strategy.py Hourglass 6` (with `hatgen.py`) searches for a strategy and checks it.
