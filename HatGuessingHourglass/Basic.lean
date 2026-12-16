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

Adriaensen, Bentley, Bishnoi, Cames van Batenburg, Kreiger, van der Kuil, Mandal, Ramachandran
and Tuite, *Hat guessing with proper colorings* (arXiv:2603.04909), Table 1, list the proper hat
guessing number of the hourglass (two triangles sharing a vertex) only as `5 ≤ HG_P ≤ 7`. This
file proves that the value is `6`.

* Lower bound: an explicit winning strategy with 6 colours (found by a SAT solver), checked by
  the kernel on every proper colouring.
* Upper bound: the players lose with 7 colours, by the pair-cover argument of R. Yonezu
  (Zenodo, doi:10.5281/zenodo.23582118, October 2026), formalised below. If they won with
  `q ≥ 7` colours they would also win with exactly 7.

The definitions `Strategy`, `Strategy.IsWinning` and `properHatGuessingNumber` are copied
verbatim from `FormalConjectures/Arxiv/2603.04909/ProperHatGuessing.lean` in the Google DeepMind
formal-conjectures repository. The headline theorem
`HatGuessingHourglass.properHatGuessingNumber_hourglass` is stated in `Challenge.lean` and proved
in `Solution.lean`.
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

/-! ### Monotonicity in the number of colours -/

/-- A winning strategy with `q` colours gives one with any smaller positive number of colours:
guess as before, and replace a guess that is out of range by `0`. -/
theorem exists_winning_of_le {V : Type*} {G : SimpleGraph V} {q q' : ℕ} (hq : q' ≤ q)
    (hq' : 0 < q') (s : Strategy G q) (hs : s.IsWinning) :
    ∃ s' : Strategy G q', s'.IsWinning := by
  refine ⟨fun v view =>
    if h : (s v (fun u => Fin.castLE hq (view u))).val < q' then ⟨_, h⟩ else ⟨0, hq'⟩, ?_⟩
  intro c hc
  obtain ⟨v, hv⟩ := hs (fun u => Fin.castLE hq (c u)) (by
    intro u w huw h
    exact hc u w huw (Fin.castLE_injective hq h))
  refine ⟨v, ?_⟩
  have h1 : (s v (fun u => Fin.castLE hq (c u))).val < q' := by rw [hv]; simp
  simp only [h1, ↓reduceDIte]
  ext
  simp [hv]

/-! ### The hourglass -/

/-- Vertex `2` is joined to every other vertex, and `0 - 1` and `3 - 4` are edges. -/
def hourglassRel (a b : Fin 5) : Prop := (a = 2 ∧ b ≠ 2) ∨ (a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 4)

instance : DecidableRel hourglassRel := fun a b => by unfold hourglassRel; infer_instance

/-- The hourglass (bowtie): the triangles `0 1 2` and `2 3 4`, sharing vertex `2`. -/
def hourglass : SimpleGraph (Fin 5) := SimpleGraph.fromRel hourglassRel

instance : DecidableRel hourglass.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ (hourglassRel a b ∨ hourglassRel b a)) (by simp [hourglass])

/-- Sanity check: the edges of `hourglass` are exactly the six edges of the two triangles. -/
theorem hourglass_adj_iff (a b : Fin 5) :
    hourglass.Adj a b ↔ ({a, b} : Finset (Fin 5)) ∈
      ({{0, 1}, {0, 2}, {1, 2}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset (Fin 5))) := by
  revert a b; decide

/-! ### Lower bound: an explicit winning strategy with 6 colours -/

/-- Guess table of vertex 0, base 8, one digit per view. -/
def tab0 : ℕ := 5192173507881664412039271748953

/-- Guess table of vertex 1, base 8, one digit per view. -/
def tab1 : ℕ := 5192173507881664412039271748953

/-- Guess table of vertex 2, base 8, one digit per view. -/
def tab2 : ℕ := 9684671100706419394271441863275374697716980617107207706746104323083197308307286266087851115711148019135678100472876174065868674385140632586668896244651509266198276987055802787416224017956446351282504349612998310142776525794756435205223270945455385526772017856025707902183720870158073520084793855096935482963970765468707988009290579770181949584399640331774006982513172038789264519518335437926780384998311212647988329826874606012406322300571032233907491466433496729950764585859810691147326520042213289412325894056688236571916673554129029631600686417146615239615984703967893595371367276647305364127095997457573507719984495036690083834020896994081179508437358327500676591846376633660891415513180106043392575466735248299196173076564384120359693103979056943989834970394247022217286842952060230347050524940544684946915628351014712884324086089972950312772522941759326502621566797195242974253201706637900493695753390145984148168307102964874612335882043803762460919713239863233613580769312025535629655532972013463298893164783861817923729973612597459299866268883546126932569001062489496500285562809064398713200561676309270870518678498862223407776329237892024728734441067287121

/-- Guess table of vertex 3, base 8, one digit per view. -/
def tab3 : ℕ := 16196380692233715731373747481377

/-- Guess table of vertex 4, base 8, one digit per view. -/
def tab4 : ℕ := 16760881619912293910074512259425

/-- The guess tables, indexed by vertex. -/
def tab : Fin 5 → ℕ := ![tab0, tab1, tab2, tab3, tab4]

/-- The neighbours of each vertex, in increasing order. -/
def nbrs : Fin 5 → List (Fin 5) :=
  ![[1, 2], [0, 2], [0, 1, 3, 4], [2, 4], [2, 3]]

/-- The position of a view in the table of vertex `v`: the colours of the neighbours of `v`, in
increasing order of vertex, read as the digits of a base-6 number. -/
def idx (v : Fin 5) (f : Fin 5 → ℕ) : ℕ := (nbrs v).foldl (fun i u => i * 6 + f u) 0

/-- The guess of vertex `v` when its neighbours' colours are given by `f`. -/
def guessN (v : Fin 5) (f : Fin 5 → ℕ) : ℕ := (tab v >>> (3 * idx v f)) % 8

/-- The explicit strategy with 6 colours. -/
def strat : Strategy hourglass 6 := fun v view =>
  ⟨guessN v (fun u => if h : hourglass.Adj v u then (view ⟨u, h⟩).val else 0) % 6,
    Nat.mod_lt _ (by norm_num)⟩

/-- Kernel check of the strategy on all proper colourings. -/
theorem check : ∀ a b c d e : Fin 6,
    (∀ u w : Fin 5, hourglass.Adj u w → ![a, b, c, d, e] u ≠ ![a, b, c, d, e] w) →
    ∃ v : Fin 5, guessN v (fun u => if hourglass.Adj v u then (![a, b, c, d, e] u).val else 0) % 6 =
      (![a, b, c, d, e] v).val := by
  decide +kernel

theorem strat_winning : strat.IsWinning := by
  intro col hcol
  have key := check (col 0) (col 1) (col 2) (col 3) (col 4)
  have hc : ![col 0, col 1, col 2, col 3, col 4] = col := by
    funext i; fin_cases i <;> rfl
  rw [hc] at key
  obtain ⟨v, hv⟩ := key hcol
  exact ⟨v, Fin.ext (by simpa [strat] using hv)⟩

/-! ### Upper bound: no winning strategy with 7 colours

The argument is that of R. Yonezu (Zenodo, doi:10.5281/zenodo.23582118, October 2026). Fix the
guessing rules of the four leaves. Call a pair `{a, b}` of hub colours covered by a triangle if,
whatever distinct colours `x, y ∉ {a, b}` its two leaves get, one of its leaves guesses right
when the hub has colour `a` or when it has colour `b`. If some pair is covered by neither
triangle, the adversary beats all four leaves with both hub colours; the hub sees the same view
in both colourings, so it is wrong in one of them. With 7 colours a counting argument shows that
in each triangle every colour is covered together with at most 3 others, so each triangle covers
at most 10 of the 21 pairs. -/

/-- The pair `{a, b}` of hub colours is covered by a triangle whose leaves guess with `L` and `R`:
`L h y` is the guess of one leaf when the hub has colour `h` and the other leaf colour `y`, and
`R h x` the guess of the other leaf when the hub has colour `h` and the first leaf colour `x`. -/
def Covers (L R : Fin 7 → Fin 7 → Fin 7) (a b : Fin 7) : Prop :=
  ∀ x y, x ≠ y → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
    L a y = x ∨ R a x = y ∨ L b y = x ∨ R b x = y

instance (L R : Fin 7 → Fin 7 → Fin 7) (a b : Fin 7) : Decidable (Covers L R a b) := by
  unfold Covers; infer_instance

theorem Covers.symm {L R : Fin 7 → Fin 7 → Fin 7} {a b : Fin 7} (h : Covers L R a b) :
    Covers L R b a := by
  intro x y hxy hxb hxa hyb hya
  rcases h x y hxy hxa hxb hya hyb with h | h | h | h <;> simp [h]

theorem Covers.swap {L R : Fin 7 → Fin 7 → Fin 7} {a b : Fin 7} (h : Covers L R a b) :
    Covers R L a b := by
  intro x y hxy hxa hxb hya hyb
  rcases h y x (Ne.symm hxy) hya hyb hxa hxb with h | h | h | h <;> simp [h]

/-- The colours other than `a` and `b`. -/
def others (a b : Fin 7) : Finset (Fin 7) := Finset.univ.filter (fun x => x ≠ a ∧ x ≠ b)

theorem mem_others {a b x : Fin 7} : x ∈ others a b ↔ x ≠ a ∧ x ≠ b := by simp [others]

theorem card_others : ∀ a b : Fin 7, a ≠ b → (others a b).card = 5 := by decide +kernel

theorem card_offDiag_others (a b : Fin 7) (hab : a ≠ b) : (others a b).offDiag.card = 20 := by
  rw [Finset.offDiag_card, card_others a b hab]

theorem card_union4_le {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by
  have h1 := Finset.card_union_le (A ∪ B ∪ C) D
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  omega

/-- If `{a, b}` is covered, the 20 ordered pairs of distinct colours outside `{a, b}` lie in the
union of four graphs of functions. The first may be restricted to a set `S` of second
coordinates containing every `y` for which `L a y` could be the first coordinate. -/
theorem covers_subset {L R : Fin 7 → Fin 7 → Fin 7} {a b : Fin 7} (h : Covers L R a b)
    (S : Finset (Fin 7))
    (hS : ∀ y ∈ others a b, L a y ∈ others a b → L a y ≠ y → y ∈ S) :
    (others a b).offDiag ⊆
      (S.image fun y => (L a y, y)) ∪ ((others a b).image fun x => (x, R a x)) ∪
        ((others a b).image fun y => (L b y, y)) ∪ ((others a b).image fun x => (x, R b x)) := by
  rintro ⟨x, y⟩ hp
  simp only [Finset.mem_offDiag, mem_others] at hp
  obtain ⟨⟨hxa, hxb⟩, ⟨hya, hyb⟩, hxy⟩ := hp
  simp only [Finset.mem_union, Finset.mem_image]
  rcases h x y hxy hxa hxb hya hyb with e | e | e | e
  · refine Or.inl (Or.inl (Or.inl ⟨y, hS y (mem_others.2 ⟨hya, hyb⟩) ?_ ?_, by rw [e]⟩))
    · rw [e]; exact mem_others.2 ⟨hxa, hxb⟩
    · rw [e]; exact hxy
  · exact Or.inl (Or.inl (Or.inr ⟨x, mem_others.2 ⟨hxa, hxb⟩, by rw [e]⟩))
  · exact Or.inl (Or.inr ⟨y, mem_others.2 ⟨hya, hyb⟩, by rw [e]⟩)
  · exact Or.inr ⟨x, mem_others.2 ⟨hxa, hxb⟩, by rw [e]⟩

/-- If `{a, b}` is covered with 7 colours, then for every `t ∉ {a, b}` the guess `L a t` is a
colour outside `{a, b, t}`: otherwise the four graphs would hold at most `4 + 5 + 5 + 5 < 20`
pairs. -/
theorem covers_avoid {L R : Fin 7 → Fin 7 → Fin 7} {a b t : Fin 7} (hab : a ≠ b)
    (h : Covers L R a b) (ht : t ∈ others a b) : L a t ∈ others a b ∧ L a t ≠ t := by
  by_contra hc
  have hsub := covers_subset h ((others a b).erase t) (by
    intro y hy h1 h2
    refine Finset.mem_erase.2 ⟨?_, hy⟩
    rintro rfl
    exact hc ⟨h1, h2⟩)
  have e := (Finset.card_le_card hsub).trans (card_union4_le _ _ _ _)
  have i1 := Finset.card_image_le (s := (others a b).erase t) (f := fun y => (L a y, y))
  have i2 := Finset.card_image_le (s := others a b) (f := fun x => (x, R a x))
  have i3 := Finset.card_image_le (s := others a b) (f := fun y => (L b y, y))
  have i4 := Finset.card_image_le (s := others a b) (f := fun x => (x, R b x))
  rw [Finset.card_erase_of_mem ht, card_others a b hab] at i1
  rw [card_others a b hab] at i2 i3 i4
  rw [card_offDiag_others a b hab] at e
  omega

/-- If `{a, b}` is covered with 7 colours, no pair `(s, t)` is caught by both leaves at hub
colour `a`: otherwise the four graphs would hold at most `9 + 5 + 5 < 20` pairs. -/
theorem covers_not_both {L R : Fin 7 → Fin 7 → Fin 7} {a b s t : Fin 7} (hab : a ≠ b)
    (h : Covers L R a b) (hs : s ∈ others a b) (ht : t ∈ others a b) (hL : L a t = s)
    (hR : R a s = t) : False := by
  have hsub := covers_subset h (others a b) (fun y hy _ _ => hy)
  have hAB : (s, t) ∈ ((others a b).image fun y => (L a y, y)) ∩
      ((others a b).image fun x => (x, R a x)) := by
    simp only [Finset.mem_inter, Finset.mem_image]
    exact ⟨⟨t, ht, by rw [hL]⟩, ⟨s, hs, by rw [hR]⟩⟩
  have hi := Finset.card_pos.2 ⟨_, hAB⟩
  have hu := Finset.card_union_add_card_inter ((others a b).image fun y => (L a y, y))
    ((others a b).image fun x => (x, R a x))
  have e := Finset.card_le_card hsub
  have u1 := Finset.card_union_le
    (((others a b).image fun y => (L a y, y)) ∪ ((others a b).image fun x => (x, R a x)) ∪
      ((others a b).image fun y => (L b y, y))) ((others a b).image fun x => (x, R b x))
  have u2 := Finset.card_union_le
    (((others a b).image fun y => (L a y, y)) ∪ ((others a b).image fun x => (x, R a x)))
      ((others a b).image fun y => (L b y, y))
  have i1 := Finset.card_image_le (s := others a b) (f := fun y => (L a y, y))
  have i2 := Finset.card_image_le (s := others a b) (f := fun x => (x, R a x))
  have i3 := Finset.card_image_le (s := others a b) (f := fun y => (L b y, y))
  have i4 := Finset.card_image_le (s := others a b) (f := fun x => (x, R b x))
  rw [card_others a b hab] at i1 i2 i3 i4
  rw [card_offDiag_others a b hab] at e
  omega

/-- With 7 colours, in one triangle every hub colour `a` is covered together with at most 3
other colours. -/
theorem covers_degree {L R : Fin 7 → Fin 7 → Fin 7} {a : Fin 7} {B : Finset (Fin 7)}
    (haB : a ∉ B) (hB : ∀ b ∈ B, Covers L R a b) : B.card ≤ 3 := by
  by_contra hc
  obtain ⟨B', hB'B, hB'⟩ := Finset.exists_subset_card_eq (show 4 ≤ B.card by omega)
  have haB' : a ∉ B' := fun h => haB (hB'B h)
  have hcov : ∀ b ∈ B', Covers L R a b := fun b hb => hB b (hB'B hb)
  have hne : ∀ b ∈ B', a ≠ b := fun b hb h => haB' (h ▸ hb)
  have oth : ∀ b ∈ B', ∀ c, c ≠ a → c ∉ B' → c ∈ others a b :=
    fun b hb c h1 h2 => mem_others.2 ⟨h1, fun h => h2 (h ▸ hb)⟩
  have hU : (Finset.univ \ insert a B').card = 2 := by
    rw [Finset.card_univ_sdiff, Finset.card_insert_of_notMem haB', hB']; simp
  obtain ⟨s, t, hst, hUst⟩ := Finset.card_eq_two.1 hU
  have hs : s ∈ Finset.univ \ insert a B' := by rw [hUst]; simp
  have ht : t ∈ Finset.univ \ insert a B' := by rw [hUst]; simp
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or] at hs ht
  obtain ⟨b₀, hb₀⟩ : B'.Nonempty := Finset.card_pos.1 (by omega)
  -- The leaf rule `L` must send `t` to `s`, and the leaf rule `R` must send `s` to `t`.
  have hLt : L a t = s := by
    have hm : L a t ∈ Finset.univ \ insert a B' := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
      refine ⟨(mem_others.1
        (covers_avoid (hne b₀ hb₀) (hcov b₀ hb₀) (oth b₀ hb₀ t ht.1 ht.2)).1).1, fun hmem => ?_⟩
      exact (mem_others.1 (covers_avoid (hne _ hmem) (hcov _ hmem) (oth _ hmem t ht.1 ht.2)).1).2 rfl
    have hnt := (covers_avoid (hne b₀ hb₀) (hcov b₀ hb₀) (oth b₀ hb₀ t ht.1 ht.2)).2
    rw [hUst] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_right hnt
  have hRs : R a s = t := by
    have hm : R a s ∈ Finset.univ \ insert a B' := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
      refine ⟨(mem_others.1
        (covers_avoid (hne b₀ hb₀) (hcov b₀ hb₀).swap (oth b₀ hb₀ s hs.1 hs.2)).1).1,
        fun hmem => ?_⟩
      exact (mem_others.1
        (covers_avoid (hne _ hmem) (hcov _ hmem).swap (oth _ hmem s hs.1 hs.2)).1).2 rfl
    have hns := (covers_avoid (hne b₀ hb₀) (hcov b₀ hb₀).swap (oth b₀ hb₀ s hs.1 hs.2)).2
    rw [hUst] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.resolve_left hns
  exact covers_not_both (hne b₀ hb₀) (hcov b₀ hb₀) (oth b₀ hb₀ s hs.1 hs.2)
    (oth b₀ hb₀ t ht.1 ht.2) hLt hRs

/-- With 7 colours, one triangle covers at most 10 of the 21 pairs of hub colours. -/
theorem covered_card_le (L R : Fin 7 → Fin 7 → Fin 7) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2 ∧ Covers L R p.1 p.2)).card ≤ 10 := by
  let S := Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2 ∧ Covers L R p.1 p.2)
  let N : Fin 7 → Finset (Fin 7) := fun a => Finset.univ.filter (fun b => b ≠ a ∧ Covers L R a b)
  have hN : ∀ a, (N a).card ≤ 3 := fun a =>
    covers_degree (by simp [N]) (fun b hb => (Finset.mem_filter.1 hb).2.2)
  have hsub : S ∪ S.image Prod.swap ⊆ Finset.univ.biUnion (fun a => (N a).image (Prod.mk a)) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, N,
      Finset.mem_filter]
    rcases hp with ⟨hlt, hc⟩ | ⟨q, ⟨hlt, hc⟩, rfl⟩
    · exact ⟨p.1, p.2, ⟨ne_of_gt hlt, hc⟩, rfl⟩
    · exact ⟨q.2, q.1, ⟨ne_of_lt hlt, hc.symm⟩, rfl⟩
  have hdisj : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hp hp'
    obtain ⟨q, ⟨hlt, _⟩, rfl⟩ := hp'
    exact lt_asymm hlt hp.1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective] at h1
  have h2 := Finset.card_biUnion_le (s := Finset.univ) (t := fun a => (N a).image (Prod.mk a))
  have h3 : ∑ a, ((N a).image (Prod.mk a)).card ≤ ∑ _a : Fin 7, 3 :=
    Finset.sum_le_sum (fun a _ => Finset.card_image_le.trans (hN a))
  simp at h3
  change S.card ≤ 10
  omega

/-- The guess of vertex `v` under the colouring `c`. -/
def guess (s : Strategy hourglass 7) (v : Fin 5) (c : Fin 5 → Fin 7) : Fin 7 := s v (fun u => c u)

theorem guess_congr (s : Strategy hourglass 7) (v : Fin 5) (c c' : Fin 5 → Fin 7)
    (h : ∀ u, hourglass.Adj v u → c u = c' u) : guess s v c = guess s v c' := by
  unfold guess
  congr 1
  funext u
  exact h u u.2

theorem adj_0 : ∀ u, hourglass.Adj 0 u ↔ u = 1 ∨ u = 2 := by decide
theorem adj_1 : ∀ u, hourglass.Adj 1 u ↔ u = 0 ∨ u = 2 := by decide
theorem adj_2 : ∀ u, hourglass.Adj 2 u ↔ u = 0 ∨ u = 1 ∨ u = 3 ∨ u = 4 := by decide
theorem adj_3 : ∀ u, hourglass.Adj 3 u ↔ u = 2 ∨ u = 4 := by decide
theorem adj_4 : ∀ u, hourglass.Adj 4 u ↔ u = 2 ∨ u = 3 := by decide

/-- The leaf rules: vertices `0, 1` form the first triangle with the hub `2`, and `3, 4` the
second. -/
def L₁ (s : Strategy hourglass 7) (h y : Fin 7) : Fin 7 := guess s 0 ![0, y, h, 0, 0]
def R₁ (s : Strategy hourglass 7) (h x : Fin 7) : Fin 7 := guess s 1 ![x, 0, h, 0, 0]
def L₂ (s : Strategy hourglass 7) (h y : Fin 7) : Fin 7 := guess s 3 ![0, 0, h, 0, y]
def R₂ (s : Strategy hourglass 7) (h x : Fin 7) : Fin 7 := guess s 4 ![0, 0, h, x, 0]

theorem proper_col (x₁ y₁ h x₂ y₂ : Fin 7) (h1 : x₁ ≠ y₁) (h2 : x₁ ≠ h) (h3 : y₁ ≠ h)
    (h4 : x₂ ≠ y₂) (h5 : x₂ ≠ h) (h6 : y₂ ≠ h) :
    ∀ u w, hourglass.Adj u w → ![x₁, y₁, h, x₂, y₂] u ≠ ![x₁, y₁, h, x₂, y₂] w := by
  intro u w huw
  fin_cases u <;> fin_cases w <;>
    first
    | exact absurd huw (by decide)
    | simp [h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5,
        Ne.symm h6]

/-- If the players win with 7 colours, every pair of hub colours is covered by one of the two
triangles. -/
theorem pair_covered (s : Strategy hourglass 7) (hs : s.IsWinning) (a b : Fin 7) (hab : a ≠ b) :
    Covers (L₁ s) (R₁ s) a b ∨ Covers (L₂ s) (R₂ s) a b := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hc1, hc2⟩ := hc
  simp only [Covers, not_forall, not_or] at hc1 hc2
  obtain ⟨x₁, y₁, n1, xa1, xb1, ya1, yb1, e1⟩ := hc1
  obtain ⟨x₂, y₂, n2, xa2, xb2, ya2, yb2, e2⟩ := hc2
  -- If every leaf is wrong, the hub must be right.
  have hub : ∀ h, x₁ ≠ h → y₁ ≠ h → x₂ ≠ h → y₂ ≠ h →
      L₁ s h y₁ ≠ x₁ → R₁ s h x₁ ≠ y₁ → L₂ s h y₂ ≠ x₂ → R₂ s h x₂ ≠ y₂ →
      guess s 2 ![x₁, y₁, h, x₂, y₂] = h := by
    intro h p1 p2 p3 p4 q1 q2 q3 q4
    obtain ⟨v, hv⟩ := hs ![x₁, y₁, h, x₂, y₂] (proper_col _ _ _ _ _ n1 p1 p2 n2 p3 p4)
    change guess s v ![x₁, y₁, h, x₂, y₂] = _ at hv
    fin_cases v
    · refine absurd ?_ q1
      rw [L₁, ← guess_congr s 0 ![x₁, y₁, h, x₂, y₂] _ (by
        intro u hu; rcases (adj_0 u).1 hu with rfl | rfl <;> rfl)]
      exact hv
    · refine absurd ?_ q2
      rw [R₁, ← guess_congr s 1 ![x₁, y₁, h, x₂, y₂] _ (by
        intro u hu; rcases (adj_1 u).1 hu with rfl | rfl <;> rfl)]
      exact hv
    · exact hv
    · refine absurd ?_ q3
      rw [L₂, ← guess_congr s 3 ![x₁, y₁, h, x₂, y₂] _ (by
        intro u hu; rcases (adj_3 u).1 hu with rfl | rfl <;> rfl)]
      exact hv
    · refine absurd ?_ q4
      rw [R₂, ← guess_congr s 4 ![x₁, y₁, h, x₂, y₂] _ (by
        intro u hu; rcases (adj_4 u).1 hu with rfl | rfl <;> rfl)]
      exact hv
  have ha := hub a xa1 ya1 xa2 ya2 e1.1 e1.2.1 e2.1 e2.2.1
  have hb := hub b xb1 yb1 xb2 yb2 e1.2.2.1 e1.2.2.2 e2.2.2.1 e2.2.2.2
  -- The hub sees the same colours in both colourings.
  have hsame := guess_congr s 2 ![x₁, y₁, a, x₂, y₂] ![x₁, y₁, b, x₂, y₂] (by
    intro u hu; rcases (adj_2 u).1 hu with rfl | rfl | rfl | rfl <;> rfl)
  exact hab (ha.symm.trans (hsame.trans hb))

theorem no_winning_7 (s : Strategy hourglass 7) : ¬ s.IsWinning := by
  intro hs
  have hall : (Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2)) ⊆
      Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2 ∧ Covers (L₁ s) (R₁ s) p.1 p.2) ∪
        Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2 ∧ Covers (L₂ s) (R₂ s) p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp ⊢
    rcases pair_covered s hs p.1 p.2 (ne_of_lt hp) with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have h21 : (Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2)).card = 21 := by
    decide +kernel
  have e := (Finset.card_le_card hall).trans (Finset.card_union_le _ _)
  have c1 := covered_card_le (L₁ s) (R₁ s)
  have c2 := covered_card_le (L₂ s) (R₂ s)
  omega

/-! ### All larger numbers of colours -/

/-- The players have no winning strategy with more than 6 colours. With `Strategy.IsWinning` for
6 colours (`strat_winning`) this gives the value; see `Solution.lean`. -/
theorem winning_le_6 : ∀ q ∈ {q | ∃ s : Strategy hourglass q, s.IsWinning}, q ≤ 6 := by
  rintro q ⟨s, hs⟩
  by_contra h
  obtain ⟨s', hs'⟩ := exists_winning_of_le (q' := 7) (by omega) (by norm_num) s hs
  exact no_winning_7 s' hs'

end HatGuessingHourglass
