# No continuous selection for pairs on the spaces of Roy, Ostaszewski and Kulesza: the proof

## 0. Definitions and results

For a Hausdorff space `X` let `F(X)` be the family of its nonempty closed subsets with the Vietoris
topology, and let `F_2(X) ⊆ F(X)` be the family of the subsets with one or two points. A *continuous
selection* for one of these families is a continuous map `f` to `X` with `f(S) ∈ S` for all `S`. A
continuous selection for `F_2(X)` is called a *continuous weak selection* for `X`. A continuous selection
for `F(X)` gives one for `F_2(X)` by restriction.

**The question.** V. Gutev and T. Nogura ask [GN04, Problem 6.2], [GN07, Question 15], see also [RS,
Problem 5.10]: is there a (completely) metrizable space `X` with `ind X = 0`, `dim X ≠ 0` and a continuous
selection for `F(X)`? By a theorem of van Mill, Pelant and Pol [MPP] such a space must be completely
metrizable. Three classical spaces are completely metrizable and satisfy `ind X = 0 < dim X`: the space
`Δ` of P. Roy [R1, R2], the space `P_O` of A. J. Ostaszewski [O], and the space `X_ord` of J. Kulesza [K].
We use the definitions in the form of Y. Ishiki [I, Appendix A].

**Notation.** `ω₁` is the set of countable ordinals. Words are finite sequences, `s⌢t` is `s` followed by
`t`, and `x|n` is the word of the first `n` letters of `x`.

**Kulesza's space.** Let `L` be the set of the countable limit ordinals (`0` is not a limit ordinal) and
`S = ω₁ \ L`. Let `S(1) = ω ∪ {α + 1 : α ∈ L}` and `S(k) = {α + k : α ∈ L}` for `k ≥ 2`. `X_ord` is the
subspace of the product `ω₁^ω`, where `ω₁` has the order topology, that consists of all points of `S^ω`
and all points `t⌢(α, α + k)⌢w` with `k ≥ 1`, `t ∈ S^k`, `α ∈ L` and `w ∈ S(k)^ω`.

**Coded spaces.** Let `B` and `I` be sets, and for every `i ∈ I` let `a_i, L_i : ℕ → B` be maps, `a_i`
injective. A *letter* is a pair `+b` or `-b` with `b ∈ B`. A point of the first kind is an infinite
sequence of letters. A point of the second kind is a triple `(t, i, z)` of a word `t` of letters, an
element `i ∈ I` and a sequence `z ∈ B^ω`. Let `W(t)` be the set of all points of the first kind that begin
with `t` and of all points of the second kind `(t', i, z)` for which `t'` begins with `t` (`t' = t` is
allowed). For `h ∈ ℕ` let

> `N_h(t, i, z) = {(t, i, u) : u|h = z|h} ∪ ⋃ {W(t⌢(σa_i(j), -σL_i(j))⌢(-σ(z|h))) : j ≥ h, σ = ±1}`,

where `-σ(z|h)` is the word `z|h` with the sign `-σ` at every letter. The sets `W(x|n)` are the basic
neighbourhoods of a point `x` of the first kind, and the sets `N_h(t, i, z)` are the basic neighbourhoods
of a point of the second kind.

* *Ostaszewski's space* `P_O`: `B = ω₁`, `I` is the set of the infinite countable ordinals, `a_α = e_α` is
  an enumeration of the ordinals below `α` without repetition, and `L_α(j) = α` for all `j`.
* *Roy's space* `Δ`: `B` is the set of the positive real numbers, `I` is the set of all sequences `y` of
  different elements of `B`, and `a_y(j) = y_j`. For every `r ∈ B` a bijection `J_r` from `B` onto the set
  of all `y ∈ I` in which `r` occurs is fixed, and `L_y(j) = J_r^{-1}(y)` with `r = y_j`.

Ostaszewski proves `dim P_O > 0` for enumerations with a certain property. The theorem below holds for all
enumerations `e_α` and all bijections `J_r`.

The families of basic neighbourhoods define a topology in which all these sets are open: the sets `W(x|n)`
and `N_h(t, i, z)` decrease with `n` and `h`; if `(t, i, u) ∈ N_h(t, i, z)`, then `N_h(t, i, u) = N_h(t,
i, z)`; and `N_0(t', i, z) ⊆ W(t')`. The spaces `P_O` and `Δ` are Hausdorff spaces. The reason is that the
pair `(a_i(j), L_i(j))` determines `i` and `j`: in `P_O` because `L_α(j) = α`, and in `Δ` because `y =
J_r(l)` for `r = y_j` and `l = L_y(j)`. So two points `(t, i, z)` and `(t, i', z')` with `i ≠ i'` have
disjoint neighbourhoods. For `i = i'` and `z ≠ z'` take `h` with `z|h ≠ z'|h`. If a point begins with
`t⌢d`, or if its word does, then for at most one `j` the element `a_i(j)` is the letter `d` without its
sign, so `N_h(t, i, z)` does not meet `W(t⌢d)` for large `h`. The other cases are clear.

**Theorem 1.** Let `X` be one of the spaces `X_ord`, `P_O`, `Δ`, let `O` be a nonempty open subset of `X`,
and let `g : O → Z` be a continuous injective map to a Hausdorff space `Z`. Then `Z` has no continuous
weak selection.

**Corollary 2.** (a) No nonempty open subspace of `X` has a continuous weak selection. (b) No Hausdorff
space that contains a copy of a nonempty open subspace of `X` has a continuous weak selection. (c) `F(X)`
has no continuous selection. So `X` is not an example for the question of Gutev and Nogura.

For (a) let `Z = O` and let `g` be the identity. For (b) let `g` be the embedding of the open subspace
onto its copy. For (c) let `O = X = Z`.

The theorem only rules out these known candidates and the spaces that contain an open piece of one of
them. The question of Gutev and Nogura has the answer yes, see
https://github.com/m5991/closed-set-selection-positive-dimension (30 December 2026).

## 1. From selections to a relation

Let `f` be a continuous weak selection for `Z` and let `g : O → Z` be as in Theorem 1. For two points `p ≠
q` of `O` write `p ▷ q` ("`p` beats `q`") if `f({g(p), g(q)}) = g(p)`.

> (1) If `p ≠ q`, then exactly one of `p ▷ q` and `q ▷ p` holds.

> (2) If `p ▷ q`, then there are neighbourhoods `U` of `p` and `V` of `q` in `X` such that `U` and `V` are
disjoint subsets of `O` and `p' ▷ q'` for all `p' ∈ U`, `q' ∈ V`.

(1) is clear, because `g(p) ≠ g(q)`. For (2) choose disjoint open sets `G ∋ g(p)` and `H ∋ g(q)`. Since
`f` is continuous, there is a neighbourhood of `{g(p), g(q)}` in `F_2(Z)`, given by open sets `V_1, …,
V_m` as the family of all `T ⊆ ⋃ V_i` that meet every `V_i`, on which `f` has values in `G`. Let `G'` be
the intersection of `G` with all `V_i` that contain `g(p)`, and let `H'` be the intersection of `H` with
all `V_i` that contain `g(q)`. Then `f({x, y}) ∈ G` for all `x ∈ G'`, `y ∈ H'`. Since `y ∉ G`, this means
`f({x, y}) = x`. Let `U = g^{-1}(G')` and `V = g^{-1}(H')`.

## 2. The abstract theorem

Let `A` be an uncountable set, let `X` be a space that contains the set `A^ω`, and let `W(s) ⊆ X` be a set
for every word `s` over `A`. The points of `A^ω` are called *ordinary*. We assume:

* (W1) every ordinary point that begins with `s` lies in `W(s)`, and `W(s⌢t) ⊆ W(s)`;
* (W2) every neighbourhood of an ordinary point `x` contains one of the sets `W(x|n)`.

A *regulator* is a map `F` that assigns to every pair of words a countable subset of `A`. A pair `(x, y)`
of ordinary points *follows* `F` if `x_k` and `y_k` do not belong to `F(x|k, y|k)` for all `k`. A set `P ⊆
A × A` is *large* if for every countable `C ⊆ A` there is `(c, e) ∈ P` with `c, e ∉ C`.

**The limit property.** Let `s` and `s'` be nonempty words of the same length (`s = s'` is allowed), let
`P` and `Q` be large, and for all letters `c, e` let `F_{c,e}` be a regulator. Then there are points `p ∈
W(s)` and `q ∈ W(s')`, `p ≠ q`, with the following property. For all neighbourhoods `U` of `p` and `V` of
`q` there are `(c, e) ∈ P` and a pair `(x, y)` that follows `F_{c,e}` such that `s⌢c⌢x ∈ U` and `s'⌢e⌢y ∈
V`; and the same is true for `Q` in place of `P`.

**Theorem A.** Let `X` have the limit property, let `O ⊆ X` be open and contain an ordinary point, and let
`g : O → Z` be a continuous injective map to a Hausdorff space `Z`. Then `Z` has no continuous weak
selection.

*Proof.* Suppose that `Z` has one, and let `▷` be the relation of Section 1. By (W1) and (W2) there is a
nonempty word `s` with `W(s) ⊆ O`. All words `u, v` below begin with `s`, so `W(u), W(v) ⊆ O`. For words
`u ≠ v` of the same length write `u ⊩ v` if there is a regulator `F` such that `u⌢x ▷ v⌢y` for all pairs
`(x, y)` that follow `F`. By exchanging the roles, `v ⊩ u` means: there is a regulator `F` such that `v⌢y
▷ u⌢x` for all pairs `(x, y)` that follow `F`.

*Step 1.* Let `u` and `v` be words of the same length, `u = v` allowed. Then the sets

> `P = {(c, e) : u⌢c ≠ v⌢e and u⌢c ⊩ v⌢e}`, `Q = {(c, e) : u⌢c ≠ v⌢e and v⌢e ⊩ u⌢c}`

are not both large. Suppose that they are. Choose regulators `F_{c,e}` for all letters `c, e` such that
for all pairs `(x, y)` that follow `F_{c,e}` we have `u⌢c⌢x ▷ v⌢e⌢y` if `(c, e) ∈ P`, and `v⌢e⌢y ▷ u⌢c⌢x`
if `(c, e) ∈ Q`. (If `(c, e)` were in both sets, take the union of two regulators.) Let `p, q` be the
points given by the limit property. By (1) we have `p ▷ q` or `q ▷ p`. In the first case let `U` and `V`
be as in (2). For some `(c, e) ∈ Q` and some pair `(x, y)` that follows `F_{c,e}` we have `u⌢c⌢x ∈ U` and
`v⌢e⌢y ∈ V`. So `u⌢c⌢x ▷ v⌢e⌢y` by (2), and `v⌢e⌢y ▷ u⌢c⌢x` by the choice of `F_{c,e}`. This contradicts
(1). In the second case use `P` in the same way.

Call a pair `(u, v)` of different words of the same length *undecided* if neither `u ⊩ v` nor `v ⊩ u`.

*Step 2.* There are letters `c ≠ e` such that `(s⌢c, s⌢e)` is undecided. Otherwise every pair `(c, e)`
with `c ≠ e` is in `P ∪ Q`, for the sets `P, Q` of Step 1 with `u = v = s`. In this case `(c, e) ∈ P` if
and only if `(e, c) ∈ Q`. So `P` is large if and only if `Q` is large, and by Step 1 neither of them is
large. So there is a countable set `C` such that every pair in `P ∪ Q` has a member in `C`. But `A \ C`
has two different elements.

*Step 3.* If `(u, v)` is undecided, then there are letters `c, e` such that `(u⌢c, v⌢e)` is undecided.
Otherwise every pair `(c, e)` is in `P ∪ Q`. By Step 1 one of the two sets is not large. Let it be `Q`;
the other case is the same. Then there is a countable set `C` such that `(c, e) ∈ P` for all `c, e ∉ C`.
Let `F_{c,e}` be the corresponding regulators. Put `F(∅, ∅) = C` and `F(c⌢a, e⌢b) = F_{c,e}(a, b)` for `c,
e ∉ C`, and let the other values of `F` be empty. If `(x, y)` follows `F`, then `x_0, y_0 ∉ C`, and the
pair of the sequences without their first letters follows `F_{c,e}` with `c = x_0` and `e = y_0`. So `u⌢x
▷ v⌢y`. This means `u ⊩ v`, a contradiction.

*Step 4.* By Steps 2 and 3 there are ordinary points `x ≠ y` that begin with `s` such that `(x|n, y|n)` is
undecided for all `n > |s|`. By (1) we may assume that `x ▷ y`. Let `U` and `V` be as in (2). By (W2) and
(W1) there is `n > |s|` with `W(x|n) ⊆ U` and `W(y|n) ⊆ V`. So every ordinary point that begins with `x|n`
beats every ordinary point that begins with `y|n`. So `x|n ⊩ y|n`, with a regulator whose values are
empty. This is a contradiction. ∎

**Lemma 3.** Let `P` and `Q` be large, and for all letters `c, e` let `G(c, e) ⊆ A` be countable. Then
there are pairs `(c_n, e_n)`, `n ∈ ℕ`, in `P` for even `n` and in `Q` for odd `n`, such that `c_n, e_n ∉
G(c_m, e_m)` for `m < n`.

*Proof.* Choose the pairs one after the other. At every step only countably many letters are forbidden. ∎

## 3. Coded spaces

The spaces `P_O` and `Δ` satisfy (W1) and (W2), where the ordinary points are the points of the first
kind, by the definition of the topology. Every nonempty open set contains an ordinary point, because every
basic neighbourhood contains one of the sets `W(t)`.

**Proposition 4.** Let `B` be uncountable, and suppose that

> (3) for all countable sets `R, G ⊆ B`, `R` infinite, there is `i ∈ I` such that every `b ∈ R` is a value
`a_i(j)` with `L_i(j) ∉ G`.

Then the coded space has the limit property.

*Proof.* Let `s, s', P, Q` and `F_{c,e}` be given. For a letter `c = σb` write `|c| = b` and `σ(c) = σ`.
By Lemma 3 there are pairs `(c_n, e_n)`, in `P` for even `n` and in `Q` for odd `n`, such that the
elements `|c_n|` are different from each other and the elements `|e_n|` are different from each other (let
`G(c, e)` be the set of the letters `±|c|` and `±|e|`). Let `F_n` be the regulator that belongs to `(c_n,
e_n)`. Apply (3) to the set `R` of all `|c_n|` and `|e_n|` and to the set `G` of all `|d|` with `d ∈
F_n(∅, ∅)`, `n ∈ ℕ`. We get `i ∈ I` and numbers `j_n, j'_n` with

> `|c_n| = a_i(j_n)`, `|e_n| = a_i(j'_n)`, `l_n := L_i(j_n) ∉ G`, `l'_n := L_i(j'_n) ∉ G`.

The numbers `j_n` are different from each other, and so are the `j'_n`. So `j_n → ∞` and `j'_n → ∞`. For
`z ∈ B^ω` let `x^n(z)` be the sequence `(l_n, z_0, z_1, …)` with the sign `-σ(c_n)` at every letter, and
let `y^n(z)` be the sequence `(l'_n, z_0, z_1, …)` with the sign `-σ(e_n)` at every letter. By the
definition of the neighbourhoods `s⌢c_n⌢x^n(z) ∈ N_h(s, i, z)` if `j_n ≥ h`, and `s'⌢e_n⌢y^n(z) ∈ N_h(s',
i, z)` if `j'_n ≥ h`. So for `n → ∞`

> (4) `s⌢c_n⌢x^n(z) → (s, i, z)` and `s'⌢e_n⌢y^n(z) → (s', i, z)`.

Now choose `z, z' ∈ B^ω` such that `z_k ≠ z'_k` for all `k` and such that for every `n` the pair `(x^n(z),
y^n(z'))` follows `F_n`. For the first letters this is true because `l_n, l'_n ∉ G`. If the words `z|k`
and `z'|k` are chosen, then the sets `F_n(x^n(z)|(k+1), y^n(z')|(k+1))`, `n ∈ ℕ`, are determined, and they
forbid only countably many elements of `B` for `z_k` and `z'_k`. So the choice is possible. Let `p = (s,
i, z) ∈ W(s)` and `q = (s', i, z') ∈ W(s')`. Then `p ≠ q`, and by (4) the points have the required
property, for `P` with even `n` and for `Q` with odd `n`. ∎

*`P_O` satisfies (3):* let `α` be a countable ordinal that is infinite and larger than all elements of `R
∪ G`. Every `b ∈ R` is smaller than `α`, so it is a value `e_α(j)`, and `L_α(j) = α ∉ G`.

*`Δ` satisfies (3):* the sequences `J_r(l)` with `r ∈ R`, `l ∈ G` are countably many. Let `v ∈ B` be a
number that is not in `R` and that is not the first term of any of these sequences, and let `y = (v, r_0,
r_1, …)`, where `r_0, r_1, …` is an enumeration of `R` without repetition. Then `y ∈ I`. Every `r ∈ R` is
a term of `y`, and `l = J_r^{-1}(y)` is not in `G`, because `y = J_r(l)` has the first term `v`.

## 4. Kulesza's space

Let `A = S`. The ordinary points are the points of `S^ω`, and `W(s)` is the set of all points of `X_ord`
that begin with `s ∈ S^n`. (W1) is clear, and (W2) holds by the definition of the product topology. Every
nonempty open set contains an ordinary point: if `β < α` are countable ordinals, `α` a limit and `β` a
successor, then `t⌢(β, α + k)⌢w` is ordinary, and it converges to `t⌢(α, α + k)⌢w` for `β → α`.

**Proposition 5.** `X_ord` has the limit property.

*Proof.* Let `s, s', P, Q` and `F_{c,e}` be given, and let `k ≥ 1` be the length of `s` and `s'`. By Lemma
3 there are pairs `(c_n, e_n)`, in `P` for even `n` and in `Q` for odd `n`, such that for `m < n` the
ordinals `c_n` and `e_n` are larger than `c_m`, `e_m` and all elements of `F_m(∅, ∅)`, where `F_m` is the
regulator that belongs to `(c_m, e_m)`. (Let `G(c, e)` be the set of all `δ ∈ S` that are not larger than
all elements of the countable set `{c, e} ∪ F_{c,e}(∅, ∅)`.) Then the sequences `(c_n)` and `(e_n)` are
strictly increasing and have the same supremum `γ ∈ L`. All elements of the sets `F_n(∅, ∅)` are smaller
than `γ`. Choose `w, w' ∈ {α + k : α ∈ L}^ω` letter by letter such that `w_j ≠ w'_j` for all `j` and such
that for every `n` the pair `((γ + k)⌢w, (γ + k)⌢w')` follows `F_n`. This is possible, because `γ + k` is
not in `F_n(∅, ∅)`, and later only countably many of the uncountably many letters `α + k` are forbidden at
every step. Let

> `p = s⌢(γ, γ + k)⌢w`, `q = s'⌢(γ, γ + k)⌢w'`.

These are two different points of `X_ord`, `p ∈ W(s)` and `q ∈ W(s')`. Since `c_n → γ` and `e_n → γ`, the
points `s⌢c_n⌢(γ + k)⌢w` converge to `p`, and the points `s'⌢e_n⌢(γ + k)⌢w'` converge to `q`. So `p` and
`q` have the required property. ∎

Theorem 1 follows from Theorem A and Propositions 4 and 5.

## 5. Remarks

1. The proof for `X_ord` uses only the points of `S^ω`, which are dense in `ω₁^ω`, and the exceptional
points with `w ∈ {α + k : α ∈ L}^ω`. So the theorem holds for all subspaces of `ω₁^ω` that contain these
points, for example for the version of the space in [S], where `S(1) = {α + 1 : α ∈ L}`.

2. A metrizable space with `dim X = 0` can be embedded into a product `D^ω` with a discrete space `D`, and
the lexicographic order gives a continuous weak selection for `D^ω`. So Theorem 1 also shows again that
the three spaces have positive dimension, for `P_O` with every choice of the enumerations.

3. Positive dimension alone does not exclude weak selections. A metrizable space with a base of clopen
sets, `dim > 0` and even a linear order with open rays is described in "Weak selections on metrizable
spaces" in the public collection
[solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/weak-selections-metrizable)
(27 December 2026). It is not completely metrizable. By Theorem 1 no nonempty open subspace of `X_ord`,
`P_O` or `Δ` has a continuous injective map into it.

4. For *monotone* selections on `F(X)` the question has the answer "no" for all metrizable spaces, see
[monotone-selections-dimension-zero](https://github.com/m5991/monotone-selections-dimension-zero).

## 6. What was known

* The spaces and their properties: [R1, R2], [O], [K]; see [I, Section 2.3 and Appendix A] for a summary
  with exact references. In this repository only the definitions are used. That the spaces are completely
  metrizable and that `ind X = 0 < dim X` is quoted.
* The method. M. Levin [L] introduced regular and irregular finite sequences and their regulators and gave
  with them a short proof of `dim X_ord > 0`. O. V. Sipacheva [S, Definition 3.2] used regular *pairs* of
  sequences with regulators that depend on two words. Y. Ishiki [I, Lemma 13.9] shows for all three spaces
  that two sequences of ordinary points with prescribed first letters and with tails in given trees can
  converge to a common exceptional point. Our Propositions 4 and 5 are close to this lemma; we need two
  different limit points and one parameter `i` (one ordinal `γ`) for both.
* We found no earlier statement about continuous selections on these spaces.

## References

* [GN04] V. Gutev, T. Nogura, *Some problems on selections for hyperspace topologies*, Appl. Gen. Topol. 5
  (2004), 71–78.
* [GN07] V. Gutev, T. Nogura, *Selection problems for hyperspaces*, in: E. Pearl (ed.), Open Problems in
  Topology II, Elsevier 2007, 161–170.
* [I] Y. Ishiki, *Negative answers to two questions of Martin on strongly rigid metrics and dimension*,
  preprint, 22 December 2026, doi:10.5281/zenodo.25525544.
* [K] J. Kulesza, *An example in the dimension theory of metrizable spaces*, Topology Appl. 35 (1990),
  109–120.
* [L] M. Levin, *A remark on Kulesza's example*, Proc. Amer. Math. Soc. 128 (2000), 623–624.
* [MPP] J. van Mill, J. Pelant, R. Pol, *Selections that characterize topological completeness*, Fund.
  Math. 149 (1996), 127–141.
* [O] A. J. Ostaszewski, *A note on the Prabir Roy space*, Topology Appl. 35 (1990), 95–107.
* [R1] P. Roy, *Failure of equivalence of dimension concepts for metric spaces*, Bull. Amer. Math. Soc. 68
  (1962), 609–613.
* [R2] P. Roy, *Nonequality of dimensions for metric spaces*, Trans. Amer. Math. Soc. 134 (1968), 117–132.
* [RS] D. Repovš, P. V. Semenov, *Continuous selections of multivalued mappings*, in: M. Hušek, J. van
  Mill (eds.), Recent Progress in General Topology II, Elsevier 2002, 423–461.
* [S] O. V. Sipacheva, *Nonequality of dimensions for metric groups*, arXiv:math/0606146.
