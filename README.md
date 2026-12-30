# No continuous selection for pairs on the spaces of Roy, Ostaszewski and Kulesza

For a space `X` let `F(X)` be the family of its nonempty closed subsets with the Vietoris topology, and
let `F_2(X)` be the family of its subsets with one or two points. A *continuous selection* for such a
family chooses from every member `S` a point of `S` that depends continuously on `S`. V. Gutev and T.
Nogura ask in *Selection problems for hyperspaces* (Open Problems in Topology II, Chapter 17, Question 15;
also Problem 5.10 of Repovš and Semenov in Recent Progress in General Topology II):

> Is there a completely metrizable space `X` with a base of clopen sets, with `dim X ≠ 0`, and with a
> continuous selection for `F(X)`?

Three classical spaces are completely metrizable, have a base of clopen sets and satisfy `dim X ≠ 0`: the
space `Δ` of P. Roy (1962), the space `P_O` of A. J. Ostaszewski (1990) and the space `X_ord` of J.
Kulesza (1990). They are the natural candidates. This repository shows that none of them is an example,
not even for pairs of points.

**This only rules out these known candidates. The answer to the question itself is yes:** see
[closed-set-selection-positive-dimension](https://github.com/m5991/closed-set-selection-positive-dimension) (30 December 2026), which uses
another variant of the space of Kulesza.

**What is proved**

* **Theorem.** Let `X` be one of the three spaces, `O` a nonempty open subset of `X`, and `g : O → Z` a
  continuous injective map to a Hausdorff space `Z`. Then `F_2(Z)` has no continuous selection.
* So no nonempty open piece of the three spaces has a continuous selection for `F_2`, and no Hausdorff
  space that contains a copy of such a piece has one. In particular `F(X)` has no continuous selection for
  the three spaces.

**How.** The points of each space are infinite sequences of letters from an uncountable alphabet, together
with some exceptional points. A selection decides for every two points which one wins. Call two different
words of the same length *decided* if, up to countably many forbidden letters at every step, the points
that begin with the first word always win against those that begin with the second word, or always lose.
If all pairs of extensions by one letter are decided, then almost all of them are decided in the same way:
otherwise some pairs of both kinds converge to one pair of different exceptional points, where the
selection would have to have both values. This gives two different infinite sequences whose finite pieces
are never decided, and this contradicts the continuity of the selection at this pair. Regular words and
their regulators are due to M. Levin (2000), and their use for pairs to O. V. Sipacheva (2006).

## Files

* [`PROOF.md`](PROOF.md): the complete written proof, with the definitions of the three spaces.
* [`NoWeakSelection.lean`](NoWeakSelection.lean): the same proof in Lean 4 with Mathlib 4.36.0. The three
  spaces are `Roy`, `Ostaszewski` and `kulesza`, and the main statements are `main_theorem`,
  `no_weak_selection` and `no_closed_selection`. There is no `sorry` and no `native_decide`, and only the
  three standard axioms are used (`propext`, `Classical.choice`, `Quot.sound`).
* `check/run.sh`: compiles the file and checks it with Lean's own kernel and with nanoda, an independent
  kernel written in Rust. The output of one run is in `check/results.txt`.
* `check/definitions.py`: compares the four copied definitions with the current file of Formal
  Conjectures.

```
./check/run.sh                 # needs elan, git and about 7 GB of disk for the compiled Mathlib
python3 check/definitions.py
```

## What is assumed, and what was not checked

* The definitions of the three spaces are taken from Appendix A of a preprint of Y. Ishiki (2026), which
  gives page references to the original papers. We could not read the original papers of Kulesza and
  Ostaszewski. In the Lean file a set is open in `Roy` and `Ostaszewski` if it contains with every point
  one of the basic neighbourhoods of this point.
* That the three spaces are completely metrizable, have a base of clopen sets and have positive dimension
  is quoted, and it is not in the Lean file. It is needed to call them candidates for the question, but
  not for the theorem. For `P_O` positive dimension is known if the enumerations in the definition are
  chosen suitably. The theorem holds for every choice.
* The Lean file proves that the spaces `Roy` and `Ostaszewski` are Hausdorff spaces and that the
  enumerations and bijections in their definitions exist.
* We searched the literature (the surveys of Gutev and of Repovš and Semenov, zbMATH, arXiv, papers that
  cite the sources of the question) and the public collections of machine-made proofs, including their
  issues and pull requests, on 30 December 2026. We found no earlier statement about continuous selections
  on these spaces. This is not a proof that there is none.

## Earlier work used or compared

* The spaces: P. Roy, Bull. Amer. Math. Soc. 68 (1962) and Trans. Amer. Math. Soc. 134 (1968); A. J.
  Ostaszewski, Topology Appl. 35 (1990), 95–107; J. Kulesza, Topology Appl. 35 (1990), 109–120.
* The method: M. Levin, *A remark on Kulesza's example*, Proc. Amer. Math. Soc. 128 (2000); O. V.
  Sipacheva, *Nonequality of dimensions for metric groups*,
  [arXiv:math/0606146](https://arxiv.org/abs/math/0606146); Y. Ishiki, *Negative answers to two questions
  of Martin on strongly rigid metrics and dimension*, preprint 2026,
  [doi:10.5281/zenodo.25525544](https://doi.org/10.5281/zenodo.25525544), Section 13.
* A metrizable space with a base of clopen sets and `dim X > 0` that does have a continuous selection for
  `F_2` is in the public collection
  [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/weak-selections-metrizable)
  (27 December 2026). It is not completely metrizable.
* For monotone selections the answer to the question is "no" for all metrizable spaces:
  [monotone-selections-dimension-zero](https://github.com/m5991/monotone-selections-dimension-zero).

## How this was made

AI agents (Claude, by Anthropic) found and wrote these proofs, wrote the Lean file and wrote this text, on
30 December 2026. Another AI agent that saw nothing but the statements and the proof searched it for an
error. It found the proof correct and asked for more detail in some places, which was added. An AI model
of another company then checked the whole proof and the Lean statements, and found no error. No human mathematician has taken part yet. Corrections
and references to earlier work are welcome.

## Licence

Apache License 2.0, see [LICENSE](LICENSE) and [NOTICE](NOTICE).
