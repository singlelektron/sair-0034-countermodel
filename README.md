# A rational counterexample to E13102 ⇒ E12294

**E13102 does not imply E12294.** SAIR Stage 2 research problem 0034 asks whether the implication holds for every magma, a set equipped with one binary operation. Bruno Le Floch gave an operation on the rational numbers satisfying E13102 in 2025. For that operation, E12294 at $(x,y,z)=(0,0,1)$ would require $0=-1/4$. This repository gives a Lean proof of the refutation and a second theorem about finite models of E13102. [Official problem, row 34](https://huggingface.co/datasets/SAIRfoundation/equational-theories-selected-problems/blob/cf2e964ae911e21421bc9dbf7e28cc8df7291983/data/stage2_evaluation_research.jsonl#L34) · [Le Floch’s construction](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972)

| Law | Identity for all $x,y,z$ |
| --- | --- |
| E13102 | $x=y\diamond((z\diamond(x\diamond(x\diamond z)))\diamond y)$ |
| E12294 | $x=y\diamond(((z\diamond y)\diamond x)\diamond(x\diamond y))$ |

**Finite models.** In any nontrivial finite magma satisfying E13102, left division defines an alternative loop on the same set. Only its identity has a two-sided inverse. Smith asked whether every element of every finite alternative loop has a two-sided inverse. He also reported a Mace4 search establishing this property through order 185. Combined with the Lean theorem, his computation gives a lower bound of 186 for a nontrivial finite model of E13102. The existence of such a model remains open. [Proof walkthrough](PROOF.md) · [Smith, §4.2](https://rangevoting.org/WarrenSmithPages/homepage/ipalt.pdf#page=9) · [Ormes and Vojtěchovský, Problem 5.1](https://cs.du.edu/~petr/data/papers/powers_and_alternative_laws.pdf#page=11)

## Reproduce the checks

With Git and elan available, run the following commands from the repository root. The project pins Lean and Mathlib to v4.36.0. The audit checks the transitive axiom dependencies of all project declarations and prints those of the main theorems. [Lean counterexample](MathMiner/Problems/SAIR0034.lean) · [Finite-model theorems](MathMiner/Problems/SAIR0034Finite.lean) · [Audit](scripts/Audit.lean)

```sh
lake exe cache get Mathlib.Data.Fintype.Card
lake build
lake env lean scripts/Audit.lean
```

To check the counterexample against the exact SAIR target, run the replay with Python 3 and the elan proxy `lean` on your path. It downloads the pinned problem file and judge, verifies the dataset digest, then runs the judge locally with its own Lean v4.33.1 toolchain. Elan can install this toolchain with `elan toolchain install leanprover/lean4:v4.33.1`. The local verdict was `ACCEPTED false`, with axiom dependencies `Classical.choice`, `Quot.sound`, and `propext`. [Replay script](scripts/replay.py) · [SAIR certificate specification](https://github.com/SAIRcompetition/equational-theories-lean-stage2/blob/817a4653bf762584931d49c6714c9fcfab7df66a/README.md#false-certificate)

```sh
python3 scripts/replay.py
```

## Provenance

Le Floch supplied the rational model, its two reduction identities, and the finite-model observations about translations, the common diagonal value, and inverse automorphisms. This AI-assisted formalization applies his model to row 0034 and derives the alternative-loop theorem. The bound through 185 comes from Smith’s manuscript and was not recomputed here. [Le Floch’s original post](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972) · [Equational Theories Project commentary](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/commentary/Equation13102.md)

On November 27, 2026, SAIR’s published final research batch contained no accepted answer to row 0034. A search of public ETP materials and solver records found no earlier explicit solution to this implication or its opposite-operation dual. Priority beyond the sources searched is undetermined. To reproduce the leaderboard count, run `python3 scripts/check_leaderboard.py` with curl installed. [Final research leaderboard](https://competition.sair.foundation/competitions/mathematics-distillation-challenge-equational-theories-stage2/leaderboard?leaderboardSource=research)
