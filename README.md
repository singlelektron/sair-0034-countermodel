# Finite and infinite models of E13102

**Every finite magma satisfying E13102 has at most one element.** Bruno Le Floch conjectured this in November 2025 after constructing an infinite model on the rational numbers. Reversing the operation gives the same conclusion for E33273. Both equations are therefore Austin laws. Each has an infinite model and only trivial finite models. [Finite-model proof](finite/PROOF.md) · [Lean theorem](MathMiner/Problems/SAIR0034Unconditional.lean) · [Le Floch’s conjecture](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554696743)

**Every counterexample to SAIR Stage 2 research problem 0034 is infinite.** The problem asks whether E13102 implies E12294 for a set with one binary operation. On a finite set the implication holds, since all elements of an E13102 model are equal. On the rationals, Le Floch’s operation satisfies E13102 but gives $0$ and $-1/4$ on the two sides of E12294 at $(x,y,z)=(0,0,1)$. [Official problem, row 34](https://huggingface.co/datasets/SAIRfoundation/equational-theories-selected-problems/blob/cf2e964ae911e21421bc9dbf7e28cc8df7291983/data/stage2_evaluation_research.jsonl#L34) · [Counterexample calculation](PROOF.md)

| Law | Identity for all $x,y,z$ |
| --- | --- |
| E13102 | $x=y\diamond((z\diamond(x\diamond(x\diamond z)))\diamond y)$ |
| E12294 | $x=y\diamond(((z\diamond y)\diamond x)\diamond(x\diamond y))$ |

## Reproduce the checks

With Git and elan available, run the following commands from the repository root. The project pins Lean and Mathlib to v4.36.0. The audit checks the transitive axiom dependencies of all project declarations and prints those of the main theorems. [Lean counterexample](MathMiner/Problems/SAIR0034.lean) · [Finite-model theorem](MathMiner/Problems/SAIR0034Unconditional.lean) · [Audit](scripts/Audit.lean)

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

At revision `ab9055e`, a local build compiled all 42 project proof modules and the audit passed for all 650 project declarations. The command below checks the finite implications against the literal equations in the pinned Equational Theories Project index, including the dual law and the finite version of row 0034. Nanoda independently accepted the exported main theorem with only `propext`, `Classical.choice`, and `Quot.sound`. The GitHub Actions workflow runs the finite checks and the SAIR replay in separate jobs and saves their logs by commit. [Verified proof revision](https://github.com/singlelektron/sair-0034-countermodel/tree/ab9055ea2f313d4c1a51b7c4aac36214565e682b) · [Verification details](finite/README.md) · [Workflow](.github/workflows/verify.yml)

```sh
python3 finite/verify.py --nanoda
```

To check the counterexample against the exact SAIR target, run the replay with Python 3 and the elan proxy `lean` on your path. It downloads the pinned problem file and judge, verifies the dataset digest, then runs the judge locally with its own Lean v4.33.1 toolchain. Elan can install this toolchain with `elan toolchain install leanprover/lean4:v4.33.1`. The local verdict was `ACCEPTED false`, with axiom dependencies `Classical.choice`, `Quot.sound`, and `propext`. [Replay script](scripts/replay.py) · [SAIR certificate specification](https://github.com/SAIRcompetition/equational-theories-lean-stage2/blob/817a4653bf762584931d49c6714c9fcfab7df66a/README.md#false-certificate)

```sh
python3 scripts/replay.py
```

## Provenance

Le Floch supplied the rational model, its two reduction identities, and the finite-model observations about translations, the common diagonal value, and inverse automorphisms. This AI-assisted project formalizes the counterexample and proves finite triviality. Its [first public revision](https://github.com/singlelektron/sair-0034-countermodel/tree/81816fd58f4dae27e3bd3e077fdc07cd0513e228) gave a reduction to alternative loops which, combined with Warren D. Smith’s reported computation, excluded orders 2 through 185. The all-orders proof uses the extra identities forced by E13102. Smith’s question for arbitrary finite alternative loops remains open. YanbiaoLab’s September archive explicitly lists the finite side of E13102 as open. The prior-work record covers the dual law, published group theory and public solver repositories. [Prior work](finite/sources.md) · [Le Floch’s original post](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972) · [Equational Theories Project commentary](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/commentary/Equation13102.md)

**Correction to the first release.** YanbiaoLab archived a Lean certificate for Le Floch’s nontrivial rational E13102 model on September 11, 2026. On September 15 it also proved that E12294 forces every two elements of any magma to be equal. Applying the second theorem to the first model rules out E12294 there. Together these results already settle SAIR row 0034 in the negative. [September 11 E13102 certificate](https://github.com/YanbiaoLab/Order5-Austin-Law-Proofs/blob/efb6a8a61a1047acc41f1b6ce971e0e78ab6e171/proofs/Equation13102/InfiniteModel.lean#L63-L72) · [September 15 E12294 theorem](https://github.com/YanbiaoLab/Order5-Austin-Law-Proofs/blob/97b01ff46084d6b8960e017d1ddbb74e5f54d312/proofs/Equation12294/AllModelsTrivial.lean#L258-L266)

This repository supplies the explicit witness $(0,0,1)$ and a local replay for the exact SAIR row. Its additional result is the all-orders finite theorem. The November 27 check of the published SAIR research leaderboard found no accepted entry on row 0034. To reproduce that competition statistic, run `python3 scripts/check_leaderboard.py` with curl installed. [September finite-status record](https://github.com/YanbiaoLab/Order5-Austin-Law-Proofs/blob/1db9879b46f480e618e98338bb5e307fe4f254e0/proofs/Equation13102/README.md#L5-L14) · [Final research leaderboard](https://competition.sair.foundation/competitions/mathematics-distillation-challenge-equational-theories-stage2/leaderboard?leaderboardSource=research)

**AI assistance.** AI tools assisted with proof development, Lean formalization, documentation, and internal review. Lean and Nanoda checked the formal finite-model result. The mathematical sources for the loop construction and the group-theoretic arguments are credited at the steps that use them. [Mathematical proof](finite/PROOF.md) · [Source record](finite/sources.md)

## Citation and reuse

To cite the proof artifact, use *Finite and infinite models of E13102* and the Git commit you checked. When citing the conjecture, the rational model, or the earlier Lean certificates, cite the original records linked above. [Software citation metadata](CITATION.cff) · [Verified proof sources at `ab9055e`](https://github.com/singlelektron/sair-0034-countermodel/tree/ab9055ea2f313d4c1a51b7c4aac36214565e682b)

The repository’s original code and documentation are available under the MIT License. The Lean and Mathlib dependencies, upstream datasets, judge software, and referenced publications retain their own terms and attribution. [License](LICENSE)
