# Finite models of E13102

**Result, 2026-11-27.** Every finite magma satisfying E13102 has at most one element. The one-element multiplication satisfies the law. An infinite model on the dyadic rationals was already known. The finite proof uses the crossed-inverse identity and the specific square law of the associated loop. The general question about two-sided inverses in arbitrary finite alternative loops remains open. [Complete proof](PROOF.md) · [Le Floch's question](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554696743) · [Prior work and search coverage](sources.md)

## Reproduce the Lean proof

The theorem `MathMiner.SAIR0034.finiteModel_subsingleton` accepts an arbitrary binary operation on any finite type. Its only mathematical hypothesis is the displayed E13102 equation. `Subsingleton M` says that any two elements are equal and includes the empty carrier. The following downstream example spells out both the original equation and the E2 conclusion. [Final theorem](../MathMiner/Problems/SAIR0034Unconditional.lean) · [Proof outline](PROOF.md#the-kernel-checked-proof)

```bash
lake build
lake env lean scripts/Audit.lean
lake env lean --stdin <<'LEAN'
import MathMiner
open MathMiner.SAIR0034
#check finiteModel_subsingleton
#print axioms finiteModel_subsingleton

example {M : Type u} [Finite M] (p : M → M → M)
    (h : ∀ x y z, x = p y (p (p z (p x (p x z))) y)) :
    ∀ x y : M, x = y :=
  (finiteModel_subsingleton p h).allEq
LEAN
```

Lean 4.36.0 reports `propext`, `Classical.choice`, and `Quot.sound` for the final theorem. The repository-wide audit checked all 650 declarations in this public project against the same allowlist. The earlier theorem `finiteModel_subsingleton_of_congruence` remains available as a short reduction using two published group results. The unconditional theorem uses an alternative proof of the precise congruence and central-extension facts needed by E13102. [Earlier reduction](../MathMiner/Problems/SAIR0034FiniteTriviality.lean) · [Formal assembly](../MathMiner/Problems/SAIR0034DyadicEndgame.lean)

## Verify the original equation and the proof term independently

Run the following command from the repository root with Git, elan and Python 3 available. The verifier fetches the official ETP equation index at a pinned revision, validates the SHA-256 of the entire file, and uses its literal equation strings to check E13102 and E33273 against E2, and E13102 against E12294 on finite carriers. It checks the implication at an arbitrary universe and also applies it to the empty carrier. The optional `--nanoda` step exports the final proof and checks it using the independent Rust type checker bundled with the pinned Lean toolchain. It temporarily uses about 500 MiB of disk space. For offline use, pass `--equations /path/to/eq_size5.txt`. [Verification script](verify.py) · [Pinned ETP index](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/data/eq_size5.txt)

```bash
python3 finite/verify.py --nanoda
```

At revision `ab9055e`, a local build recompiled all 42 project proof modules from source. The ETP antecedent and the SAIR row have the same expression tree. Lean accepted the literal finite implications, and Nanoda accepted the exported main theorem using the three permitted axioms. [Verified revision](https://github.com/singlelektron/sair-0034-countermodel/tree/ab9055ea2f313d4c1a51b7c4aac36214565e682b) · [Source comparison and scope](sources.md)

## Independent approaches

| Approach | Result and evidence |
| --- | --- |
| Alternative loops | A nonempty finite magma satisfies the law exactly when it is recovered from a right alternative crossed-inverse loop with the specified square law. The local E12294 test on finite E13102 models is a special case of YanbiaoLab’s earlier universal E12294 theorem. [Earlier result](sources.md#earlier-public-repositories) [Lean characterization](../MathMiner/Problems/SAIR0034Characterization.lean) |
| Permutation cycles | Lean identifies the multiplicative order of two modulo every cycle length of a given loop translation. Every nonempty model has order coprime to six. A separate handwritten packing argument with executable arithmetic excludes orders 2 through 193,614. Its first surviving parameters are only necessary conditions. [Translation theorems](../MathMiner/Problems/SAIR0034Translations.lean) · [Triple counting](counting.md) · [Packing proof and commands](orbits.md) |
| Automated equational reasoning | Twenty reproducible certificates exclude specific row periods. Lean checks the resulting 527-element lower bound from E13102 alone. Saturation at period 8191 stopped without a contradiction. [Search, replay and limits](atp/README.md) |
| Finite constructions | Lean excludes finite images of Le Floch's rational submagmas with more than one element, all candidates with affine rows over one abelian group, and isotopes of arbitrary groups. A direct search also refutes 564 two-chart tables over prime fields. [Chart argument and experiment](constructions.md) · [Group isotopes](../MathMiner/Problems/SAIR0034GroupImages.lean) |

AI agents assisted with internal checks of the original permutation relations, the finite matrix relators, the odd-composite case, and the earlier bounded experiments. For the unconditional proof, the internal review also compared the signed-prime argument with Mennicke’s original paper and rechecked the literal E13102-to-E2 implication. [Formal proof and sources](PROOF.md#the-kernel-checked-proof) · [Attribution and AI assistance](../README.md#provenance)
