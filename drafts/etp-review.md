# Review request for the finite-model question on E13102

Bruno Le Floch asked whether E13102 implies E2 on finite magmas, after giving an infinite rational model and deriving several identities for finite models. A Lean formalization is available for review. Its statement is that for any finite set with any binary operation $p$ satisfying

$$
x=p(y,p(p(z,p(x,p(x,z))),y))\qquad\text{for all }x,y,z,
$$

any two elements are equal. Reversing the operation gives the same conclusion for E33273. Together with Le Floch’s infinite model, this classifies one dual pair of Austin laws. [ETP blueprint question](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/blueprint/src/chapter/hard.tex#L110) · [Le Floch’s model and observations](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972) · [Finite-model conjecture](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554696743)

The proof uses the square and crossed-inverse identities of the associated loop to constrain a finite permutation action. The exposition gives a short argument using published group theory. The unconditional Lean theorem derives the needed contradiction by transfer. [Mathematical proof and references](https://github.com/singlelektron/sair-0034-countermodel/blob/ab9055ea2f313d4c1a51b7c4aac36214565e682b/finite/PROOF.md) · [Exact Lean statement](https://github.com/singlelektron/sair-0034-countermodel/blob/ab9055ea2f313d4c1a51b7c4aac36214565e682b/MathMiner/Problems/SAIR0034Unconditional.lean#L11-L29)

At revision `ab9055e`, the Lean 4.36.0 build and axiom audit passed, the finite implications checked against the literal ETP equations, and Nanoda accepted the exported finite-model theorem. AI tools assisted with proof development, formalization, documentation, and internal review. For the separate SAIR implication, YanbiaoLab’s earlier E13102 and E12294 certificates already imply the negative answer. [Reproduction instructions](https://github.com/singlelektron/sair-0034-countermodel/blob/ab9055ea2f313d4c1a51b7c4aac36214565e682b/finite/README.md) · [E13102 certificate](https://github.com/YanbiaoLab/Order5-Austin-Law-Proofs/blob/efb6a8a61a1047acc41f1b6ce971e0e78ab6e171/proofs/Equation13102/InfiniteModel.lean) · [E12294 certificate](https://github.com/YanbiaoLab/Order5-Austin-Law-Proofs/blob/97b01ff46084d6b8960e017d1ddbb74e5f54d312/proofs/Equation12294/AllModelsTrivial.lean)

Are there earlier proofs of finite triviality that should be cited? Would a reference in the equation commentary or a change to the blueprint be the more useful next step?
