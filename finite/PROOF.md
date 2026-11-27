# Every finite model of E13102 has at most one element

**Theorem.** Suppose a binary operation $p$ on a finite set $M$ satisfies

$$
x=p\bigl(y,p\bigl(p(z,p(x,p(x,z))),y\bigr)\bigr)
\qquad(x,y,z\in M).
$$

Then any two elements of $M$ are equal. This answers Bruno Le Floch's question about E13102 implying E2 on finite magmas. His infinite rational example shows that the finite hypothesis is essential. [Le Floch’s conjecture](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554696743) · [His infinite example](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972) · [ETP statement](https://github.com/teorth/equational_theories/blob/02b063b67143a897f070803482691c820770501d/commentary/Equation13102.md)

## Permutations obtained from the magma

The empty case is immediate. For a nonempty model, the left divisions of $p$ define a loop on the same set. Write its multiplication as $xy$, its identity as $e$, and its left translation by $x$ as $P_x$. There is an automorphism $B$ such that

$$
(xy)B(x)=y,\qquad \theta(x):=xx=B^{-2}(x),\qquad P_{\theta(x)}=P_x^2 .
$$

Here is the automorphism calculation in Le Floch’s finite-model reduction. Write $L_x(y)=p(x,y)$ for the original left translations. They are bijections, and $p(v,p(u,v))=B(u)$ for every $u,v$, with $B$ a permutation. Set $t=p(x,y)$. Three applications of the identity give

$$
p(y,t)=B(x),\qquad p(t,B(x))=B(y),\qquad
p(B(x),B(y))=B(t)=B(p(x,y)).
$$

Thus $B L_x=L_{B(x)} B$. Taking the inverse translations gives $B L_x^{-1}=L_{B(x)}^{-1} B$. Since the loop product is $xy=L_x^{-1}(y)$, this says $B(xy)=B(x)B(y)$. In particular $\theta=B^{-2}$ also preserves the loop product. The left-division construction gives the crossed-inverse and square identities displayed above. [Le Floch’s observations](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972) · [Derivation of the loop identities](../PROOF.md#left-division-in-a-finite-model) · [Lean proof](../MathMiner/Problems/SAIR0034Finite.lean#L56-L85)

On $M\times M$ define the following permutations. Products of permutations act from right to left.

$$
J(x,y)=(y,Bx),\quad U(x,y)=(x,xy),\quad A(x,y)=(\theta x,y),\quad C(x,y)=(Bx,By).
$$

The element $C$ commutes with all three generators. Applying $JU$ successively to $(x,y)$ gives $(xy,Bx)$, $(y,B(xy))$ and $(Bx,By)$. For the last equality, applying the crossed-inverse identity to $(xy)B(x)=y$ gives $yB(xy)=Bx$. Also $J A J^{-1}(x,y)=(x,\theta y)$, so $A J A J^{-1}=C^{-2}$. Together with $P_{\theta x}=P_x^2$ these identities give

$$
J^2=(JU)^3=C,\qquad (AJ)^2=C^{-1},\qquad A^{-1}UA=U^2 .
$$

Put $m=\operatorname{ord}(U)$. Conjugation preserves order and $U^2$ has order $m/\gcd(2,m)$, so $m$ is odd. If $m=1$, applying $U$ to $(x,e)$ gives $x=e$ for every $x$. Assume henceforth that $m>1$.

## A short proof using published group results

### The congruence quotient

Let $G=\langle J,U,A\rangle$, $K=\langle C\rangle$ and $H=\langle J,U,A^2\rangle$. Then $K$ is central and contained in $H$. Write bars for images in $G/K$. We construct a surjection

$$
\pi:\operatorname{SL}_2(\mathbb Z/m\mathbb Z)\longrightarrow H/K .
$$

Over $\mathbb Z[1/2]$ put

$$
l=\begin{pmatrix}1&0\\1&1\end{pmatrix},\qquad
s=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
t=\begin{pmatrix}2&0\\0&1/2\end{pmatrix}.
$$

The Behr–Mennicke presentation of $\operatorname{SL}_2(\mathbb Z[1/2])$ on these matrices has the relators
$s^4=1$, $s^2=(st)^2=(sl)^3=(stl^2)^3$, and $t^{-1}lt=l^4$.
Map $(l,s,t)$ to $(\bar U,\bar J,\bar A^2)$. The permutation relations give
$\bar J^2=(\bar J\bar U)^3=1$ and $\bar J\bar A\bar J^{-1}=\bar A^{-1}$.
Consequently $(\bar J\bar A^2)^2=1$. Conjugating $\bar J\bar A^2\bar U^2$ by $\bar A$ gives $\bar J\bar U$, so $(\bar J\bar A^2\bar U^2)^3=1$. Finally $\bar A^{-2}\bar U\bar A^2=\bar U^4$. Thus all the defining relations hold. [Nyberg-Brodda, presentation (3) and its sources](https://arxiv.org/html/2401.08146#S2.E3)

Mennicke's normal-closure theorem identifies the kernel of reduction modulo odd $m$ with the normal closure of $l^m$ in $\operatorname{SL}_2(\mathbb Z[1/2])$. The homomorphism just constructed kills $l^m$, and therefore factors through reduction. The reduction is onto. This gives $\pi$ with the prescribed images of all three matrices. Behr and Mennicke give the resulting finite presentation directly in equation (2.4). Hsu's Appendix A states the normal-closure theorem and identifies Beyl's corrections to its historical proof. [Behr–Mennicke, §2, p. 1433](https://doi.org/10.4153/CJM-1968-144-7) · [Nyberg-Brodda, before Corollary 2.2](https://arxiv.org/html/2401.08146) · [Hsu, Theorem A.1](https://wstein.org/edu/Fall2003/252/lectures/09-19-03/Hsu-Identifying_congruence_subgroups_of_the_modular_group.pdf)

### The central kernel

Put $L=\operatorname{SL}_2(\mathbb Z/m\mathbb Z)$. Form the group

$$
E=\{(h,g)\in H\times L:hK=\pi(g)\}.
$$

The projection $E\to L$ is onto and has central kernel $K\times\{I\}$. For odd $m$ the Schur multiplier $H_2(L,\mathbb Z)$ vanishes. Dong, Lin and Ng credit Mennicke (1967) with the odd case. Beyl (1986) corrected the earlier calculation and treated general moduli. The five-term homology sequence for this central extension contains the exact segment

$$
H_2(L,\mathbb Z)\longrightarrow K\times\{I\}\longrightarrow E_{\mathrm{ab}} .
$$

Indeed, the usual middle term consists of the coinvariants of the abelian kernel under conjugation, and centrality makes that action trivial. Thus $K\times\{I\}$ injects into the abelianization of $E$. [Beyl, Theorem 3.9, p. 32](https://gdz.sub.uni-goettingen.de/id/PPN266833020_0191?tify=%7B%22pages%22%3A%5B40%5D%7D) · [Dong–Lin–Ng, Theorem 2.1, p. 2131](https://msp.org/ant/2015/9-9/ant-v9-n9-p.pdf) · [Nyberg-Brodda, remark after Corollary 2.2](https://arxiv.org/html/2401.08146)

Reduce $l,s,t$ modulo $m$. By construction the pairs $u=(U,l)$, $j=(J,s)$ and $d=(A^2,t)$ belong to $E$. In each coordinate we have $j^2=(ju)^3$ and $d^{-1}ud=u^4$. In the matrix coordinate $s^2=(sl)^3=-I$. Writing the abelianization additively therefore gives

$$
2[j]=3[j]+3[u],\qquad [u]=4[u].
$$

Hence $[j]=-3[u]=0$. In particular $j^4=(C^2,I)$ maps to zero in $E_{\mathrm{ab}}$. This element is in the central kernel, which injects there, so $C^2=1$.

It follows that $B^2=1$ and $xx=B^{-2}(x)=x$ for every $x$. Since $xe=x$, left cancellation gives $x=e$. This proves the theorem.

## The kernel-checked proof

The unconditional Lean proof uses the permutation identities above to choose a prime from a shortest squaring orbit. At this prime, transfer contradicts the order of the central permutation. [Final statement](../MathMiner/Problems/SAIR0034Unconditional.lean) · [Assembly of the contradiction](../MathMiner/Problems/SAIR0034DyadicEndgame.lean)

1. **Choose a prime and a level.** In a nontrivial finite loop, choose the shortest squaring orbit of a nonidentity element and let its length be $k$. It exceeds one. If $k=2h$, an element and the opposite point on its orbit commute. Their product is fixed by $h$ squarings, so minimality forces that product to be the identity. This would give a two-sided inverse to a nonidentity element, contrary to the loop construction. Restrict to the points fixed by $k$ squarings. On this set $A^k=1$, so $m=\operatorname{ord}(U)$ divides $2^k-1$. As $k$ is odd, $m$ is prime to six. The smallest prime divisor $r$ of $k$ divides $\operatorname{ord}(C^2)$. It does not divide $2^k-1$, since otherwise the order of two modulo $r$ would be a divisor of $k$ strictly between $1$ and $r$. Thus $r$ is odd and $r\nmid m$. [Least-period and prime-selection proofs](../MathMiner/Problems/SAIR0034Uniform.lean)
2. **Construct a representation of actual dyadic matrices.** In any quotient killing $C$, the assignments $l\mapsto\bar U$, $s\mapsto\bar J$, $t\mapsto\bar A^2$ extend to a homomorphism $\varphi$ from $D=\mathrm{SL}_2(\mathbb Z[1/2])$. The proof identifies the integral projective group with $C_2*C_3$ by a ping-pong argument and lifts its presentation to $\mathrm{SL}_2(\mathbb Z)$. The two adjacent copies of that integral group generate $D$. The two prescribed representations agree on the intersection, and a reduced alternating word outside the intersection cannot represent the identity. This proves the extension on the matrix group itself. [Integral presentation](../MathMiner/Problems/SAIR0034IntegerModular.lean) · [Generation](../MathMiner/Problems/SAIR0034DyadicGeneration.lean) · [Gluing and generator images](../MathMiner/Problems/SAIR0034DyadicRepresentation.lean)
3. **Centralize the congruence kernel.** Let $N$ be the kernel of reduction from $D$ modulo $m$. Since $\varphi(l)^m=1$, $\varphi$ kills both elementary shears with parameter in $m\mathbb Z[1/2]$. Mennicke’s first-row argument then shows that $\varphi(t)$ centralizes $\varphi(N)$. The Lean proof normalizes a primitive dyadic row and uses Dirichlet’s theorem to choose primes in two signed residue classes. Now the centralizer of $\varphi(N)$ is normal in $\varphi(D)$. In the quotient by the centralizer, $t=1$ and $t^{-1}lt=l^4$ give $l^3=1$. Since $l^m=1$ and $\gcd(m,3)=1$, the image of $l$ is trivial. The relation $s^2=(sl)^3$ kills $s$ as well. These three generators exhaust $D$, proving that $\varphi(N)$ is central. [Mennicke, §2, Lemma 2.1](https://doi.org/10.1007/BF01425756) · [Formal row argument](../MathMiner/Problems/SAIR0034MennickeDilation.lean) · [Centrality at the chosen level](../MathMiner/Problems/SAIR0034DyadicReductionCenter.lean)
4. **Apply transfer at the selected prime.** Take the image of the pair consisting of $\varphi$ and reduction, and pull it back along the central quotient of the permutation group used in the proof. This gives two successive central extensions over $L=\mathrm{SL}_2(\mathbb Z/m\mathbb Z)$. The group $L$ is perfect because $m$ is prime to six. Restriction to the first commutator subgroup gives a central surjection onto $L$. The lifted turn belongs to the second commutator subgroup, its fourth power lies in the kernel, and that fourth power projects to $C^2$. To apply transfer, split $m$ into prime powers by the Chinese remainder theorem. Over each prime power, every $r$-subgroup is cyclic, by reduction to the residue field and a cyclic diagonal subgroup of prime-to-$r$ index in a finite extension field. Lifts of distinct factors commute because the upper and lower shears in each factor have orders coprime to the corresponding orders in the other factors. The preimage of a Sylow $r$-subgroup is therefore abelian. Transfer shows that the order of the lifted fourth power divides the index of this preimage, which is prime to $r$. This contradicts $r\mid\operatorname{ord}(C^2)$. [Local cyclicity](../MathMiner/Problems/SAIR0034LocalSylow.lean) · [Composite levels](../MathMiner/Problems/SAIR0034CongruenceSylow.lean) · [Transfer](../MathMiner/Problems/SAIR0034Transfer.lean) · [Graph and pullback](../MathMiner/Problems/SAIR0034GraphPullback.lean)

The shorter proof above uses the complete odd-level presentation and the odd-modulus multiplier calculation. Lean retains that argument as the separate conditional theorem `finiteModel_subsingleton_of_congruence`. The final theorem derives its prime-specific contradiction directly. [Short formal reduction](../MathMiner/Problems/SAIR0034FiniteTriviality.lean) · [Reproduction commands](README.md#reproduce-the-lean-proof)
