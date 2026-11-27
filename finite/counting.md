# A finite E13102 model cannot have order divisible by three

Let a nonempty finite magma of order $n$ satisfy E13102. In the associated loop write
$q(x,y)=xy$, let $e$ be its identity, let $B(x)$ be the right inverse of $x$, and set
$S(x)=xx$. The loop construction gives $(xy)B(x)=y$, the automorphism identity
$S=B^{-2}$, and left alternativity. Thus, writing $P_x(y)=xy$, we have
$P_{S^j(x)}=P_x^{2^j}$ and $S^j(x)=P_x^{2^j}(e)$ for every $j\ge 0$.
[Loop construction](../MathMiner/Problems/SAIR0034Finite.lean)

Consider the permutation $T(x,y)=(xy,B(x))$ of the $n^2$ ordered pairs.
The crossed-inverse identity gives $T^3(x,y)=(B(x),B(y))$, and $T$ fixes $(e,e)$.
We show that every other cycle has length divisible by three.

Suppose a cycle has length $d$ coprime to three. Either $2d$ or $4d$ has the form
$6k+2$. Every pair $(x,y)$ on this cycle satisfies
$T^{3(2k+1)}(x,y)=T(x,y)$. Comparing the two coordinates gives
$B^{2k+1}(x)=xy$ and $B^{2k}(y)=x$. Thus $y=S^k(x)$, and
$B(x)=S^k(xy)=S^k(x)S^{2k}(x)$. With $a=2^k$, this last identity becomes
$B(x)=P_x^{a+a^2}(e)$. Since $xB(x)=e$, we obtain $P_x^{1+a+a^2}(e)=e$.

Doubling the exponent gives another return, after $1+1+2a+2a^2$ steps.
The original magma's row at $x$ is the inverse permutation of $P_x$, so it
also returns to $e$ at this exponent. A previously proved obstruction says that
a return at a sum of four powers of two forces $x=e$. We then have
$y=S^k(e)=e$. This proves the assertion about cycle lengths. Summing them gives
$3\mid n^2-1$ and hence $3\nmid n$.
[Four-power obstruction](../MathMiner/Problems/SAIR0034OrbitObstruction.lean) ·
[Lean proof of the cardinality restriction](../MathMiner/Problems/SAIR0034TripleOrbits.lean)

The Lean theorem is `MathMiner.SAIR0034.finiteModel_three_not_dvd_card`. It applies
to every nonempty finite carrier, including models with several different inverse-cycle
lengths. Kernel checking reports the standard axioms `propext`, `Classical.choice`,
and `Quot.sound`. Orders coprime to three still require other arguments.
