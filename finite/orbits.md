# Orbit restrictions for a finite E13102 model

The finite-quotient proof settles the existence question in all orders. The orbit argument below independently excluded orders 2 through 193,614. The permutation reduction is handwritten, the final arithmetic is executable Python, and the length-2,047 contradiction has a Lean certificate. [Full proof](PROOF.md) · [Lean orbit certificates](../MathMiner/Problems/SAIR0034PeriodCertificates.lean)

| Independently excluded distinguished lengths | First surviving reduced order | Half-period | Distinguished length |
| --- | ---: | ---: | ---: |
| None | 651 | 5 | 31 |
| 31 | 5,083 | 11 | 2,047 |
| 31, 127, 2,047 | 193,615 | 23 | 178,481 |

The table uses only the filters specified below. In particular, 651 is divisible by 3 and already violates the independent [counting obstruction](counting.md). The exclusions in the last two rows are explicit premises of the arithmetic program. We give handwritten proofs for 31 and 127 below. For the last row, the separate theorem `noModelOrbit2047` certifies the length-2,047 exclusion; the reduction to the arithmetic filter is handwritten. The one-element model satisfies E13102. The rows classify necessary parameters. A surviving row does not construct a finite magma. To reproduce the table from the repository root, run

```sh
python3 finite/orbits.py 651
python3 finite/orbits.py 5083 --exclude 31
python3 finite/orbits.py 250000 --exclude 31 127 2047
```

The last command gives precisely two triples through 250,000. Both have half-period 23 and distinguished length 178,481. The orders are 193,615 and 243,341.

## The permutation action

Write the magma product as `*`, with left translation $L_x(y)=x*y$. For every finite nontrivial model of E13102, there is an element $0$ with $0*y=y$ and $x*x=0$. The operation is Latin. The map $B(x)=x*0$ is an automorphism. Set $\theta=B^{-2}$. The identities used throughout are

$$y*(x*y)=Bx, \qquad L_{\theta x}=L_x^2.$$

Here is a direct derivation. Set $A_y(x)=y*(x*y)$ and $C_z(x)=z*(x*(x*z))$. E13102 states $A_yC_z=1$, so finiteness makes all $A_y$ the same permutation $B$ and all $C_z$ its inverse. The factorization $A_y=L_yR_y$ makes every left and right translation bijective. Comparing $C_z(x)$ and $A_z(B^{-2}x)$ and cancelling $L_z$ gives the squaring identity. Fix $y$ and choose $b$ with $b*y=y$. Then $L_{\theta b}$ and $L_b$ coincide at $y$, so $\theta b=b$ by right cancellation. Hence $L_b^2=L_b$ and $L_b$ is the identity. All such $b$ coincide. Calling the common value $0$ gives $B0=y*y=0$ and $Bx=x*0$. A multiplication triple $x*y=z$ rotates to $y*z=Bx$, then to $z*Bx=By$ and finally to $Bx*By=Bz$. Thus $B$ preserves multiplication. If $\theta x=x$, then $L_x^2=L_x$ forces $L_x=L_0$, and consequently $x=0$.

Le Floch publicly identified the finite Latin structure, constant square, and the automorphisms $B,B^{-1}$. His separate searches reported no nontrivial model through order 50. The argument here does not require either his numerical searches or the power-period bounds that Smith attributes to Kinyon. The construction of the associated alternative loop is available in Lean. [Le Floch, 9 November 2025](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972) · [Smith, section 5](https://rangevoting.org/WarrenSmithPages/homepage/ipalt.pdf) · [Lean proof](../MathMiner/Problems/SAIR0034Finite.lean)

Let $d$ be the smallest length of a $B$-cycle outside $0$. Take the subset fixed by $B^d$. This is a nontrivial submagma containing $0$. Its translations preserve this finite subset and are injective, so they are onto it. Each of its nonzero elements has $B$-period dividing $d$, hence exactly $d$ by minimality. In the remainder, $n$ is the size of this reduced model. An order lower bound for it applies also to the original model.

## Two orbits through zero

Choose $x\ne0$, put $t=L_x$, $u=L_{Bx}=BtB^{-1}$, and let

$$v_i=t^i(0),\qquad w_i=u^i(0).$$

Both lists have the same least period $m>1$. In fact $x=v_{-1}$ and $Bx=v_1=w_{-1}$. Since $\theta$ is an automorphism, $t$ is conjugate to $t^2$, hence $t$ and $m$ have odd order and indices may be divided by 2 modulo $m$. In these coordinates,

$$\theta v_i=v_{2i},\quad \theta w_i=w_{2i},\quad Bv_i=w_i,\quad Bw_i=v_{i/2}.$$

Let $D=\langle 2\rangle\subseteq(\mathbb Z/m\mathbb Z)^\times$. Doubling $w_{-1}=v_1$ gives $w_{-k}=v_k$ for all $k\in D$. Applying $B$ also gives $w_k=v_{-k/2}$. If $-1\in D$, taking $k=-1$ in the first equality and $k=1$ in the second yields $v_{-1}=v_{-1/2}$, impossible. If $d$ were odd, $Bx=\theta^j x$ for some $j\ge0$ and $u=t^{2^j}$. The equality $w_{-1}=v_1$ would then give $2^j=-1\pmod m$. It follows that $d=2e$ and that $\theta$ has exact period $e$ on every nonzero element.

For any divisor $a>1$ of $m$, $v_{m/a}\ne0$ and has $\theta$-period $\operatorname{ord}_a(2)$. Therefore $\operatorname{ord}_a(2)=e$. If $e$ were even, $2^{e/2}$ would have order two modulo each odd prime power exactly dividing $m$. The only such element modulo an odd prime power is $-1$, by applying coprimality at that prime to $(z-1)(z+1)$. The Chinese remainder theorem would put $-1$ in $D$. Hence $e$ is odd. Also $e>1$ since only $0$ is fixed by $\theta$.

For actual positive integer powers $k,l$ of two, $L_{v_k}=u^k$ and $L_{v_{-l}}=t^l$ by the squaring identity. In $y*(a*y)=Ba$, choose $y=v_k$ and $a=v_{-l}$. This gives $u^k v_{k+l}=v_l=w_{-l}$. Undoing $u^k$ and then applying $B$ gives

$$w_{-(k+l)}=v_{k+l},\qquad w_{k+l}=v_{-(k+l)/2}.$$

Consequently the sumset $D+D$ is disjoint from $-(D+D)$. An intersection at $s\ne0$ forces $v_{-s}=v_{-s/2}$, and $0\in D+D$ would give $-1\in D$.

## Two hand-checkable exclusions

Write $P(s)$ for $v_s=w_{-s}$. If $P(s)$ and $P(-s)$ both hold, applying $B$ to $P(s)$ gives $w_s=v_{-s/2}$, whereas $P(-s)$ gives $w_s=v_{-s}$. Hence $s=0$ modulo $m$.

For any index $a$ and positive power of two $k$, rotating $v_{-k}*v_a=v_{a+k}$ gives

$$L_{v_a}(v_{a+k})=v_k,\qquad L_{v_a}(v_k)=w_{a-k}.$$

The second formula follows by rotating the corresponding product with starting index $a-k$ twice. Also $L_{v_{2a}}=L_{v_a}^2$. The first formula with $a$ replaced by $2a$ and cancellation of $L_{v_a}$ give

$$L_{v_a}(v_{2a+k})=v_{a+k}.$$

For another positive power of two $l$, applying the first two formulas in succession gives $L_{v_{2b}}(v_{b+l})=w_{b-l}$. The integer 3 is invertible modulo $m$, since $3\mid m$ would imply $e=\operatorname{ord}_3(2)=2$, contradicting oddness. Set $3b=l-k$ and $a=2b$. Now $2a+k=b+l$, so the two evaluations of the identical multiplication give $P((2l+k)/3)$. Since $2D=D$,

$$ (D+D)/3\subseteq\{s:P(s)\}. $$

For $m=31$, $P(5)$ follows from $5=1+4$, and $P(26)$ follows from $3\cdot26=8+8\pmod {31}$. But $26=-5\pmod {31}$.

For $m=127$, we have $e=7$ and $2^e-1=m$. Put $F_a=L_{v_a}^{-1}$. For positive powers of two $i,k$, iteration of the squaring identity and the two rotation formulas give

$$ F_a^i(v_k)=v_{k+ai},\qquad F_a^{-i}(v_k)=w_{ai-k}.$$

Moreover $F_a^m=1$, since $L_{v_a}^{2^e}=L_{v_a}$. Choose $a=2^r-1$ with $r=2$ or $3$. Starting at $k=1$ and applying $F_a^k(v_k)=v_{2^rk}$ successively visits every dyadic index, as $r$ is coprime to 7. The exponent accumulated upon reaching $k$ is $(k-1)/a$ modulo 127 by the finite geometric sum. In particular $v_k=F_a^{(k-1)/a}(v_1)$. If $s=k+ai=l-aj$ for dyadic $k,i,l,j$, the positive and negative expressions above have the identical exponent $(s-1)/a$ on $v_1$ and yield $v_s=w_{-s}$. Two explicit congruences modulo 127 now finish the argument.

| $a$ | $s$ | $k+ai$ | $l-aj$ |
| ---: | ---: | --- | --- |
| 7 | 23 | $16+7\cdot1$ | $8-7\cdot16$ |
| 3 | 104 | $8+3\cdot32$ | $1-3\cdot8$ |

Thus $P(23)$ and $P(104)$ hold despite $104=-23$. This proves the two exclusions used for the lower bound 5,083 without relying on an automated theorem prover.

## Number of inverse cycles

Write $s=(n-1)/d$. A theorem of Artzy gives $d\mid 2s$ for a weak-inverse loop consisting of its identity and $s$ inverse cycles of common length $d$. The following direct counting proof proves the required special case in the original magma. [Artzy, *Inverse-cycles in weak-inverse loops*, Proceedings of the AMS 68 (1978), 132–134](https://doi.org/10.1090/S0002-9939-1978-0463340-4)

Choose a phase $f$ on each nonzero $B$-cycle, with $f(Bx)=f(x)+1$ in $\mathbb Z/d\mathbb Z$. Let $T$ be the set of nonzero triples $(x,y,z)$ satisfying $x*y=z$. Each ordered pair $x,y\ne0$ with $x\ne y$ occurs exactly once because $x*x=0$ and rows are injective. Let $U$ be the orbits of the diagonal $B$-action on $T$. The rotation sending $(x,y,z)$ to $(y,z,Bx)$ permutes $U$. It is invertible since its cube is the diagonal action of $B$. The phase difference $g=f(y)-f(x)$ is defined on $U$. Its sum along three successive rotations is $1$. Summing over $U$ gives $|U|=3\sum_Ug\pmod d$. There is also an involution of $U$ induced by exchanging the two inputs and replacing the product by $y*x$. This changes $g$ to $-g$, giving $2\sum_Ug=0\pmod d$. Thus $d\mid 2|U|$. Since $|U|=(n-1)(n-2)/d=s(sd-1)$, we have $d\mid 2s$. In particular

$$ n\equiv1\pmod {2e^2}. $$

## The other cycles of a left translation

Every $t$-cycle has odd length $l>1$. A fixed point would make $L_x$ and $L_0$ coincide at a point. Also $t^{2^e}=t$, so $l\mid 2^e-1$. If $2^j\equiv1\pmod l$, then $t^{2^j}=L_{\theta^jx}$ and $t$ agree at a point. Right cancellation gives $\theta^jx=x$, hence $e\mid j$. This proves $\operatorname{ord}_l(2)=e$.

Conjugation by $\theta$ sends $t$ to $t^2$. Since $t$ has odd order, $\theta$ permutes its cycles. Other than the cycle containing zero, such cycles occur in families of $h$ cycles permuted transitively by $\theta$, where $h\mid e$. Select one of the cycles, choose a point in it, and label this cycle by $j\in\mathbb Z/l\mathbb Z$ using powers of $t$. On this cycle $\theta^h$ acts as

$$ F(j)=a j+c,\qquad a=2^h. $$

Every point has exact $F$-period $r=e/h$. Write $S_k=(a^k-1)/(a-1)$. Then $F^k(j)=a^kj+cS_k$. The condition $F^r=1$ requires $l\mid cS_r$ since $a^r=2^e\equiv1\pmod l$. The admissible shifts $c$ are exactly the multiples of $c_0=l/\gcd(l,S_r)$. For each proper divisor $k$ of $r$, the absence of fixed points for $F^k$ requires $\gcd(a^k-1,l)\nmid cS_k$. If some admissible shift works for all $k$, then $c_0$ does, because it divides every admissible shift. This supplies a single explicit test per triple $(e,l,h)$. Each allowable family contributes $hl$ points to $n-m$.

## Enumeration and limits

The script takes every odd $e\ge3$ up to $\sqrt{(N-1)/2}$, as required by the congruence for $n\le N$. It groups potential $l\le N$ by the multiplicative order of 2 and tests the stronger divisor and sumset restrictions for the distinguished $m$. For each $e$ it enumerates all nonnegative sums of the allowed family sizes up to $N$. The method stores the attainable sums in a bitset. For one family size $b$, updates with shifts $b,2b,4b,\ldots$ allow every multiplicity by binary expansion. The multiplicative-order sieve uses the Chinese remainder theorem for coprime factors. When adding one copy of $p$ to a modulus already divisible by $p$, the order either stays the same or is multiplied by $p$, as follows from the binomial theorem.

At $n=5,083$, $2^{11}-1=23\cdot89$. The distinguished length $m=2,047$ leaves $3,036=12(11\cdot23)$ points. At $n=193,615$, $2^{23}-1=47\cdot178,481$. The distinguished length $178,481$ leaves $15,134=14(23\cdot47)$ points. These parameters pass the displayed filters. The number 193,615 marks the limit of this independent partial argument. The [full proof](PROOF.md) also rules out this order.
