# Proof of the refutation

YanbiaoLab’s September 2026 theorems already imply the refutation. The calculation below gives an explicit failing triple for the SAIR equation. [September 11 E13102 certificate](https://github.com/YanbiaoLab/Order5-Austin-Law-Proofs/blob/efb6a8a61a1047acc41f1b6ce971e0e78ab6e171/proofs/Equation13102/InfiniteModel.lean#L63-L72) · [September 15 E12294 theorem](https://github.com/YanbiaoLab/Order5-Austin-Law-Proofs/blob/97b01ff46084d6b8960e017d1ddbb74e5f54d312/proofs/Equation12294/AllModelsTrivial.lean#L258-L266)

On the rational numbers use Bruno Le Floch’s operation

$$
x\diamond t=
\begin{cases}
(t-x)/2 & 0\le t\le x,\\
t-x/2 & t\le 0\le x,\\
t-x & \text{otherwise}.
\end{cases}
$$

The formulas agree on their shared boundaries. Write $L_x(t)=x\diamond t$ and let $B(x)=-x$ for $x\le0$ and $B(x)=-x/2$ for $x\ge0$. The following two calculations verify E13102. [Le Floch’s model and identities](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972)

1. **One application of $L_x$.** For every $t$, $t\diamond L_x(t)=B(x)$. When $x\le0$, the inner value is $t-x\ge t$, so applying $L_t$ gives $-x$. When $x>0$, the inner values on $t\le0$, $0\le t\le x$, and $t\ge x$ are respectively $t-x/2$, $(t-x)/2$, and $t-x$. Substituting each into $L_t$ gives $-x/2$.
2. **Two applications of $L_x$.** For every $t$, $L_x(L_x(t))=L_{2x}(t)$. For $x\le0$, $L_x$ subtracts $x$. For $x>0$, let $h(t)=2t$ for $t<0$ and $h(t)=t$ for $t\ge0$. In each of the three regions above, $h(L_x(t))=h(t)-x$. Applying this identity twice gives $h(L_x(L_x(t)))=h(t)-2x=h(L_{2x}(t))$. The function $h$ is injective.

The inner part of E13102 now reduces to $z\diamond L_x(L_x(z))=z\diamond L_{2x}(z)=B(2x)$. The full right side is $y\diamond L_{B(2x)}(y)=B(B(2x))=x$, by the two formulas for $B$.

For E12294 take $(x,y,z)=(0,0,1)$. We have $0\diamond0=0$, and successive products with right input zero give $1\diamond0=-1/2$, $(-1/2)\diamond0=1/2$, and $(1/2)\diamond0=-1/4$. The outer product is $0\diamond(-1/4)=-1/4$. The left side is zero. [Lean theorem `solution`](MathMiner/Problems/SAIR0034.lean)

## Left division in a finite model

Now let $\diamond$ be any operation on a nonempty finite set satisfying E13102. Le Floch observed that the translations are bijective, all diagonal entries are equal, and two associated maps are inverse automorphisms. We recall how the permutation identities lead to the loop construction. [Le Floch’s observations](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972) · [Lean theorem `finiteModel_loop`](MathMiner/Problems/SAIR0034Finite.lean)

Put $A_y(x)=y\diamond(x\diamond y)$ and $C_z(x)=z\diamond L_x^2(z)$, where $L_x^2$ denotes composition. E13102 says $A_y C_z=\mathrm{id}$ for all $y,z$. Finiteness makes both maps bijections. Fixing $z$ shows that all $A_y$ are the same permutation $B$, so all $C_z$ equal $B^{-1}$. Since $A_y$ is the composition of the right translation by $y$ followed by $L_y$, both translations are bijective. Write $D=B^{-2}$. Then $L_z(L_x^2(z))=C_z(x)=B^{-1}(x)$, while $L_z(L_{D(x)}(z))=A_z(D(x))=B^{-1}(x)$. Cancelling $L_z$ gives the second identity below.

$$
y\diamond(x\diamond y)=B(x),\qquad L_x^2=L_{D(x)}.
$$

Fix $k$ and choose $e$ with $e\diamond k=k$. The second identity at $k$ gives $D(e)\diamond k=e\diamond k$, so $D(e)=e$. Then $L_e^2=L_e$ implies $L_e=\mathrm{id}$. The first identity gives $B(e)=e$ and $x\diamond x=e$ for every $x$.

Define $x\circ y=L_x^{-1}(y)$. Then $e\circ x=x$ and $x\circ e=x$. Left translations of $\circ$ are bijections by construction. For a fixed $y$, each equation $x\circ y=t$ has a unique solution $x$, since it is equivalent to $x\diamond t=y$. Thus $\circ$ is a loop.

Put $t=x\circ y$. From $t\diamond(x\diamond t)=B(x)$ we get $t\diamond y=B(x)$, hence $(x\circ y)\circ B(x)=y$. Inverting the translation identity $L_x^2=L_{D(x)}$ gives $x\circ(x\circ y)=D(x)\circ y$. Setting $y=e$ yields $x\circ x=D(x)$ and proves left alternativity.

For right alternativity, the same identity $(u\circ v)\circ B(u)=v$ with $u=B^{-1}(x)$ and $v=u\diamond y$ gives $y\circ x=L_{B^{-1}(x)}(y)$. Applying this twice yields
$(y\circ x)\circ x=L_{D(B^{-1}(x))}(y)=y\circ D(x)=y\circ(x\circ x)$.

Finally, suppose $x\circ y=y\circ x=e$. The identity $(x\circ y)\circ B(x)=y$ and its swapped version give $B(x)=y$ and $B(y)=x$. Hence $D(x)=x$ and $x\circ x=D(x)=x=x\circ e$. Left cancellation forces $x=e$. Every nonidentity element therefore lacks a two-sided inverse. The all-orders proof uses the additional identity $x\circ x=B^{-2}(x)$ to exclude every such nontrivial finite model. The general inverse question for alternative loops remains open. [Finite triviality of E13102](finite/PROOF.md) · [Smith’s manuscript, §4.2](https://rangevoting.org/WarrenSmithPages/homepage/ipalt.pdf#page=9) · [Ormes and Vojtěchovský, Problem 5.1](https://cs.du.edu/~petr/data/papers/powers_and_alternative_laws.pdf#page=11)
