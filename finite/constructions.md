# A finite model requires three pairwise noncommuting left translations

Let $L_x(y)=x\diamond y$. In every nonempty finite model of E13102 there is a common square $e$. For every $x\ne e$, the rows $L_x$ and $L_{x\diamond e}$ fail to commute, and a third row fails to commute with both. Thus a nontrivial finite model cannot have its rows covered by two commuting families. The kernel-checked statement allows an arbitrary finite nonempty carrier. [Lean theorem](../MathMiner/Problems/SAIR0034Noncommuting.lean)

## Proof

Write $B(x)=x\diamond e$. The finite loop reduction gives the following identities. Each row and $B$ is a permutation, $B(e)=e$, $L_e$ is the identity and $L_x(x)=e$. Furthermore,

$$
 L_y L_x(y)=Bx,\qquad B L_x=L_{Bx} B,\qquad L_{Bx}^2=L_{B^{-1}x}.
$$

The Lean proof derives these identities from the previously verified reduction. Products of permutations below mean composition, with the rightmost factor acting first. [Finite loop reduction](../MathMiner/Problems/SAIR0034Finite.lean)

Fix $x\ne e$, put $t=L_x$, $u=L_{Bx}$ and $v_i=t^i(e)$. Call an index $i\ge0$ good if $u^i(v_i)=e$. Both 0 and 1 are good, since $v_1=Bx$ and $u(Bx)=e$. Conjugation gives $B(v_i)=u^i(e)$ and $Bu^2=tB$.

Suppose $i$ is good and $L_{v_i}$ commutes with $t$. Then
$$
 t^i B(v_i)=t^i L_{v_i}(e)=L_{v_i}(v_i)=e.
$$
Using $Bu^{2i}=t^i B$, this gives $u^{2i}(v_i)=e$. Goodness gives $u^i(v_i)=e$, so $u^i(e)=e$. Injectivity of $u^i$ implies $v_i=e$. In particular $u$ fails to commute with $t$, by taking $i=1$ and observing that $Bx\ne e$.

Suppose $i$ is good and $L_{v_i}$ commutes with $u$. Since $L_{v_i}(v_{i+1})=Bx$, we have
$$
 L_{v_i}\bigl(u^{i+1}(v_{i+1})\bigr)
  =u^{i+1}(Bx)=u^i(e)=B(v_i)=L_{v_i}(e).
$$
Thus $i+1$ is good. If no row failed to commute with both $t$ and $u$, every good index would give a row commuting with $u$. Indeed, when $v_i=e$ its row is the identity, and otherwise the preceding paragraph rules out commutation with $t$. Induction would make every index good. Since $t$ is a permutation of a finite set and $t(x)=e$, there is an index $k$ with $v_k=x$. Goodness of $k$ would then force $x=e$, since $L_{v_k}=t$ commutes with itself. This contradiction proves the result.

## A separate obstruction for affine rows

Fix any finite abelian group $(M,+)$. Allow a different affine map in every row, so $L_x(y)=c_x+A_x(y)$ with no restriction on the dependence of the endomorphism $A_x$ or the element $c_x$ on $x$. If this operation satisfies E13102, then $M$ has one element. In particular, row-dependent semilinear maps on finite vector spaces are excluded, since each is additive before its translation. The Lean theorem uses the equivalent coordinate-free affine identity $L_x(a-b+c)=L_x(a)-L_x(b)+L_x(c)$. The 2024 discussion reported an exclusion for linear models with fixed coefficients. [Lean theorem `finiteModel_affine_rows_subsingleton`](../MathMiner/Problems/SAIR0034Noncommuting.lean) · [Earlier linear-model discussion](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html)

To see why, equip the finite model with the loop product $q(x,y)=L_x^{-1}(y)$ and unit $e$ from the finite loop reduction. The left rows of $q$ are affine as inverses of affine bijections. The crossed-inverse identity is $q(q(x,y),Bx)=y$, so the right row $q(-,Bx)$ equals $L_x$. Surjectivity of $B$ makes all right rows affine as well.

Form the associator $A(x,y,z)=q(q(x,y),z)-q(x,q(y,z))$ in the underlying abelian group. It is affine in each of the first two variables and vanishes if either equals $e$. Alternativity says $A(x,x,z)=A(z,x,x)=0$. Expanding the first equality at $x-e+y$ gives $A(x,y,z)+A(y,x,z)=0$. Taking $z=x$ gives $A(x,y,x)=0$, the flexible identity. Now $q(x,Bx)=e$; flexibility gives $q(x,q(Bx,x))=q(q(x,Bx),x)=x=q(x,e)$. Left cancellation yields $q(Bx,x)=e$. The finite loop reduction forces any element with such a two-sided inverse to equal $e$.

## Application to finite-field constructions

There are two charts in Le Floch's infinite rational model. Its nonpositive rows are translations $y\mapsto y-x$. Its positive rows are $y\mapsto T^{-1}(T(y)-x)$, where $T(y)=y$ for nonnegative $y$ and $T(y)=2y$ for negative $y$. Rows in each chart commute. The theorem rules out any nontrivial finite analogue consisting of translations of an abelian group and translations conjugated by a second chart. The chart permutations, group orders and assignments of rows to charts may be arbitrary. The full finite-model theorem follows from a separate argument using modular groups. [Proof for arbitrary finite models](PROOF.md) · [Le Floch's original operation](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Some.20results.20from.20order.205.html#554572972)

### Finite homomorphic images

Every finite homomorphic image of the rational model, or of any nonempty submagma, has exactly one element. This includes the dyadic rationals, since differences and division by two preserve dyadic denominators. Indeed, take three rows of a finite image and choose a representative for each row index. At least two representatives have the same sign, so their source rows commute. Their images also commute. Applying the homomorphism to the commuting identity at a preimage of an arbitrary target point gives commutation there. Thus no triple of target rows can satisfy the obstruction above. This corollary is kernel-checked in `rational_submagma_finite_image` in the same Lean module. In particular these magmas cannot be separated by homomorphisms to finite magmas. [Lean corollary](../MathMiner/Problems/SAIR0034Noncommuting.lean)

### Direct finite-field test

For a concrete experiment, take an odd prime $p\le127$ and a subset $P\subset\mathbb F_p^\times$ with $2P=P$ and $-P=\mathbb F_p^\times\setminus P$. Assign positive rows to $P$, and use $T(y)=y$ on $P$ and $T(y)=2y$ elsewhere. The script enumerates every such $P$ by pairing doubling orbits with their negatives and evaluates the original three-variable identity exactly. All 564 candidate tables failed. For $p=7$ and $P=\{1,2,4\}$, the inputs $(x,y,z)=(1,0,3)$ give left side 1 and right side 3. This finite search illustrates the independently proved obstruction. [Reproduction script](check_two_charts.py)

Run from the repository root.

```bash
lake env lean MathMiner/Problems/SAIR0034Noncommuting.lean
python3 finite/check_two_charts.py
```
