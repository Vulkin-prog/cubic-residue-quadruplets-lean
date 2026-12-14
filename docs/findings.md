# Mathematical changes and proof boundaries

The numbered claims are those of [Zenodo 23340847](https://doi.org/10.5281/zenodo.23340847). See [locations](concordance.md) and [edition hashes](source.json). The following arguments are proposed for a future revision. The Lean work found no counterexample to the numbered formulas. No priority claim is intended for the proofs below.

## A finite-field argument for the four-position sum

The [proof](../CubicQuadruplets/Chebyshev.lean) works in any finite field of odd characteristic with a nontrivial cubic character $\chi$ extended by zero. Write $L$ for the quadratic character, $P(u)=u^3-3u$ and $q(x)=x+x^{-1}$, with $q(0)=0$. For every complex function $f$ on the field,

$$
\sum_u f(P(u))=\sum_t f(t)+\sum_x\chi(x)f(q(x)).
$$

This form of the identity removes the need to construct an isogeny or compute a Frobenius action. Here are the counting steps.

1. A primitive cube root makes $-3$ a nonzero square. The identity
   $P(u)^2-4=(u^2-4)(u^2-1)^2$ preserves the locus where $u^2-4$ is nonsquare. The factor $u^2-1$ cannot vanish there. If $P(u)=P(v)$ with $u\ne v$, then $(u+2v)^2=-3(u^2-4)$. Thus $P$ permutes that locus. Since it fixes $2$ and $-2$, it preserves the weight $1-L(u^2-4)$.
2. On nonzero arguments $q$ has fibre size $1+L(t^2-4)$. Also $P(q(x))=q(x^3)$. The extra term at $x=0$ cancels between the two sides. The cubic fibre has size $1+\chi(x)+\chi(x)^2$. Inversion identifies the sums with $\chi$ and $\chi^2$. Adding the two weighted identities and dividing by two proves the formula.
3. Put $f(t)=L((t+2)(t+A))$ with $A\ne2$. The loss in removing the square from $P(u)+2=(u-1)^2(u+2)$ is $L(3)L(A-2)$ at $u=1$. The loss from $q(x)+2=(x+1)^2/x$ at $x=-1$ is $L(-1)L(A-2)$. They cancel since $L(3)=L(-1)$. The untwisted quadratic sum equals $-1$.
4. The resulting mixed sum is $1+\sum_u L((u+2)(P(u)+A))$. Under $x=3+(A-2)/(u+2)$ the omitted value $x=3$ contributes exactly $1$. Thus the sum equals $-t_A$ by [direct counting on the short model](../CubicQuadruplets/Mixed.lean). Replacing $x$ by $-x$ in the mixed sum gives $t_A=t_{-A}$ for $A\ne\pm2$.

The [quadratic pencil](../CubicQuadruplets/Parameters.lean) separately counts the point at infinity at pencil value one. It gives the initial $1$ in Corollary 2.1. The proof checks that the pencil parameters avoid the exceptional values whenever all four positions are distinct.

## Counting the CM traces by ordinates

For $b\ne0$, count $x^3=y^2+27b^2$ by $y$. Take $\delta^2=-27b^2$ and put $y=2\delta u-\delta$. Then

$$
y^2+27b^2=3^3(2b)^2u(1-u).
$$

The cubic fibre count immediately yields the [Jacobi sum with phase](../CubicQuadruplets/CM.lean) $\overline{\chi(2b)}$. This gives a common proof for $b=1,3,9$, without a separate comparison with a Fermat curve. The Lean definition of the trace counts one point at infinity even when the argument is presented by an affine equation.

The exact count starts at ordinary integers $1,\ldots,p-4$. The character expansion has 27 terms. The four forbidden starts $0,-1,-2,-3$ enter [separately](../CubicQuadruplets/Boundary.lean). The combined correction is

$$
26+18[\chi(2)=1]+18[\chi(2)=\chi(3)=1].
$$

[Orientation independence](../CubicQuadruplets/Conditional.lean) follows from the kernel of the cubic character. Existence is proved for every prime with $3\mid p-1$. The proof of Theorem 1.1 uses no prime-limit assumption.
## Prime moments and the missing analytic input

[Model](../CubicQuadruplets/Model.lean) fixes the population to primes $p>3$, $3\mid p-1$, in $[X,2X)$ for real $X$. The atom indexed by a Boolean has the chosen character or its conjugate, so each rational prime enters the input twice. The output averages use each prime once. The $0$ stratum is defined by the existence of a cube root of three.

[PrimeLaw](../CubicQuadruplets/PrimeLaw.lean) proves both relative frequencies and all moments in Theorem 1.2 **under** `PrimeTwists`. The latter requires the twisted averages of Lemma 6.1 on these paired observations, with $\gamma=-J(\chi,\chi)\overline{\chi(2)}/\sqrt p$, $\eta=\chi(3)$ and the three specified normalized traces. It includes every $|h|+i+j+k\le4$ and $0\le u<3$. The choice of orientation is arbitrary. [Weighted](../CubicQuadruplets/Weighted.lean) proves that there are 315 tuples and gives the degree and equal-rank split. [Unweight](../CubicQuadruplets/Unweight.lean) derives unweighted averages from uniformly bounded log-weighted inputs using the oscillation of the logarithm on the dyadic interval.

The recurrence in [Walk](../CubicQuadruplets/Walk.lean) shifts the angular exponent by one in either direction. A symmetric-power index at zero can move only up. Multiplication by the class projectors then gives masses $1/3,2/3$. The conditional second and fourth moments are $(44,4224)$ and $(17,738)$, and the unconditioned moments are $(26,1900)$. Both odd moments vanish. Existence of the cubic character family and positivity of limiting denominators are accounted for. The mean is complex-valued to keep the twist calculation in one field. The prime observables are real.

A further simplification removes any separate pointwise Hasse bound from the change of centering. If $|a-b|\le\varepsilon\le1$ and $0\le r\le4$, then

$$
|a^r-b^r|\le64\varepsilon(1+|b|^4).
$$

Apply this with the known fourth moment of the corrected observable and $\varepsilon=62/\sqrt X$. [FourthBound](../CubicQuadruplets/FourthBound.lean) gives convergence of the error for both strata and the full population.

**Remaining work.** Lemma 6.1 itself concerns all good prime ideals. The formal hypotheses begin after specialization to degree one. The proof still needs the CM Hecke character and its comparison with the Jacobi angle, local Euler factors, the requisite automorphy, cuspidality and pole exclusions for the listed products, the corresponding prime number theorems, and control of higher powers and the omitted places. The discriminants and nine small traces used in the arithmetic tests are checked in Lean. They do not prove the representation-theoretic assertions. A search of pinned Mathlib and public Lean repository descriptions for automorphy, Rankin–Selberg, Sato–Tate and the prime ideal theorem yielded no verified implementation of this chain usable here. Formalizing the missing analytic theory from its foundations would require much more than a few days. A narrower route is to prove the 315 weighted limits directly with the population in `WeightedInput` and apply `prime_twists_of_weighted`.

## Independent finite calculations

* [Small-field tests](small.json) check the transport fibres and mixed sums for 45 primes, 10,545 fibres and 10,455 nonsingular parameters.
* [Exact replay](replay.json) recomputes 1,242 traces and all 207 short counts, verifies the 18 large four-window certificates and 2,625 further orders in the three longer-window packets, including weights, missing residues and rational contributions. Its `direct` flags concern the Python run alone.
* [Direct scan](direct.csv) counts windows independently of all elliptic data. Powers of a generator visit every pair $\{x,-x\}$ once, checked by repeated-write detection and the terminal value. The exponent modulo three labels the pair. For $p=2m+1$ reflection pairs the two halves. Only starts $m-2,m-1,m$ need separate treatment. The [Lean proof](../CubicQuadruplets/Scan.lean) covers this decomposition and the exponent rule. The C++ execution takes about 172 seconds here.

| Prime | Windows wholly in the first half | Central successes | All windows |
|---:|---:|---:|---:|
| 1,000,033 | 18,438 | 0 | 36,876 |
| 4,294,967,197 | 79,536,352 | 0 | 159,072,704 |
| 4,294,967,311 | 79,536,292 | 0 | 159,072,584 |

These two longer direct counts supplement the paper’s certificates on opposite sides of $2^{32}$. The executions, the Hasse interval for the specific large curves and the full longer-window argument remain external. [Certificates](../CubicQuadruplets/Certificates.lean) proves the abstract order criterion once an interval and prime-divisor tests are supplied.

The source manuscript is held pending the missing analytic proofs. This log is a proof audit and a record of possible changes. A full bibliography update and final counter-review belong to a future complete revision.
