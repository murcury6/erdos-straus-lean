# Which multiples of a prime can come first?

**Jordyn Wood** · Research project · 17 December 2026

**Erdős–Straus · M14 · 17 December 2026**

For a prime $p$, call $j\ge1$ successful when some positive integers $y,z$ satisfy

$$
\frac4p=\frac1{pj}+\frac1y+\frac1z.
$$

Let $\mu(p)$ be the least such $j$ if a solution exists. The question here is how much freedom that minimum has, even among primes that survive the usual congruence tests.

## A theorem verified in Lean

Choose any modulus $W\ge1$, residue $A$, cutoff $B$ and integer $L\ge1$. There is a single $j>B$ with $j\equiv A\pmod W$ such that in **each** of the six classes

$$
p\equiv 1,121,169,289,361,529\pmod {840}
$$

there are arbitrarily large primes for which $j$ is the **only** success in $1\le i\le Lj$.

The order of choices matters. First choose what the minimum should look like. The proof then produces a common value $j$. Only after that do we choose the prime class. The primes can differ between classes. The [general theorem](../lean/ErdosStraus/PrimeMultiplierSquareSupport.lean) produces reduced arithmetic progressions in every unit square class modulo any fixed positive integer. The [six-class theorem](../lean/ErdosStraus/PrimeMultiplierSixClasses.lean) specializes it and explicitly certifies the solutions.

### What it rules out

Suppose a search uses a table indexed by $p\bmod840$ and $i\bmod W$ to decide which multipliers to try. If it skips even one entry in the six rows, it cannot guarantee finding a witness within $L\mu(p)$ for every solvable prime. Apply the theorem with the skipped column and choose the skipped row. The search rejects the only witness in that interval. This is the forward implication of **joint_filter_iff**. The converse holds by trying the minimum itself.

The result allows any fixed factor $L$, however large, and arbitrary finite exceptions at the start of the prime or multiplier range. A search can still use information beyond those two residues. The result gives no lower bound on the runtime of general algorithms.

Even allowing every gap $4i-1=sq$ with $q$ prime and $s$ below an arbitrary fixed bound has the same limitation. [The cofactor theorem](../lean/ErdosStraus/PrimeMultiplierBarrier.lean) forces the only successful gap to have a divisor too large for $s$ and too small to contain $q$.

### A small example

At $p=3361\equiv1\bmod840$ the first success is $j=25$.

$$
\frac4{3361}=\frac1{84025}+\frac1{850}+\frac1{571370}.
$$

Here $4j-1=99=9\cdot11$. The next successful multiplier is $170$, since $571370=170\cdot3361$. Both successes come from the same three denominators. The [independent checker](../computations/check-isolated-multipliers.py) exhausts the possible smaller trailing denominator at each $i$ through 170, so the assertion includes the failures between hits.

## Why shared prime factors matter

For $g=4i-1<p$ the [divisor test](../lean/ErdosStraus/PrimeMultiplierFrontier.lean) asks for $d\mid i^2$ with $g\mid pi+d$. An earlier construction made the target gap prime. That cannot produce large minima in the class $j\equiv1\bmod3$, for example, because then $3\mid4j-1$.

Take $4j-1=rq$ with a large prime $q$. For each requested input class, choose $C\mid j$ and arrange $rq\mid p+C$. This gives the witness $d=Cj$. The actual denominators are

$$
pj,\qquad j(p+C)/(rq),\qquad pj(p+C)/(Crq).
$$

The proof sets $p$ to be a unit square modulo every competing gap coprime to $q$. The [Jacobi symbol obstruction](../lean/ErdosStraus/PrimeMultiplierSquare.lean) excludes all those gaps. This leaves competing gaps $4i-1=sq$ that share the prime $q$ with the target. A construction using incompatible prescriptions modulo $q$ would fail at this step.

The [rigidity lemma](../lean/ErdosStraus/PrimeMultiplierRigidity.lean) shows that if $q>4C^2s^2$ and $4\nmid C$, the only possible divisor is $d=Ci$. Consequently $C\mid i$. From $4i=sq+1$ and $4j=rq+1$ we obtain $s\equiv r\pmod C$. The construction keeps both indices between $1$ and $C-1$, forcing $s=r$ and $i=j$. The [progression proof](../lean/ErdosStraus/PrimeMultiplierSquareSupport.lean) chooses $q$ large enough for the whole interval and every required class.

The size condition does real work. At $p=3069361$, $q=283$, $C=57$ and $s=5$ the smaller multiplier $i=354$ admits $d=3481$, although $57\nmid354$. This example tests the local inference without the bound.

The [exceptional case](../lean/ErdosStraus/PrimeMultiplierCollision.lean) has additional structure. If the bound is weakened to $q>2Cs$, every competing divisor outside the forced form gives positive integers $a,\Delta$ satisfying $\Delta(aq+C)=(Cs-a)^2$. For fixed $C,s,a,\Delta$ this pins down $q$. The [second checker](../computations/check-isolation-exceptions.py) exercises both ways these exceptions can occur. The written counting argument uses this restriction to discard a small fraction of choices.

## How much is formalized?

| Result | Scope | Evidence |
| --- | --- | --- |
| Prescribed minimum in all six prime classes | Any fixed isolation factor and multiplier progression | [Lean](../lean/ErdosStraus/PrimeMultiplierSixClasses.lean) |
| Simultaneous minima for numerators 4 through $K$ | In $p\equiv1\bmod M$, the common product divided by $\operatorname{lcm}(4,\ldots,K)$ has arbitrarily large positive probability masses in every residue class | [Lean](../lean/ErdosStraus/PrimeMultiplierResidues.lean) |
| Lower bound for distinct minima in $(X/2,X]$ | At least a constant times $X/\sqrt{\log X}$ by a shorter sieve argument | [Written proof](../structure/isolated-multiplier-count.md) |
| Positive lower density among multiplier values | At least a constant times $X$ by controlling quadratic characters of small divisors | [Written proof](../structure/isolated-multiplier-density.md) |
| Intermediate isolation bound | The same order of count with no other success through $j\lfloor j^\lambda\rfloor$ for each fixed $0<\lambda<1/2$ | [Written extension](../structure/isolated-multiplier-exponent.md) |
| Isolation through any fixed power | For each fixed $P>1$, at least a constant times $X$ distinct minima $j$ in $(X/2,X]$ have no other successes through $X^P$, separately in all six classes. The choice of prime progression can depend on $P$. | [Written argument](../structure/isolated-multiplier-polynomial.md) |

The four written results await independent review and formalization of the analytic estimates. The estimates count **distinct possible minima**. The first prime realizing a given minimum may be extremely large. No publication priority is claimed. The [earlier project note](../structure/erdos-straus-least-multiplier-2026-11-21.txt) and [Dahan's Type II criterion](https://arxiv.org/html/2608.24035v2#S3.Thm9) provide background on fixed multipliers.

### How to check the strongest written claim

Read [the arithmetic construction](../structure/isolated-multiplier-count.md) §§1–2, then [the density proof](../structure/isolated-multiplier-density.md) §§2–8, then [the polynomial isolation proof](../structure/isolated-multiplier-polynomial.md). The intermediate isolation bound uses a separate method and can be read independently of the last proof. The last proof averages over finitely many residue classes, then uses Dirichlet's theorem to obtain primes in a selected class. The [finite check](../structure/check-isolation-lifts.py) covers 1,200 local moduli, including repeated powers of the large prime. It cannot test an asymptotic lower bound.

## What remains for Erdős–Straus

The [residual proof](../lean/ErdosStraus/PrimeMultiplierResidual.lean) puts every least successful multiplier in the six classes in one of two ranges.

* The lower range satisfies $6j\le p+3$. If $14j>p+7$, a solution must use $x=(p+3)/4$ and obey $(2x-3j)^2\ge44(3j-x)$. The constant improves to $116$ when $p\equiv1\bmod840$. Both constants are attained for ordered pairs at that first denominator. The sharpness examples need not minimize $j$ globally.
* The upper range satisfies $4j\ge3p+1$ and $p\mid4j-1$. The divisor condition is then $(4j-1)/p\mid j+d$ for some $d\mid j^2$.

The [remaining universal statement](../lean/ErdosStraus/PrimeMultiplierBarrier.lean) asks whether every prime in those six classes that misses the entire lower range has an upper-range witness. The isolated families prove existence for selected primes. They do not settle that last implication.

[Module checklist](module-tracker.md) · [Open research](research-frontiers.md) · [Build instructions](modules.md)
