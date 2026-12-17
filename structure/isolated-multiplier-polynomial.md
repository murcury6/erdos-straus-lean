# Isolating a least multiplier through any fixed power

**Jordyn Wood** · Research project · 17 December 2026

**M14 · Written argument, 17 December 2026.** This proof uses the candidate count from the [positive lower density note](isolated-multiplier-density.md) and the arithmetic in the [first note](isolated-multiplier-count.md). It is independent of the intermediate [exception count](isolated-multiplier-exponent.md). Its density and averaging arguments have not been checked in Lean.

## Statement and scope

For a prime $p$, a positive integer $i$ is successful if

$$
\frac4p=\frac1{pi}+\frac1y+\frac1z
$$

for some positive integers $y,z$. Write $\mathcal B=\{1,121,169,289,361,529\}$ for the six unit square classes modulo $840$.

**Theorem.** Fix $W\ge1$, any residue $A\bmod W$, and any real $P>1$. For all sufficiently large $X$ there are $\gg_{W,A,P}X$ distinct integers

$$
X/2<j\le X,\qquad j\equiv A\pmod W
$$

with the following property. For every $b\in\mathcal B$ there is a reduced arithmetic progression contained in $b\bmod840$ such that every sufficiently large prime $p$ in it has exactly one successful multiplier $i$ through $X^P$. That multiplier is $j$, and the unordered pair completing $1/(pj)$ is unique.

In particular the attainable minima isolated through $j^P$ have positive lower density in every prescribed progression. The exponent is fixed before $X$ grows. The same $j$ works in all six classes. The progression for $p$ may depend on $P,X,j,b$ and may have an enormous modulus. This counts multiplier values and makes no claim about the fraction of prime inputs with large minima.

## 1. Keeping the coefficient below the range of rigidity

In the [density argument, §§2–8](isolated-multiplier-density.md) take

$$
\alpha=0.16,\qquad \beta=0.18,\qquad \delta=0.01.
$$

Keep its fixed constants $r_0,u_b,U,B,F,D$. In particular $r_0>0$ satisfies $r_0\equiv4A-1\bmod4W$, $u_b^2\equiv b\bmod840$, $\gcd(u_b,4Wr_0)=1$, $U=\prod_b u_b^2$, $B=840r_0$, $F=4WU$, and $D=BF$.

For clarity, the precise input is a count $\gg X$ of distinct triples $(h,c,q)$ with the following properties.

* $h\equiv1\bmod D$ and $r=r_0h\le X^\delta$.
* The prime $c$ lies in $(X^\alpha,X^\beta]$. The prime $q$ lies in $(2X/r,3X/r]$, with $q\equiv1\bmod4W$ and $rq\equiv-1\bmod Uc$.
* A squarefree $v_0\mid rq+1$ is coprime to $Dhc$, satisfies $v_0\le X^{2/m}$ for $m=\log\log X$, and has $-c v_0\equiv1\bmod B$ and $-c v_0$ a unit square modulo $h$.

The change in constants preserves that count. The harmonic sum in $h$ is of order $\log X$ because $\delta>0$ is fixed. The dyadic character estimates hold for all conductors up to $X^\delta$ as in §3 there. The moduli at the $c$ stage are $O(X^{0.01})$ at endpoints $t\ge X^{0.16}$. At the $q$ stage they are at most $F X^{0.18+13/m}$ at endpoints $t\ge2X^{0.99}$. Both are below $t^{2/5}$ for large $X$, so the same [Bombieri–Vinogradov bound](https://websites.umich.edu/hlm/math775/ch20.pdf#page=9) and the same Bonferroni error estimates apply. The prime reciprocal interval still contributes a positive constant $\log(\beta/\alpha)$. The count itself uses no restriction on the isolation interval.

Fix one such triple and a class $b$. Define

$$
j=(rq+1)/4,\qquad C=c v_0 u_b^2,\qquad S_0=X^{0.26}.
$$

Then $X/2<j\le X$, $j\equiv A\bmod W$, $C$ is odd and $C\mid j$. Also $-C$ is a unit square modulo $H=840r=Bh$ and is $b\bmod840$. Uniformly,

$$
r\le X^{0.01},\qquad
X^{0.16}< C\le X^{0.18+o(1)},\qquad
q>2X^{0.99},\qquad 4C^2S_0^2\le X^{0.88+o(1)}<q. \tag{1}
$$

In particular $r<C<q$ and $q\nmid H$. The notation $X^{o(1)}$ below is uniform in the triples and the six classes, with fixed $W,A,P$.

## 2. A finite distribution of arithmetic progressions

Put $N=\lceil4X^P\rceil$. Let $E$ be the least common multiple of $H$ and all positive integers up to $N$ coprime to $q$. Let $q^e$ be the largest power of $q$ at most $N$. We have $e\ge1$. Choose a residue $p$ modulo $Eq^e$ by two independent uniform choices, then use the Chinese remainder theorem.

1. Modulo $E$ choose a unit square reducing to $-C\bmod H$.
2. Modulo $q^e$ choose a lift of $-C\bmod q$.

Every resulting class is reduced, satisfies $p\equiv b\bmod840$ and has $rq\mid p+C$. The first set is nonempty since every unit modulo $H$ lifts to a unit modulo $E$ by choosing unit residues at additional prime factors. Apply this to a square root of $-C$ and square the lift.

We need an upper bound on the probability of a specified residue modulo $sq$ for $sq\le N$ odd. Write $s=q^\nu s'$ with $q\nmid s'$. A prescribed residue modulo $q^{\nu+1}$ costs probability at most $q^{-\nu}$, including when $\nu>0$.

For $n\mid E$ let $G_n$ be the subgroup of unit squares modulo $n$. Reduction $G_E\to G_n$ is surjective by lifting units before squaring. The first random choice is a uniform coset of the kernel of $G_E\to G_H$. Its image in $G_{s'}$ is uniform on a coset of index at most $|G_H|\le H$, since the image of a subgroup under a surjection has index at most the original index. This argument allows $s'$ and $H$ to have arbitrary common factors. As $s'$ is odd, $|G_{s'}|=\varphi(s')/2^{\omega(s')}$ by the square-root count at each odd prime power. Thus for every residue $a$,

$$
\Pr(p\equiv a\bmod sq)
\le q^{-\nu}\frac{H\,2^{\omega(s')}}{\varphi(s')}
\le \frac{H\,4^{\omega(s')}}s
\le \frac{r X^{o(1)}}s. \tag{2}
$$

Here $\omega$ counts distinct prime factors and $s'/\varphi(s')\le2^{\omega(s')}$. For the last inequality, $4^{\omega(n)}\le\tau(n)^2$ and $\tau(n)\ll_\gamma n^\gamma$ for every fixed $\gamma>0$. This elementary estimate follows by using $a+1\le \ell^{a\gamma}$ at primes $\ell\ge2^{1/\gamma}$ and a finite constant at each smaller prime. All $s\le N$ are bounded by a fixed power of $X$.

The probability space concerns residue classes only. Once a class avoiding all competing tests has been found, Dirichlet's theorem gives infinitely many actual primes in that class. No distribution estimate for primes at moduli of size $Eq^e$ is required.

## 3. The fixed test and its rigid solutions

Consider any prime $p>N$ in a chosen class. For $1\le i\le X^P$ put $g=4i-1$. By the [fixed-multiplier criterion](../lean/ErdosStraus/PrimeMultiplierFrontier.lean),

$$
i\text{ succeeds}\quad\Longleftrightarrow\quad
\text{some }d\mid i^2\text{ has }g\mid pi+d. \tag{3}
$$

At $i=j$ the choice $d=Cj$ works for every class. If $q\nmid g$, the prime $p$ is a unit square modulo $g$. The Jacobi obstruction in §1 of the first note rules out (3). Indeed every prime dividing $i$ has Jacobi symbol $+1$ modulo $4i-1$, while $-pi$ has symbol $-1$.

It remains to consider $g=sq$. For a fixed $s$ there is at most one $i=(sq+1)/4$. Since $\gcd(i,sq)=1$, each possible $d$ prescribes just one residue for $p\bmod sq$. It must satisfy

$$
d\equiv Ci\bmod q. \tag{4}
$$

Call a divisor rigid when $d=Ci$. For $1\le s\le S_0$, (1) and [rigid_divisor](../lean/ErdosStraus/PrimeMultiplierRigidity.lean) force every divisor satisfying (4) to be rigid. In particular $s=r$ admits only $d=Cj$. The factorization in §1 of the first note then gives the unique completing pair.

For every $s$ in the full range, a rigid divisor requires $C\mid i$ and hence $C\mid s-r$, since $C\mid j$ and $\gcd(C,q)=1$. For $s\ne r$ we must have $s=r+tC$ with $t\ge1$ because $r<C$. By (2) the probability of any such success is at most

$$
r X^{o(1)}\sum_{1\le t\le N/C}\frac1{r+tC}
\ll \frac{r X^{o(1)}\log N}{C}=o(1). \tag{5}
$$

It remains to bound the number of potentially nonrigid divisors at $s>S_0$ before applying (2).

## 4. A count on each larger interval

Take $S_0\le S\le N$ and consider $S<s\le2S$ with $sq\le N$. Write

$$
d=t a^2,\qquad i^2/d=t b_1^2,\qquad i=t a b_1,
$$

where $\gcd(a,b_1)=1$. To see this, reduce $d/i=a/b_1$. We have $b_1\mid i$ and $a\mid i$ since $i^2/d$ is integral. Thus $ab_1\mid i$ and $t=i/(ab_1)$. We use $b_1$ for a positive integer unrelated to the prime class $b$. Since $q\nmid i$, all three factors are units modulo $q$. Conditions (3) and (4) imply

$$
4t a b_1\equiv1\bmod q,\qquad a\equiv C b_1\bmod q.
$$

If $a=C b_1$ as integers, the divisor is rigid. Thus a nonrigid divisor requires $a\ge q$ or $b_1\ge q/C$. Also $t a b_1=(sq+1)/4\le Sq$. Each triple $(t,a,b_1)$ determines both $s$ and $d$.

**Pair estimate.** For any unit $u\bmod q$ and $V\ge1$ the number of positive pairs $(t,n)$ satisfying

$$
V\le tn<2V,\qquad tn^2\equiv u\bmod q
$$

is

$$
\ll \sqrt V+\frac{V\log(2V)}q. \tag{6}
$$

For $t\le\sqrt{2V}$ each $t$ allows at most two residue classes for $n$ modulo the prime $q$. There are $O(1+V/(qt))$ integers in those classes up to $2V/t$. For larger $t$ we have $n<\sqrt{2V}$, and each $n$ permits at most one class of $t$ modulo $q$. Summing the two harmonic bounds proves (6). We may drop $\gcd(a,b_1)=1$ for an upper bound.

**Case $a\ge q$.** Then $t b_1\le S$ and $4C t b_1^2\equiv1\bmod q$. The integer $4C t b_1^2-1$ is a positive multiple of $q$, so $t b_1\ge \tfrac12\sqrt{q/C}$. On a dyadic interval $V\le t b_1<2V$, (6) applies with $u=(4C)^{-1}\bmod q$. For each pair, the residue $a\equiv C b_1\bmod q$ and bound $a\le Sq/V$ give $O(S/V)$ possible $a$, since $V\le S$. The total in this case is

$$
\ll\sum_{\substack{V\ \mathrm{dyadic}\\ \sqrt{q/C}/4\le V\le S}}
       \left(\frac S{\sqrt V}+\frac{S\log(2V)}q\right)
\ll S(C/q)^{1/4}+\frac{S\log^2(2S)}q. \tag{7}
$$

**Case $b_1\ge q/C$.** Now $ta\le SC$ and $4ta^2\equiv C\bmod q$. Since $C<q$ is odd, $4ta^2-C$ cannot be zero and is greater than $-q$. Hence it is at least $q$, and $ta\ge\sqrt q/2$. For $V\le ta<2V$, apply (6) with $u=C/4\bmod q$. Each pair permits $O(1+S/V)$ choices of $b_1$ from $b_1\equiv a/C\bmod q$ and $b_1\le Sq/V$. Here $V$ may exceed $S$, so retaining the term $1$ matters. The number in this case is

$$
\begin{aligned}
&\ll \sum_{\substack{V\ \mathrm{dyadic}\\ \sqrt q/4\le V\le SC}}
     \left(1+\frac S V\right)
     \left(\sqrt V+\frac{V\log(2V)}q\right)\\
&\ll \sqrt{SC}+\frac S{q^{1/4}}
       +\frac{SC\log^2(2SC)}q . \tag{8}
\end{aligned}
$$

To obtain (8), the sums of $\sqrt V$ and $S/\sqrt V$ are dominated by their largest terms at opposite endpoints. The remaining two terms are bounded using $\sum V\ll SC$ and at most $O(\log(2SC))$ intervals. These counts are upper bounds even if some triples contribute in both cases or give an $s$ outside the required interval.

## 5. Avoiding every competitor at once

For each candidate $(s,d)$ counted in (7) or (8), (2) bounds the probability of its prescribed residue by $rX^{o(1)}/S$. Their union thus has probability

$$
\ll rX^{o(1)}
     \left((C/q)^{1/4}+q^{-1/4}
                 +\sqrt{C/S}+C/q\right).
$$

We absorbed the logarithmic factors because $P$ is fixed. By (1) and $S\ge X^{0.26}$ the four terms inside parentheses are at most

$$
X^{-0.2025+o(1)},\quad X^{-0.2475},\quad
X^{-0.04+o(1)},\quad X^{-0.81+o(1)}
$$

respectively. Multiplication by $r\le X^{0.01}$ leaves a bound $X^{-0.03+o(1)}$ on each interval. The intervals with $S=2^n S_0$, $n\ge0$, $S\le N$ cover the remaining range and number $O_P(\log X)$. The total probability of a nonrigid success is $o(1)$.

Together with (5) this gives probability $1-o(1)$ of avoiding every competing multiplier. Only the union bound was needed, so shared prime factors between different gaps cause no independence issue. For each triple and each class $b$ there exists a reduced arithmetic progression of prime inputs with the claimed isolation and uniqueness. Indeed every sufficiently large prime in the selected class passes exactly the same tests through $X^P$.

Finally $4j-1=rq$ determines $q$ as its largest prime factor since $q>r$. This fixes $h$, and the prime $c>X^{0.16}$ divides $j\le X$, leaving at most six possible $c$. Dividing the triple count by six gives the stated positive proportion of distinct $j$.

The [local checker](check-isolation-lifts.py) enumerates unit roots and lifts at four small auxiliary moduli. It tests (4), the two factorizations and their size constraints, including the case $q\mid s$. This is a finite consistency check only.

The exponent $P$ is fixed in the divisor and logarithmic estimates. The proof provides no conclusion for arbitrary growing $P$, no density estimate in the prime input $p$, and no solution of the universal Erdős–Straus problem.

