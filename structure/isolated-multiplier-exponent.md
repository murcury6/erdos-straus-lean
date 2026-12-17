# A longer interval with a single successful multiplier

**Jordyn Wood** · Research project · 17 December 2026

[Results and proof status](../docs/isolated-minima.md) · [Later argument for any fixed power](isolated-multiplier-polynomial.md)

**M14 · Written extension, 17 December 2026.** This note uses the [positive lower density argument](isolated-multiplier-density.md) and the [arithmetic construction](isolated-multiplier-count.md). Its counting steps are mathematical arguments awaiting independent review and Lean formalization. The extension counts and discards possible failures of rigidity instead of requiring the pointwise bound on every prime.

## The result

Call $i\ge1$ successful for a prime $p$ when $4/p=1/(pi)+1/y+1/z$ for some positive integers $y,z$. Fix any modulus $W\ge1$, any class $A\bmod W$ and any $0<\lambda<1/2$. Let $L=\lfloor X^\lambda\rfloor$.

**Theorem.** For every sufficiently large $X$ there are $\gg_{W,A,\lambda} X$ distinct integers $X/2<j\le X$ with $j\equiv A\bmod W$ having the following property. For each of the six classes $b=1,121,169,289,361,529\bmod840$ there is a reduced prime progression inside that class on which every sufficiently large prime $p$ satisfies

$$
\{1\le i\le Lj:i\text{ is successful for }p\}=\{j\}.
$$

The pair completing $1/(pj)$ is unique up to order. Thus a positive proportion of possible multiplier values in the prescribed progression are attained as isolated minima simultaneously across all six classes, using different prime progressions. In terms of $j$ alone the interval of uniqueness extends at least through $j\lfloor j^\lambda\rfloor$.

Section 4 gives a shorter proof for $0<\lambda<2/5$. Section 5 gives a second counting argument reaching every $\lambda<1/2$. Neither includes the endpoint $1/2$. These exponents concern gaps between successful multiplier values. The size of the prime $p$ is unrestricted above a threshold depending on the construction.

## 1. The candidate triples

Use $\theta=2/5$ in §4 or $\theta=1/2$ in §5. In either argument take

$$
0<\varepsilon=\theta-\lambda<\theta,\qquad
\delta=\varepsilon/8,\qquad
\alpha=\theta-\varepsilon/2,\qquad
\beta=\theta-\varepsilon/4.
$$

Keep the fixed $r_0,u_b,U,B,F,D$ of the preceding notes. In particular $r_0\equiv4A-1\bmod 4W$, $u_b^2\equiv b\bmod840$, $U=\prod_b u_b^2$, $B=840r_0$, $F=4WU$, $D=BF$ and $\gcd(U,4Wr_0)=1$.

The count of triples in §§2–8 of the density argument gives $\gg X$ distinct triples $(h,c,q)$ with the following properties using these revised parameters.

* $h\equiv1\bmod D$ and $r=r_0h\le X^\delta$.
* $c$ is prime in $(X^\alpha,X^\beta]$. The prime $q$ satisfies $Q<q\le3X/r$ with $Q=2X/r$. Also $q\equiv1\bmod4W$ and $rq\equiv-1\bmod Uc$.
* There is a squarefree $v_0$ dividing $rq+1$, coprime to $Dhc$, with $v_0\le X^{2/m}$ for $m=\log\log X$. We have $-cv_0\equiv1\bmod B$ and $-cv_0$ is a unit square modulo $h$.

Here $v_0$ is the product denoted by $v$ in the density argument. We are only using its count of triples at this stage. We justify the parameter change before using the arithmetic conclusion.

The prime count estimate in [Corollary 20.5, (20.23)](https://websites.umich.edu/hlm/math775/ch20.pdf#page=9) gives the Bombieri–Vinogradov bound with arbitrary logarithmic saving for moduli up to $t^{1/2-\eta}$ for every fixed $\eta>0$. In §§3–6 of the density argument the estimates at primes $\ell$ stay unchanged, and the moduli $Bh$ at the $c$ stage satisfy $Bh\ll X^\delta$ with $\delta/\alpha<1/4$. The range $X^\alpha<c\le X^\beta$ still supplies the strictly positive constant $\log(\beta/\alpha)$ in the reciprocal sum. At the last stage the moduli are at most $F X^{\beta+13/m}$ and the prime-counting endpoints are at least $2X^{1-\delta}$. We have

$$
\beta < (1/2-\varepsilon/10)(1-\delta)
$$

since the difference is $1/2-\theta+7\varepsilon/80+\varepsilon^2/80$. Thus the same error bound applies at that stage with $\eta=\varepsilon/10$ for sufficiently large $X$. The multiplicity from the Bonferroni expansion remains at most $(\log X)^{10}$. Also $\delta$ is fixed and positive, so the harmonic mass of the selected $h$ remains $\gg\log X$. These are the only size changes needed in the analytic count. No use of rigidity enters that count.

## 2. What a competing divisor would require

For each $b$ put $k=v_0 u_b^2$, $C=ck$, and $j=(rq+1)/4$. Here $k$ is a coefficient and the numerator of the equation is always four. Put $S=Lr$. Uniformly over all triples and classes,

$$
k\le X^{o(1)},\quad S\le X^{\lambda+\delta}<X^\alpha<c\le C,\quad
2CS/Q\ll X^{\beta+\lambda-1+2\delta+o(1)}
\le X^{-\varepsilon+o(1)}. \tag{1}
$$

All $o(1)$ terms in exponents allow the fixed constants and the factor $X^{2/m}$. In particular $q>2Cs$ for every $1\le s\le S$ when $X$ is large.

As in §2 of the first note, $C$ is odd, divides $j$ and $-C$ is a unit square modulo $840r$ in the class $b\bmod840$. Choose $p\equiv-C\bmod840rq$ a unit square at every modulus coprime to $q$ through $4Lj$. The earlier CRT argument constructs a reduced progression of such $p$. At primes $p>4Lj$ the divisor $Cj$ certifies success at $j$. By the square obstruction every success $i\le Lj$ has $4i=sq+1$ for some $1\le s\le S$ since $L<q$. By the [fixed-multiplier criterion](../lean/ErdosStraus/PrimeMultiplierFrontier.lean), there are positive integers $d,e$ with

$$
de=i^2,\qquad sq\mid pi+d.
$$

In particular $4d\equiv C\bmod q$ and $4Ce\equiv1\bmod q$. Write

$$
4d=C+u q,\qquad 4Ce=1+v q .
$$

Both $u,v$ are positive integers because $C$ is odd and $0<C<q$. Multiplying gives

$$
u+Cv+uvq=2Cs+Cs^2q.
$$

Define $\Delta=Cs^2-uv$. Then

$$
\Delta q=u+Cv-2Cs. \tag{2}
$$

By (1) the right side exceeds $-q$, so $\Delta\ge0$. If $\Delta=0$, then $u+Cv=2Cs$ and $uv=Cs^2$. Hence $u=Cv=Cs$, which gives $d=Ci$, exactly the desired conclusion of [rigid_divisor](../lean/ErdosStraus/PrimeMultiplierRigidity.lean). Sections 3–5 bound the number of triples that could have $\Delta>0$.

## 3. A product bound and a congruence

Assume $\Delta\ge1$. Let $a=\min(u,Cv)$ and let $a'$ be the other of the two numbers. We have $aa'=Cuv=C^2s^2-C\Delta$, so $0<a<Cs$. By (2), $a'=\Delta q+2Cs-a$. It follows that

$$
a\Delta q+2Csa-a^2=C^2s^2-C\Delta,\qquad
\Delta(aq+C)=(Cs-a)^2. \tag{3}
$$

In particular

$$
a\Delta\le Z_s,\qquad Z_s=\frac{C^2s^2}{Q}. \tag{4}
$$

This uses $(Cs-a)^2\le C^2s^2$ and $q>Q$. Moreover $rq\equiv-1\bmod c$ and $c\mid C$. Multiplying (2) by $r$ modulo $c$ yields

$$
c\mid\Delta+ru. \tag{5}
$$

For fixed $r,c,k,s$, each positive pair $(a,\Delta)$ determines at most one $q$ by (3). All these necessary conditions use $p$ only through its specified residue. Discarding a triple whenever such conditions hold therefore addresses all primes in the chosen progression at once.

It suffices to sum over every integer $k$ up to $\max_b u_b^2 X^{2/m}$, since this includes all choices of $v_0$ and all six classes. This costs $X^{o(1)}$. In particular the count does not assume that $k$ was chosen independently of $q$.

## 4. Counting at fixed $c$ gives $0<\lambda<2/5$

Use the parameters for $\theta=2/5$. For fixed $h,c,k,s$, if $Z_s<1$ there are no positive pairs in (4). Otherwise the following bounds apply.

* If $a=Cv$, then $c\mid a$. Summing over multiples of $c$ in (4) gives $O((Z_s/c)\log(2Z_s))$ pairs.
* If $a=u$, then $\Delta+ra$ is a positive multiple of $c$ by (5). Either $a\ge c/(2r)$ or $\Delta\ge c/2$. In the first range $\Delta\le2rZ_s/c$. For each such $\Delta$, the variable $a$ occupies one class modulo $c$ since $c>r$ is prime. This gives at most $Z_s/(c\Delta)+1$ choices. In the second range $a\le2Z_s/c$, and each $a$ gives at most $Z_s/(ca)+1$ choices for $\Delta$.

Summing these estimates gives $O(rZ_s\log X/c)$ possible $q$, since $Z_s$ is at most a fixed power of $X$. Sum over $s\le S$, $k$ and $c\le X^\beta$, using $C=ck$ and $\sum_{c\le X^\beta} c\ll X^{2\beta}$. For each $h$ the number of triples discarded is at most

$$
X^{2\beta+o(1)}\frac{r S^3}{Q}.
$$

There are at most $X^\delta$ possible $h$. Using $r\le X^\delta$, $S\le X^{\lambda+\delta}$ and $1/Q\ll X^{-1+\delta}$, we discard in total at most

$$
X^{2\beta+3\lambda-1+6\delta+o(1)}
=X^{1-11\varepsilon/4+o(1)}=o(X).
$$

This proves the required saving throughout the shorter range. The next section replaces this count.

## 5. Recovering $c$ from divisors gives $0<\lambda<1/2$

Take the parameters for $\theta=1/2$. We now exploit the prime factor $c$ of $C$ in two different ways. We have

$$
\frac{Z_s}{c^2}=\frac{k^2s^2}{Q}
\ll X^{2\lambda-1+3\delta+o(1)}
=X^{-13\varepsilon/8+o(1)}=o(1). \tag{6}
$$

We use the elementary divisor bound $\tau(n)\ll_\gamma n^\gamma$ for each $\gamma>0$, so every positive integer of size $X^{O(1)}$ has at most $X^{o(1)}$ divisors uniformly. Indeed for primes $\ell\ge2^{1/\gamma}$ one has $a+1\le 2^a\le\ell^{a\gamma}$. Each smaller prime contributes a finite factor $\sup_{a\ge0}(a+1)\ell^{-a\gamma}$.

### Case 1. The smaller factor is $u$

Now $a=u$. By (5), if either $u$ or $\Delta$ is divisible by $c$, both are, since $c$ is prime and $c>r$. That contradicts $u\Delta\le Z_s<c^2$. Thus both are units modulo $c$. Write

$$
w=\frac{\Delta+ru}{c}\in\mathbb N,\qquad
1\le w\le \frac{(1+r)Z_s}{c}
\le\frac{2r c k^2s^2}{Q}. \tag{7}
$$

Here $u$ and $\Delta$ individually are at most $Z_s$. Uniformly,

$$
\frac ws\ll X^{\beta+\lambda-1+3\delta+o(1)}
=X^{-7\varepsilon/8+o(1)},
$$

so $w<s$. Two nonzero integers independent of $c$ now constrain the divisors,

$$
u\mid ks^2-w,\qquad
\Delta\mid (rks-w)^2. \tag{8}
$$

Indeed $uv=Cs^2-\Delta=c(ks^2-w)+ru$, and $\gcd(u,c)=1$. From (3) we have $\Delta\mid(Cs-u)^2$, hence $\Delta\mid(rCs-ru)^2$. Since $rCs-ru=c(rks-w)+\Delta$ and $\gcd(c,\Delta)=1$, we obtain the second divisibility. Both quantities in (8) are positive because $w<s$ and $k,r\ge1$.

For fixed $h,k,s,w$ there are therefore at most $X^{o(1)}$ pairs $u,\Delta$. Each determines $c=(\Delta+ru)/w$, then $q$ by (3). In particular the sum over possible $c$ has already been included. Bounding $c\le X^\beta$ only in (7) and summing the resulting upper bound over $s\le S$ and $k$, we discard for each $h$ at most

$$
X^{\beta+o(1)}\frac{rS^3}{Q}
$$

triples. This bound is valid even if the right side of (7) is below one, because in that case there are no positive choices for $w$. Summing over $h$ gives at most

$$
X^{\beta+3\lambda-1+6\delta+o(1)}
=X^{1-5\varepsilon/2+o(1)}=o(X).
$$

### Case 2. The smaller factor is $Cv$

Now $a=Cv$. Substitute in (3) and divide by $C$ to get

$$
\Delta(vq+1)=C(s-v)^2. \tag{9}
$$

As $Cv\Delta\le Z_s$, (6) gives $v,\Delta\le Z_s/C<c$. Reducing (9) modulo $c$ gives $vq\equiv-1\bmod c$, since $c$ is prime and $0<\Delta<c$. But $rq\equiv-1\bmod c$ with $0<r<c$. Thus $v=r$. Equation (9) implies $s\ne r$ and

$$
\frac{rq+1}{c}\mid k(s-r)^2.
$$

For fixed $h,k,s,c$ this leaves at most $X^{o(1)}$ choices for $q$, since each positive divisor on the left determines $q$. Sum over $h$, $k$, $s\le S$ and $c\le X^\beta$. The resulting bound is

$$
X^{\beta+\lambda+2\delta+o(1)}
=X^{1-\varepsilon+o(1)}=o(X).
$$

These cases cover every possible $\Delta>0$. Counting a tie twice would only enlarge the bounds.

## 6. Finishing the proof

At least a constant times $X$ triples remain. For each, every successful $i\le Lj$ has $\Delta=0$, hence $d=Ci$. Since $d\mid i^2$, we have $C\mid i$. Subtract $4j=rq+1$ from $4i=sq+1$ and use $C\mid j$ and $\gcd(C,q)=1$. It follows that $C\mid s-r$. By (1) we have $1\le s,r<C$, so $s=r$ and $i=j$. At $j$ the same argument gives a unique $d=Cj$, and the factorization of the two-term remainder fixes the completing pair up to order.

Each $j$ determines $q$ as the largest prime factor of $4j-1$ since $q>r$. This fixes $r$ and $h$. Also $c$ is a prime divisor of $j$ exceeding $X^\alpha$ with $\alpha>1/8$, so there are at most seven choices. The count was over triples, with no extra multiplicity for the choice of $v_0$. Dividing by seven proves the claimed bound for distinct values.

## 7. Finite checks and scope

The [independent checker](../computations/check-isolation-exceptions.py) enumerates divisors of $i^2$ by factoring $i$. It tests the congruence at $q$ before reconstructing $u,v,\Delta$, and checks the size hypotheses separately. Its sweep covers 27,137 parameter tuples and finds 12 and 17 divisors in the two nonrigid cases satisfying the extra size bounds. It also checks six actual prime inputs by constructing both completions and verifying the equation by integer cross-multiplication.

For example take $r=1$, $c=C=19$, $q=683$, $s=13$. Both $p=2756569$ and $p=4477729$ have successes at $j=171$ and $i=2220$. The former gives $d=1200$ and $\Delta=12$ in Case 1 at $i$. The latter gives $d=547600$ and $\Delta=4$ in Case 2. Thus a competing success really can occur in the absence of the original pointwise bound. The example makes no assertion of minimality at $j$. The finite checks verify the algebra on sample inputs and do not prove the estimates.

This argument gives a sufficient construction. It leaves open the optimal isolation exponent, the limiting density of attainable values, and the universal Erdős–Straus equation.

