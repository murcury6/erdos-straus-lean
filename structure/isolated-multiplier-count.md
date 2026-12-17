# How many least multipliers can occur in all six prime classes?

**Jordyn Wood** · Research project · 17 December 2026

[Results and proof status](../docs/isolated-minima.md) · [Later argument for any fixed power](isolated-multiplier-polynomial.md)

**M14 · Written argument, 17 December 2026.** The count below concerns distinct values of the multiplier. Each value comes with six arithmetic progressions of prime inputs. The primes themselves can be much larger than the multiplier. The argument uses the unconditional Bombieri–Vinogradov theorem twice. The counting result has not been formalized in Lean.

## Statement

For a prime $p$ call a positive integer $i$ successful if there exist positive integers $y,z$ such that

$$
\frac4p=\frac1{pi}+\frac1y+\frac1z.
$$

Write $\mu(p)$ for the least successful $i$, with value $+\infty$ if none exists. Let

$$
\mathcal B=\{1,121,169,289,361,529\}.
$$

These are the six unit square classes modulo $840$. Let $W\ge1$ and $A\in\mathbb Z$ be fixed, and fix $0<\varepsilon<1/4$. Put $L=\lfloor X^{1/4-\varepsilon}\rfloor$.

**Theorem.** For all sufficiently large $X$ there are

$$
\gg_{W,A,\varepsilon}\frac{X}{\sqrt{\log X}}
$$

distinct integers $X/2<j\le X$ with $j\equiv A\pmod W$ satisfying the following property. For **each** $b\in\mathcal B$ there is a reduced arithmetic progression contained in $b\bmod 840$ on which every sufficiently large prime $p$ satisfies

$$
\{i\in\mathbb N:1\le i\le Lj,\ i\text{ successful for }p\}=\{j\}.
$$

In particular $\mu(p)=j$ and no other multiplier works through $Lj$. For each such prime the pair $\{y,z\}$ completing $1/(pj)$ is unique up to order. The same $j$ works for all six classes, with a separate progression for each class. There is no coprimality requirement on $A,W$ or on $4A-1,W$.

Each progression contains infinitely many primes by Dirichlet's theorem. The modulus may depend on $j,b,X$. We make no estimate here for the first prime in the progression. In the definition of [Isolated](../lean/ErdosStraus/PrimeMultiplierSupport.lean) this is the case $K=4$, $T=4j$.

## 1. Two obstructions to competing multipliers

Let $g=4i-1<p$. The [fixed-multiplier criterion](../lean/ErdosStraus/PrimeMultiplierFrontier.lean) is

$$
i\text{ successful}\quad\Longleftrightarrow\quad
\exists d\mid i^2,\quad g\mid pi+d. \tag{1}
$$

Indeed $(gy-pi)(gz-pi)=(pi)^2$ with both factors positive. Since $p\nmid g$, at least one of $y,z$ is divisible by $p$. They cannot both be divisible by $p$, since the three terms would then sum to at most $3/p$. Choose $y$ prime to $p$. Then $d=gy-pi$ is prime to $p$ and divides $i^2$. Conversely choose $d$ from (1). Since $pi$ and $d$ are units modulo $g$, the complementary factor $(pi)^2/d$ is also congruent to $-pi\bmod g$. The two factors determine both denominators.

**Square obstruction.** If $p$ is a unit square modulo $g$, (1) is impossible. Every prime $\ell\mid i$ has Jacobi symbol $\left(\frac{\ell}{g}\right)=1$. For odd $\ell$ this follows by quadratic reciprocity since $g\equiv3\bmod4$ and $g\equiv-1\bmod\ell$. For $\ell=2$ use $g\equiv7\bmod8$. Hence $\left(\frac{d}{g}\right)=1$, whereas $\left(\frac{-pi}{g}\right)=-1$.

**Rigidity at a large prime factor.** Suppose $g=sq$ for a positive integer $s$ and a prime $q$. Take an odd positive $C$ with $q\mid p+C$ and $q>4C^2s^2$. Then every $d$ in (1) equals $Ci$, so $C\mid i$. This is the case $k=4$ of [rigid_divisor and rigid_multiplier](../lean/ErdosStraus/PrimeMultiplierRigidity.lean).

For completeness write $de=i^2$. Since $4i=sq+1$, reduction modulo $q$ gives $4d\equiv C$ and $4Ce\equiv1$. Write $4d=C+u q$, $4Ce=1+v q$. Both $u$ and $v$ are positive since $0<C<q$ and neither $C$ nor $1$ is divisible by $4$. Multiplication gives

$$
u+Cv+uvq=2Cs+Cs^2q.
$$

Here $2Cs<q$, so $uv\le Cs^2$. Consequently $u+Cv\le(1+C)Cs^2<q$. Thus $u+Cv=2Cs$ and $uv=Cs^2$, which give $(u-Cv)^2=0$ and $u=Cs$. The claim follows.

## 2. Building the same multiplier for all six classes

Choose a fixed positive $r_0\equiv4A-1\pmod{4W}$. For each $b\in\mathcal B$ choose a positive $u_b$ such that

$$
u_b^2\equiv b\pmod{840},\qquad \gcd(u_b,4Wr_0)=1.
$$

The roots $1,11,13,17,19,23$ modulo $840$ are all units. Extend each root by imposing $u_b\equiv1$ modulo every prime dividing $4Wr_0$ outside $840$. Define fixed constants

$$
U=\prod_{b\in\mathcal B}u_b^2,\qquad
B=840r_0,\qquad F=4WU,\qquad D=BF.
$$

Thus $\gcd(U,4Wr_0)=1$. Set

$$
\delta=\varepsilon/8,\quad \alpha=1/4-\varepsilon/2,\quad
\beta=1/4,\quad Y=X^\delta/r_0.
$$

Count triples $(h,c,q)$ as follows.

1. Take $1\le h\le Y$ with $h\equiv1\bmod D$, and put $r=r_0h$.
2. Choose a prime $X^\alpha<c\le X^\beta$ with $c\equiv-1\bmod B$ and $-c$ a unit square modulo $h$.
3. Choose a prime $2X/r<q\le3X/r$ satisfying

$$
q\equiv1\pmod{4W},\qquad rq\equiv-1\pmod{Uc}. \tag{2}
$$

These conditions give a single reduced class modulo $Fc$ for every permitted $h,c$. Indeed $U$ is coprime to $4W$ and $r$, and for large $X$ the prime $c$ exceeds all fixed constants and $r\le X^\delta$.

Put $j=(rq+1)/4$. It lies in $(X/2,X]$ for $X\ge1$. Since $r\equiv4A-1\bmod 4W$, (2) gives $j\equiv A\bmod W$. Also $Uc\mid j$ because $Uc$ is odd.

Fix $b$ and set $C=c u_b^2$. The residue $-C$ is a unit square modulo $840r=Bh$ since $-c\equiv 1\bmod B$, $-c$ is a unit square modulo $h$, and $\gcd(B,h)=1$. Also $-C\equiv b\bmod840$. This use of the fixed square $u_b^2$ handles shared factors between $r$ and $840$.

Choose $p\equiv-C\bmod 840r$ and $p\equiv-C\bmod q$. In addition, require $p$ to be a unit square modulo each positive $g\le4Lj$ coprime to $q$. To see compatibility, let $E$ be the least common multiple of $840r$ and those $g$. We have $q\nmid E$ for large $X$. Choose a root of $-C$ modulo $840r$ and lift it to a unit $w\bmod E$ by requiring $w\equiv1$ modulo each extra prime dividing $E$. Use $p\equiv w^2\bmod E$, then combine with $p\equiv-C\bmod q$ by the Chinese remainder theorem. Since $q>C$, the resulting class modulo $Eq$ is reduced.

For a prime $p>4Lj$ in this class, $rq\mid p+C$ and $C\mid j$, so $d=Cj$ certifies success at $j$ by (1). Explicit denominators are

$$
pj,\qquad \frac{j(p+C)}{rq},\qquad
\frac{pj(p+C)}{C r q}.
$$

If $1\le i\le Lj$ succeeds, the square obstruction forces $4i-1=sq$ for some $s\ge1$. Since $4i-1\le Lrq+L-1$ and $q>L$, we have $s\le Lr$. Uniformly over the choices,

$$
Lr\le X^{1/4-\varepsilon+\delta}< X^\alpha<C,\qquad
4C^2(Lr)^2\ll X^{1-2\varepsilon+2\delta}
=o(X^{1-\delta}).
$$

Since $q>2X^{1-\delta}$, rigidity gives $C\mid i$ for large $X$. Subtracting $4j=rq+1$ from $4i=sq+1$ gives $C\mid(s-r)$ because $C\mid j$ and $\gcd(C,q)=1$. Since $1\le s,r<C$, we get $s=r$ and $i=j$. Rigidity at $j$ also forces the divisor $d=Cj$, proving the asserted uniqueness via the factorization in (1).

## 3. Counting primes with a prescribed square condition

Use the prime-counting form of Bombieri–Vinogradov. Write $\pi(t;m,a)$ for the count of primes up to $t$ congruent to $a\bmod m$, and $\operatorname{li}(t)=\int_2^t du/\log u$. Set

$$
E(t,m)=\max_{\gcd(a,m)=1}\left|\pi(t;m,a)-
\frac{\operatorname{li}(t)}{\varphi(m)}\right|.
$$

For fixed $\eta>0$ and $N>0$, we use

$$
\sum_{m\le t^{1/2-\eta}} E(t,m)\ll_{\eta,N}\frac{t}{(\log t)^N}. \tag{3}
$$

See [Montgomery and Vaughan, Chapter 20, Corollary 20.5, equation (20.23)](https://websites.umich.edu/hlm/math775/ch20.pdf#page=9). Taking $Q=\sqrt t/(\log t)^{N+3}$ there covers the smaller range in (3). A second source is [R. C. Vaughan, The Bombieri–Vinogradov Theorem, §1](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3) in the weighted form. The harmless choice of the lower endpoint in $\operatorname{li}$ affects (3) by at most $O(t^{1/2-\eta})$.

Let $\mathcal H$ be the $h$ in step 1, and $\mathcal C_h$ the primes in step 2. Write $\omega(h)$ for the number of distinct prime factors. Because $h$ is odd, the conditions on $c$ select exactly

$$
N_h=\frac{\varphi(h)}{2^{\omega(h)}}
$$

reduced classes modulo $Bh$. Indeed the squaring map on units has two elements in its kernel at each odd prime power, by factoring $x^2-1$. Combine these kernels by CRT and also impose $c\equiv-1\bmod B$. This includes $h=1$.

Define the weighted count $S(X)$ by

$$
S(X)=\sum_{h\in\mathcal H}\frac1{r_0h}
                \sum_{c\in\mathcal C_h}\frac1c .
$$

For $X^\alpha\le t\le X^\beta$, the sum of counts up to $t$ in the selected classes, with weight $1/(r_0 h)$ and with the lower cutoff temporarily removed, equals

$$
\frac{\operatorname{li}(t)}{r_0\varphi(B)}
       \sum_{h\in\mathcal H}\frac{2^{-\omega(h)}}h
       +O_N\left(\frac{t}{(\log t)^N}\right). \tag{4}
$$

Indeed the absolute sum of the errors is bounded by

$$
\sum_{h\in\mathcal H}\frac{N_h}{r_0h} E(t,Bh)
\le\sum_{m\le BY} E(t,m).
$$

The moduli $Bh$ are distinct. The bound in (3) applies with $\eta=1/10$ because $\delta/\alpha<1/4$ and $BY\ll X^\delta$. Partial summation of (4) gives

$$
S(X)=
\frac{\log(\beta/\alpha)}{r_0\varphi(B)}
\sum_{h\in\mathcal H}\frac{2^{-\omega(h)}}h
+O_N\big((\log X)^{1-N}\big). \tag{5}
$$

Here the main integral is $\int_{X^\alpha}^{X^\beta}dt/(t\log t)$. The two endpoint errors are $O_N((\log X)^{-N})$ and the integrated error is bounded by a constant times $\int_{X^\alpha}^{X^\beta}dt/(t(\log t)^N)$. All implied constants may also depend on $W,A,\varepsilon$ and our fixed choices.

## 4. A harmonic lower bound

Write $f(n)=2^{-\omega(n)}$. The Dirichlet convolution $f*f$ is multiplicative and $(f*f)(\ell^a)=1+(a-1)/4\ge1$ at each prime power with $a\ge1$. Thus

$$
\left(\sum_{\substack{n\le Z\\(n,D)=1}}\frac{f(n)}n\right)^2
\ge\sum_{\substack{m\le Z\\(m,D)=1}}\frac{(f*f)(m)}m
\ge\sum_{\substack{m\le Z\\(m,D)=1}}\frac1m
\gg_D\log Z.
$$

The final inequality follows even by keeping only $m\equiv1\bmod D$. For each $n\le Z=Y/D$ prime to $D$, take its inverse $1\le v\le D$ modulo $D$ and put $h=nv$. Then $h\in\mathcal H$ and $f(h)/h\ge f(n)f(v)/(n v)\gg_D f(n)/n$. Each $h$ has at most $D$ preimages. Since $\log(Y/D)\asymp_{\varepsilon}\log X$ for large $X$, (5) with $N=5$ gives

$$
S(X)\gg_{W,A,\varepsilon}\sqrt{\log X}. \tag{6}
$$

## 5. Counting the last prime and removing duplicates

Fix $h\in\mathcal H$. For each $c\in\mathcal C_h$, (2) specifies a possibly different reduced class modulo $Fc$. Subtract prime counts at $2X/r$ and $3X/r$, then sum over $c$. Since these moduli are distinct and $\varphi(Fc)=\varphi(F)(c-1)$, the number of pairs $(c,q)$ for this $h$ is

$$
\frac{\operatorname{li}(3X/r)-\operatorname{li}(2X/r)}{\varphi(F)}
  \sum_{c\in\mathcal C_h}\frac1{c-1}
 +O_N\left(\frac{X}{r(\log X)^N}\right). \tag{7}
$$

For either endpoint $t$ we have $t\ge2X^{1-\delta}$ and $Fc\le FX^{1/4}\le t^{2/5}$ for large $X$. The sum of the absolute errors is at most $\sum_{m\le FX^{1/4}}E(t,m)$, so (3) again applies with $\eta=1/10$. Also $\log t\asymp\log X$ uniformly. The error in (7) summed over $h$ is $O_N(X/(\log X)^{N-1})$ since $\sum_{h\in\mathcal H}1/r\ll\log X$. The main terms sum to at least a constant times

$$
\frac{X}{\log X} S(X)\gg_{W,A,\varepsilon}\frac{X}{\sqrt{\log X}},
$$

using (6) and $\operatorname{li}(3X/r)-\operatorname{li}(2X/r)\ge X/(r\log(3X))$. Take $N=5$.

Finally $4j-1=rq$ determines $q$ uniquely, since $q>r$ is its largest prime factor. This determines $r$ and $h$ as well. The remaining choice $c$ is a prime divisor of $j$ exceeding $X^\alpha>X^{1/8}$, so there are at most seven choices. Dividing the triple count by seven proves the theorem.

## Scope and related work

For $g=4i-1<p$, reducing $d/i=a/t$ in (1) gives $at\mid i$ and $g\mid pt+a$. Conversely such a pair yields $d=ia/t\mid i^2$. This connects the fixed multiplier to the Type II criterion in [Dahan, Theorem 3.9](https://arxiv.org/html/2608.24035v2#S3.SS4). In the construction above one takes $a=C$ and $t=1$. The lower bound on search depth in [Dahan, Theorem 9.7](https://arxiv.org/html/2611.08717v1#S9.SS3) and the conditional estimates for growing cutoffs in [Murakami, Theorem 1](https://hexagonmath.org/pdf/2612.00878v1#page=1) concern avoidance of small witnesses. Here the quantity counted is the number of distinct first multiplier values with the specified isolation property. Neither of those depth estimates is an assumption of the proof.

The earlier [project note on least multipliers](erdos-straus-least-multiplier-2026-11-21.txt) treats prime gaps and selected composite gaps. The present counting argument allows a varying composite cofactor and depends on the square obstruction at gaps coprime to $q$. For example, forcing $p\equiv1$ at both gaps $7$ and $15$ would leave only $b=1$ among the six classes. The count is a lower bound only. Density among all multipliers, the optimal isolation exponent and universal existence for prime inputs remain undecided by this argument. No priority claim is made.

