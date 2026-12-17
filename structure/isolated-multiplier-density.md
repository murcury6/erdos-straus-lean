# Positive lower density of isolated least multipliers in every progression

**Jordyn Wood** · Research project · 17 December 2026

[Results and proof status](../docs/isolated-minima.md) · [Later argument for any fixed power](isolated-multiplier-polynomial.md)

**M14 · Analytic addendum, 17 December 2026.** This is a written argument. It uses the arithmetic construction and notation in [How many least multipliers can occur in all six prime classes?](isolated-multiplier-count.md), abbreviated below as the first note. The analytic estimates and the density conclusion await independent review and Lean formalization.

## The result

For a prime $p$, call $i\ge1$ successful if $4/p=1/(pi)+1/y+1/z$ for some positive integers $y,z$. Fix $W\ge1$, an arbitrary residue $A\bmod W$, and $0<\varepsilon<1/4$. Put $L=\lfloor X^{1/4-\varepsilon}\rfloor$.

**Theorem.** There is a constant $\kappa=\kappa(W,A,\varepsilon)>0$ such that for every sufficiently large $X$, at least $\kappa X$ distinct integers

$$
X/2<j\le X,\qquad j\equiv A\pmod W
$$

have the following property. For each $b\in\{1,121,169,289,361,529\}$, some reduced arithmetic progression inside $b\bmod840$ has, at every sufficiently large prime $p$ it contains, exactly one successful multiplier $i$ in $[1,Lj]$. That multiplier is $j$, and its completion is unique up to order.

Thus the set of these attainable minima, even with isolation through $j\lfloor j^{1/4-\varepsilon}\rfloor$, has positive lower density inside the prescribed progression. It is the **multiplier** that ranges up to $X$. The arithmetic progressions of prime inputs may depend on $j,b,X$ and have very large moduli. This result does not give a positive proportion of primes with a large least multiplier, or any assertion that every prime admits a decomposition.

## 1. The change to the first construction

Retain the constants of §2 of the first note. In particular $r_0>0$ satisfies $r_0\equiv4A-1\bmod4W$. The fixed units $u_b$ satisfy $u_b^2\equiv b\bmod840$ and $\gcd(u_b,4Wr_0)=1$. Put

$$
U=\prod_b u_b^2,\quad B=840r_0,\quad F=4WU,\quad D=BF,
\qquad \delta=\varepsilon/8,\quad
\alpha=1/4-\varepsilon/2,\quad \beta=1/4.
$$

As before $h\equiv1\bmod D$, $1\le h\le Y=X^\delta/r_0$, $r=r_0h$, and the primes $c,q$ satisfy

$$
X^\alpha<c\le X^\beta,\qquad
2X/r<q\le3X/r,\qquad
q\equiv1\bmod4W,\qquad rq\equiv-1\bmod Uc. \tag{1}
$$

We shall select a squarefree $v$ built from small prime divisors of $rq+1$, prime to $Dhc$, such that

$$
v\le X^{o(1)},\qquad -cv\equiv1\bmod B,\qquad
-cv\text{ is a unit square modulo }h. \tag{2}
$$

The former coefficient $c u_b^2$ becomes $C=cv u_b^2$. To check the arithmetic, $j=(rq+1)/4$ still belongs to $(X/2,X]$ and to $A\bmod W$. Now $C$ is odd and divides $j$, since $v$ is coprime to $4Uc$. Moreover $-C$ is a unit square modulo $Bh=840r$ and equals $b\bmod840$. We still have

$$
Lr < X^\alpha < C,\qquad
4C^2(Lr)^2\ll X^{1-2\varepsilon+2\delta+o(1)}=o(q).
$$

The strict exponent margin absorbs $v^2$. By the CRT construction in §2 of the first note take $p\equiv-C\bmod 840rq$ square at every modulus coprime to $q$ through $4Lj$. For $p>4Lj$ the divisor $Cj$ certifies success. The square obstruction forces any other success to have $4i-1=sq$ with $1\le s\le Lr$. [Rigidity](../lean/ErdosStraus/PrimeMultiplierRigidity.lean) forces $C\mid i$, hence $C\mid s-r$ and $s=r$. At $i=j$ it also forces the unique divisor $Cj$. It therefore suffices to count the triples $(h,c,q)$ for which we can select $v$ as in (2).

## 2. Analytic inputs and the prime interval

Write $m=\log\log X$, and use primes $\ell$ in

$$
\mathcal P=(y,z]\cap\{\text{primes}\},\qquad
y=\exp(m^{10}),\qquad z=X^{1/m^2}.
$$

For large $X$ we have $D<y<z<X^\alpha$. We use the prime-counting Bombieri–Vinogradov estimate (3) in [§3 of the first note](isolated-multiplier-count.md), always with moduli up to $t^{2/5}$. Write $E(t,n)$ for its maximum error in a reduced class modulo $n$. For any fixed $N>0$,

$$
\sum_{n\le t^{2/5}}E(t,n)\ll_N t(\log t)^{-N}. \tag{3}
$$

See [Corollary 20.5, (20.23)](https://websites.umich.edu/hlm/math775/ch20.pdf#page=9). We also use the [multiplicative large sieve, Vaughan, p. 14](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=14) in the form

$$
\sum_{d\le Q}\ \sum_{\chi\bmod d}^{*}
 \left|\sum_{n\le H}a_n\chi(n)\right|^2
 \ll \big(H+Q^2\log(3Q^2)\big)\sum_{n\le H}|a_n|^2. \tag{4}
$$

The star restricts to primitive characters. Dropping the weight $d/\varphi(d)\ge1$ only decreases the left side. The remaining standard inputs are [Mertens' prime reciprocal sum and the Erdős–Kac theorem for distinct prime factors](https://math.dartmouth.edu/~stevefan/papers/The%20Erdos-Kac%20Theorem.pdf). All inputs are unconditional.

## 3. Most cofactors have small character sums for every divisor

For each odd squarefree integer $d>1$ let $\chi_d(n)=(\frac{n}{d})$ be the Jacobi character. This is a primitive nonprincipal character modulo $d$, since every local Legendre character is nontrivial and the modulus is squarefree.

Use disjoint intervals $I_P=(P,\min(2P,z)]$ with $P=y2^a<z$, $a=0,1,\ldots$. Call $d\le Y$ exceptional if for at least one of these intervals

$$
\left|\sum_{\ell\in\mathcal P\cap I_P}
           \frac{\chi_d(\ell)}{\ell-2}\right|
> \frac1{m^2\log P}. \tag{5}
$$

We prove that the sum of $1/d$ over exceptional $d$ tends to zero.

First assume $d\le(\log P)^{10}$. For $P\le t\le2P$, summing the prime counts against the nonprincipal character cancels their main term. By (3) with $N=16$, the remaining absolute value is at most $\varphi(d)E(t,d)\ll P/(\log P)^6$. Partial summation over $I_P$ bounds the left side of (5) by $O((\log P)^{-6})$, less than the threshold since $\log P\ge m^{10}$.

Group the remaining $d$ into dyadic intervals $T<d\le2T$. We need only consider

$$
2T>(\log P)^{10},\qquad 2T>m^{100}.
$$

For fixed $T,P$ take $k=\lceil4\log T/\log P\rceil\ge1$. Form coefficients $a_n$ by multiplying out the $k$th power of the sum in (5), so $n$ is a product of $k$ primes of the interval and $a_n$ sums the products of their weights $1/(\ell-2)$. Unique factorization gives at most $k!$ ordered tuples per $n$. Cauchy–Schwarz and the elementary prime count $\pi(2P)\ll P/\log P$ yield

$$
\sum_n |a_n|^2
\le k!\left(\sum_{\ell\in\mathcal P\cap I_P}\frac1{(\ell-2)^2}\right)^k
\le k!\left(\frac{C_0}{P\log P}\right)^k
$$

for an absolute constant $C_0$. In (4) use $Q=2T$ and $H=\lfloor(2P)^k\rfloor$. As $P^k\ge T^4$, the term $Q^2\log(3Q^2)$ is absorbed. Thus the number of $d$ in this dyadic interval satisfying (5) for this $P$ is

$$
\ll (m^2\log P)^{2k}(2P)^k k!
                 \left(\frac{C_0}{P\log P}\right)^k
\le (C_1 k m^4\log P)^k \tag{6}
$$

after enlarging the absolute constant $C_1$.

This last bound is at most $T^{1/5}$ uniformly for large $X$. If $k=1$, use $\log P<(2T)^{1/10}$ and $m^4<(2T)^{1/25}$. If $k\ge2$, then $k\log P\le8\log T$. Because $T\le Y\le X$, we have $\log(C_1 k m^4\log P)\le2m$ for large $X$. The logarithm of (6) is therefore at most $16m\log T/\log P\le16m^{-9}\log T$.

For a fixed $T$ there are $O(T^{1/10})$ possible intervals since $\log P<(2T)^{1/10}$. Consequently

$$
\sum_{d\ \mathrm{exceptional}}\frac1d
\ll \sum_{\substack{T\ \mathrm{dyadic}\\T>m^{100}/2}}T^{-7/10}=o(1). \tag{7}
$$

Omitting every $h\le Y$ divisible by any exceptional $d$ costs at most $(1+\log Y)\sum_{d\ \mathrm{exceptional}}1/d=o(\log X)$ in the sum of $1/h$.

## 4. Choosing many cofactors with few prime factors

Let $\mathcal H_*$ consist of the $h\le Y$ satisfying

$$
h\equiv1\bmod D,\qquad \omega(h)\le m-3\sqrt m,
\qquad d\nmid h\text{ for all exceptional }d,
$$

where $\omega$ counts distinct prime divisors. We claim

$$
\sum_{h\in\mathcal H_*}\frac1h\gg_D\log Y\gg_{D,\varepsilon}\log X. \tag{8}
$$

For $Y^{1/2}\le t\le Y/D$ the number of $n\le t$ prime to $D$ with $\omega(n)\le m-4\sqrt m$ is

$$
\left(\frac{\varphi(D)}{D}\Phi(-4)+o(1)\right)t,
$$

where $\Phi$ is the standard normal distribution function. Indeed for a fixed divisor $e\mid D$ count $n=e n'$ by sandwiching $\omega(n)$ between $\omega(n')$ and $\omega(n')+\omega(e)$. Both cutoffs for $\omega(n')$, standardized at $t/e$, tend to $-4$ since $\log\log(t/e)=m+O_{D,\varepsilon}(1)$. The Erdős–Kac theorem and continuity of $\Phi$ give the limit uniformly in this range since its lower endpoint tends to infinity. Inclusion–exclusion over $e\mid D$ gives the displayed count.

Partial summation now supplies $\gg_D\log Y$ reciprocal weight up to $Y/D$. For each such $n$, let $a\le D$ be its positive inverse modulo $D$. The product $h=na$ is $1\bmod D$ and has at most $m-3\sqrt m$ distinct prime factors for large $X$. Its reciprocal is at least $1/(Dn)$ and each image has at most $D$ preimages. Removing multiples of exceptional $d$ by (7) proves (8).

## 5. Products of the small primes can supply every required sign

Fix $h\in\mathcal H_*$ and let $\mathcal P_h$ consist of $\ell\in\mathcal P$ coprime to $h$. Attach to $\ell$ a vector in $\mathbf F_2^{\omega(h)}$ whose coordinates are the Legendre symbols $(\frac{\ell}{a})$ for primes $a\mid h$, with $+1$ encoded by $0$ and $-1$ by $1$. The nonzero linear functionals correspond to the characters $\chi_d$ for squarefree $d\mid h$, $d>1$.

Use a finite probability space in which each $\ell\in\mathcal P_h$ belongs to a random subset $S$ independently with probability $w_\ell=1/(\ell-1)$. Denote its law by $\mathbb P_h$. Mertens' estimate gives, uniformly in $h$,

$$
\nu_h=\sum_{\ell\in\mathcal P_h}w_\ell
=\log\log z-\log\log y+O(1)
=m-12\log m+O(1).
$$

Replacing $1/\ell$ by $1/(\ell-1)$ or $1/(\ell-2)$ costs $O(1/y)$. Removing the prime divisors of $h$ costs $O(\log X/y)$, which tends to zero faster than every negative power of $m$. Since no $d\mid h$ is exceptional, summing (5) with the reversed inequality on the separate intervals gives, for every nontrivial squarefree $d\mid h$,

$$
\left|\sum_{\ell\in\mathcal P_h}
               \frac{\chi_d(\ell)}{\ell-2}\right|
\ll m^{-2}\sum_P\frac1{\log P}+O(\log X/y)
\ll m^{-1}.
$$

The last sum over the geometric sequence of $P$ is $O(\log\log z)=O(m)$ by comparison with the integral of $1/u$ in the variable $u=\log P$.

Call $S$ good if

$$
m-2\sqrt m\le |S|\le m+2\sqrt m
\quad\text{and its vectors span }\mathbf F_2^{\omega(h)}.
$$

We show $\mathbb P_h(S\text{ good})\ge1/2$ uniformly for large $X$. The variance of $|S|$ is at most $\nu_h$, so by Chebyshev the size condition fails with probability at most $1/4+o(1)$.

Conditional on size $t$ in this interval, the probability of a subset is proportional to $\prod_{\ell\in S}w_\ell/(1-w_\ell)=\prod_{\ell\in S}1/(\ell-2)$. This is exactly the unordered law of $t$ independent draws from weights proportional to $1/(\ell-2)$ conditioned on distinctness. The probability of a repeated draw before conditioning is $O(t^2/(ym))=o(1)$, by the maximum single weight. For each nontrivial $d$ above, one draw has probability $1/2+O(m^{-2})$ of giving $\chi_d=1$ by the character sum bound. Failure to span would put every vector in the kernel of some nonzero functional. Conditional on size $t$ its probability is at most

$$
\frac{2^{\omega(h)}(1/2+O(m^{-2}))^t}{1-o(1)}
\ll 2^{-\sqrt m}.
$$

This proves the claimed uniform lower bound for good subsets, including the trivial vector space when $h=1$.

## 6. Selecting the class of the large prime after fixing the subset

For each good $S$ and each unit class $a\bmod h$, choose one subset of $S$ whose product $v=v(S,a)$ gives the Legendre symbols of $-a$ at every prime dividing $h$. Full span guarantees the subset, allowing the empty product. Make this choice depend only on $S,h,a$, for example by using the smallest such product. Then $-a v$ is a unit square modulo $h$. Indeed square roots of units lift at every odd prime power by the invertibility of twice the root at each step. Also

$$
v\le z^{m+2\sqrt m}=X^{O(1/m)}.
$$

For this $S$ take the following set $\mathcal A_h(S)$ of reduced classes for $c\bmod Bh$, one for each $a$,

$$
c\equiv a\bmod h,\qquad c\equiv-v(S,a)^{-1}\bmod B. \tag{9}
$$

Since $h$ and $B$ are coprime and $v$ uses primes greater than $B$, there are exactly $\varphi(h)$ such classes. All imply both square conditions in (2). In particular we impose the class modulo $B$ **after fixing $S$ and $a$**. We will sum over actual triples according to their exact subset of prime divisors. No independence of the resulting $c$ and $S$ is assumed.

For fixed $h,c$ put

$$
P_h(c)=\sum_{\substack{S\ \mathrm{good}\\c\bmod Bh\in\mathcal A_h(S)}}
                        \mathbb P_h(\{S\}).
$$

This function lies in $[0,1]$. Its average over units modulo $Bh$ is the probability of a good subset divided by $\varphi(B)$, hence at least $1/(2\varphi(B))$. More precisely, for $X^\alpha\le t\le X^\beta$ the sum over primes $c\le t$ satisfies

$$
\sum_{c\le t} P_h(c)
=\frac{\operatorname{li}(t)}{\varphi(B)}
          \mathbb P_h(S\text{ good})
  +O\big(\varphi(h)E(t,Bh)\big). \tag{10}
$$

The error follows by applying the prime count to each of the $\varphi(h)$ classes for each fixed $S$ and using that the probabilities sum to at most one. In (10) the weights are defined by (9) even for $c$ below the final range.

After weighting by $1/r=1/(r_0h)$ and summing over $h\in\mathcal H_*$, the total error is $\ll_N t/(\log t)^N$. Indeed $\varphi(h)/r\le1$ and the distinct moduli $Bh$ are at most $BY\ll X^\delta\le t^{2/5}$ for large $X$. Apply (3) and then partial summation as in (5) of the first note. We obtain

$$
\begin{aligned}
\sum_{h\in\mathcal H_*}\frac1r
       \sum_{X^\alpha<c\le X^\beta}\frac{P_h(c)}c
&=\frac{\log(\beta/\alpha)}{\varphi(B)}
  \sum_{h\in\mathcal H_*}\frac{\mathbb P_h(S\text{ good})}r
  +O_N((\log X)^{1-N})\\
&\gg_{W,A,\varepsilon} \log X,
\end{aligned} \tag{11}
$$

using (8) and taking $N=5$. All sums over $c$ here and below are over primes.

## 7. Transferring the subset calculation to primes $q$

We count triples satisfying (1) for which the **actual** set

$$
S_q=\{\ell\in\mathcal P_h:\ell\mid rq+1\}
$$

is good and $c\bmod Bh\in\mathcal A_h(S_q)$. For such a triple the product from §6 uses distinct prime factors of $rq+1$, so it divides $rq+1$ and satisfies every requirement of (2).

Fix $h$ and a prime $c$ in range. For $R\subseteq\mathcal P_h$ put $d_R=\prod_{\ell\in R}\ell$. Asking for $R\subseteq S_q$ together with (1) specifies exactly one reduced class for $q$ modulo $Fc d_R$. Indeed every $\ell\in\mathcal P_h$ is prime to $Fcr$, and prescribes $q\equiv-r^{-1}\bmod\ell$. With

$$
M_{h,c}=\frac{\operatorname{li}(3X/r)-\operatorname{li}(2X/r)}
              {\varphi(F)(c-1)},
$$

the number of such primes $q$ is

$$
M_{h,c}\prod_{\ell\in R}w_\ell
 +O\big(E(2X/r,Fcd_R)+E(3X/r,Fcd_R)\big). \tag{12}
$$

We need an exact set $S$, since enlarging a set can change the chosen product in (9). Let $J$ be the least odd integer at least $10m$. Bonferroni gives the pointwise lower bound

$$
\mathbf1_{S_q=S}\ \ge\
\sum_{\substack{T\subseteq\mathcal P_h\setminus S\\ |T|\le J}}
       (-1)^{|T|}\mathbf1_{S\cup T\subseteq S_q}. \tag{13}
$$

To see this, first require all of $S$ to occur, then truncate inclusion–exclusion for the absence of every remaining prime. The next truncation at $J+1$ is an upper bound. Under the independent model, the difference between the exact probability and the lower truncation is thus at most

$$
\left(\prod_{\ell\in S}w_\ell\right)
               \frac{\nu_h^{J+1}}{(J+1)!}.
$$

Summing even over all $S$ gives an error at most

$$
e^{\nu_h}\left(\frac{e\nu_h}{J+1}\right)^{J+1}
\le e^{-10m}=:\rho_X
$$

for large $X$, since $\nu_h=m+O(\log m)$ and $1+10\log(e/10)<-10$.

Sum (13) for good $S$ with the required $c$ class, use (12), and then sum over $c$. The main terms contribute at least

$$
\sum_{X^\alpha<c\le X^\beta} M_{h,c}\big(P_h(c)-\rho_X\big). \tag{14}
$$

Here is the uniform bound for all the errors of (12) after expansion.

* Each $R=S\cup T$ used in (13) has size at most $m+2\sqrt m+J\le13m$ for large $X$. Thus $Fc d_R\le F X^{1/4+13/m}\le t^{2/5}$ for $t=2X/r$ or $3X/r$, since $t\ge2X^{1-\delta}$ and $\delta<1/32$.
* For fixed $h$, dividing a modulus by $F$ recovers $c$ as the only prime factor exceeding $z$. It also recovers $R$ by unique factorization. The number of possible ordered splits $R=S\sqcup T$ is at most $2^{|R|}\le 2^{13m}\le(\log X)^{10}$. For each split the class test on $c$ has value zero or one, independent of how many products could have given the same signs.

Consequently for each $h$ the total absolute error is

$$
\ll (\log X)^{10}\sum_{t\in\{2X/r,3X/r\}}
                     \sum_{n\le t^{2/5}} E(t,n)
\ll \frac{X}{r(\log X)^{10}}
$$

by (3) with $N=20$, since $\log t\asymp\log X$. Summing in $h$ costs $O(X/(\log X)^9)$.

## 8. Distinct multiplier values

Uniformly on the ranges above $M_{h,c}\asymp_F X/(rc\log X)$. Thus by (11) the terms involving $P_h(c)$ in (14), summed in $h$, contribute $\gg_{W,A,\varepsilon}X$. The loss from $\rho_X$ is $O(\rho_X X)$ because $\sum_{h\le Y}1/h\ll\log X$ and the sum of $1/c$ for primes in $(X^\alpha,X^\beta]$ is bounded by Mertens' theorem. The total error in §7 is also $o(X)$. Hence sufficiently many triples remain to give a positive constant times $X$.

For fixed $j$ the prime $q$ is the largest prime factor of $4j-1=rq$ because $q>r$. This fixes $h$, and $c$ is one of at most seven prime factors of $j$ exceeding $X^{1/8}$. The set $S_q$ is uniquely determined. Thus dividing the triple count by seven suffices. Section 1 gives the desired isolated realizations in every one of the six prime classes, completing the proof.

The fixed constants and thresholds here may be very large. The argument proves a positive lower density without giving a limiting density or an effective onset for the bound. No claim of publication priority is made.

