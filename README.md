# Isolated least multipliers in the Erdős–Straus equation

**Jordyn Wood** · 17 December 2026 · Lean 4.24.0 with mathlib

If a three-term expansion of $4/p$ contains $1/(pj)$, call $j$ a successful multiplier for the prime $p$. The main result prescribes the residue of the least such multiplier and controls how long the next success can be delayed.

## Main theorem

Fix any positive modulus $W$, residue $A$, bound $B$ and positive integer $L$. There is a single $j>B$ with $j\equiv A\pmod W$ such that in **each** of the prime classes $1,121,169,289,361,529$ modulo $840$ there are arbitrarily large primes $p$ for which $j$ is the **only** successful multiplier through $Lj$.

For example, at $p=3361$ the first two successes are $25$ and $170$. Both come from the same decomposition.

$$
\frac{4}{3361}=\frac1{84025}+\frac1{850}+\frac1{571370}.
$$

A search that skips even one entry of a fixed table indexed by $p\bmod840$ and $j\bmod W$ loses any uniform constant-factor guarantee on those six classes. [Read the proof summary](docs/isolated-minima.md) or inspect [isolated_all_six and joint_filter_iff](lean/ErdosStraus/PrimeMultiplierSixClasses.lean).

**The Erdős–Straus conjecture remains open in this work.** The proof constructs families of solvable primes and constrains a class of search methods. It does not supply a solution for every prime. The [stronger counting argument](structure/isolated-multiplier-polynomial.md) concerns the density of **multiplier values**. It is a written research draft awaiting independent review and formalization.

## Reproduce the proof

Install Git, Elan and Python 3.10 or newer. In a terminal at the project root run

```sh
cd lean
lake exe cache get
lake build
cd ..
python computations/check-isolated-multipliers.py
python computations/check-isolation-exceptions.py
python structure/check-isolation-lifts.py
```

The toolchain and dependencies are pinned. The first run requires internet access and local storage for the Lean packages. The repository omits build caches.

## Verification record

The [full run](verification/20261217T132016.102233Z/result.json) passed 4,106 Lake jobs and 21 Python checks. All 867 distinct reported declarations use only standard axioms. [Lake log](verification/20261217T132016.102233Z/lake.log) · [Module guide](docs/modules.md) · [Check tracker](docs/module-tracker.md)

The pinned external Wiener dependency emits warnings for three unfinished declarations. The audited results show no dependence on those placeholders. The checks apply to the Lean declarations and their stated hypotheses. Finite tests do not verify asymptotic estimates.

To check source fingerprints run `python tools/modules.py status`. Run `python tools/modules.py verify M14` for the prime multiplier module or `python tools/modules.py verify` for the full library. Git is configured through .gitattributes to preserve the exact input bytes across platforms.

## Attribution

Jordyn Wood. *Isolated least multipliers in the Erdős–Straus equation*. Research software and working notes, 2026. [Repository](https://github.com/murcury6/erdos-straus-lean) · [Citation metadata](CITATION.cff)

This project used AI assistance for mathematical exploration, drafting, programming and Lean formalization. The written extensions are research proposals. No claim of publication priority is made.
