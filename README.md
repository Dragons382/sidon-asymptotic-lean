# Sharp asymptotics for Sidon sets in Lean 4

**Humza Anwar (Dragons382)**

This AI-assisted formalization establishes the classical theorem $h(N)\sim\sqrt N$, where $h(N)$ is the maximum cardinality of a Sidon subset of $\{1,\ldots,N\}$.

## Results

- `E30.window_bound`: the Erdős–Turán window-counting inequality.
- `E30.ruzsa_le`: for prime p and N ≥ p(p−1), h(N) ≥ p−1.
- `E30.erdos_30_variants_singer`: the eventual lower bound with leading constant 1, obtained via Ruzsa's construction rather than Singer's.
- `E30.erdos_30_variants_isEquivalent_sqrt`: full asymptotic equivalence.

The upper bound uses a second-moment argument; the lower bound combines a finite-field construction, the Chinese remainder theorem, and primes in multiplicative intervals.

## Reproduction

Run `bash verify.sh` on a system with git, elan and Perl. The script clones PrimeNumberTheoremAnd into `~/.euclid/sidon`, checks out commit `471f10c8164d59ed782680c5cd5d884e632e43c9`, obtains its Mathlib cache and builds the required modules. It writes and checks the embedded copy of `Sidon30.lean`. The original runner is preserved; inspect both printed axiom lists, not just the green banner. Initial setup may require several GB and substantial time.

The author's local run reported both final declarations depending only on `propext`, `Classical.choice`, and `Quot.sound`, with a seven-second check after setup. An independent replay has not yet been performed for this repository.

## Scope and provenance

This formalizes a classical theorem, not a solution to the still-open main Erdős Problem 30 concerning the finer error term. The definitions and target statements are adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/30.lean). The external dependency is [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd). Upstream integration, licensing review, and formalization priority remain to be established. No first-ever claim is made.
