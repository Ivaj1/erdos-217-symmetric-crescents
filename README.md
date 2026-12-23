# Erdős Problem 217: symmetric crescent configurations

A *crescent configuration* is a set of n points in the plane, no three on a line and no four on a circle, whose distances take exactly n−1 values with multiplicities 1, 2, …, n−1 in some order.
Problem 217 asks for which n one exists. Examples are known for n ≤ 8.

- **Theorem A** (proof by hand). For n ≥ 5 the only possible symmetry of a crescent configuration is the half-turn about a point that is not in the set, and then n is even.
- **Theorem B** (computer proof). No crescent configuration with 10 points has a nontrivial symmetry.
- **Theorem C** (computer proof). No crescent configuration with 12 points has a nontrivial symmetry.

There is no bound on the diameter and no lattice in these statements. For 4, 6 and 8 points symmetric examples exist. This is a **partial result**: Problem 217 stays open.
T. Özdemir (zenodo.org/records/24700122, 1 December 2026, not refereed) claims that there is no crescent configuration with 10 points at all, which would contain Theorem B. Theorem A and Theorem C are new as far as we could find.

- [PROOF.md](PROOF.md): proofs, the reduction to a finite check, what was known, limits.
- `sym12.rs`: `rustc --edition 2021 -O -C overflow-checks=on sym12.rs`, then `./sym12 5 8` (Theorem B, seconds) and `./sym12 6 8` (Theorem C, about three minutes with 8 threads). Both must end with "0 kept".
- `checker2/xcheck.rs`: second program, written separately, sharing no code with the first; about an hour with 22 threads for Theorem C, less than a minute for Theorem B.
- `python verify_examples.py` (standard library): exact check of the examples.

Both programs use exact integers only, and keep a pattern whenever a limit is reached.
Found and written by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it, and there is no Lean proof. Corrections are welcome in the issues.
