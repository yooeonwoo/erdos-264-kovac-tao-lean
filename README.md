# Erdős Problem 264 in Lean 4

This project proves all four solved declarations about additive irrationality sequences in the pinned Formal Conjectures statement of Erdős Problem 264. A sequence qualifies if every admissible bounded integer perturbation gives an irrational sum of reciprocals. The pinned source marks the factorial question as open.

| Declaration in `Erdos264.erdos_264` | Result and proof |
| --- | --- |
| `parts.i` | The sequence $2^n$ fails the definition. Its first omitted squared reciprocal already gives a normalized tail of at least $1/4$, enough to apply the general negative theorem. |
| `variants.ko_tao_neg` | A positive lower bound on the normalized squared-reciprocal tail lets consecutive perturbation choices overlap. The achievable sums fill an interval containing a rational. |
| `variants.example` | For $2^{2^n}$, rationality would produce convergent integer-valued scaled tails. Their eventual constancy forces a recurrence incompatible with bounded integer perturbations. |
| `variants.ko_tao_pos` | When successive ratios tend to infinity, each rational tail has at most one admissible denominator sequence within a suitable range. Diagonalizing over rational tails and their starting indices gives a sequence asymptotic to the prescribed one. |

Kovač and Tao give the general negative and positive results as Theorems 2.5 and 2.7 in version 4. The Lean existence proof pairs deterministic diagonalization with the paper’s tail-uniqueness estimate. [On several irrationality problems for Ahmes series](https://arxiv.org/abs/2406.17593)

## Statements and verification

`Challenge.lean` contains the upstream definition and the four theorem statements with deliberate `sorry` placeholders. Their source is `FormalConjectures/ErdosProblems/264.lean` at commit `f606af160664c5a10952e9a957b100a1cd45bbeb`. The file `comparator.json` selects the four theorem names with `"definition_names": []`. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

`Solution.lean` imports the proofs in `Erdos264KovacTao/`. To build and replay them with the pinned toolchain, run

```sh
lake build
lake env leanchecker Solution
```

With a local checkout of Formal Conjectures, run `python3 scripts/check-upstream.py /path/to/formal-conjectures` to compare the declaration text. Run `bash scripts/verify-comparator.sh` on Linux with Bubblewrap. To reproduce the local three-kernel check on macOS, run

```sh
bash scripts/verify-comparator.sh --inadvisably-no-sandbox > .lake/verification.txt 2>&1
```

Eonwoo Yoo (yooeonwoo) is the author and maintainer. The project uses the Apache-2.0 license.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
