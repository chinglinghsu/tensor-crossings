# Tensor crossings via multispecies fermions

[![Reproduce](https://github.com/chinglinghsu/tensor-crossings/actions/workflows/check.yml/badge.svg)](https://github.com/chinglinghsu/tensor-crossings/actions/workflows/check.yml)

Reproducibility materials for Ching-Ling Hsu, *Polynomial Cancellation for Tensor Crossings via Multispecies Fermions*, version 0.7. Corollary 2 now uses 101 in place of 250 for the square-root correction.

## Finite calculations

From the repository root, use Python 3.9 or newer with the standard library. On Windows, Python 3.12.10 took about 10 seconds on an Intel Core i3-9100F for the original seven cases and auxiliary checks. Run without optimization so that assertions remain active.

```sh
python verify.py > actual.csv 2> actual.txt
diff -u results.csv actual.csv
diff -u checks.txt actual.txt
```

The seven rows reproduce Table 1. The program computes the two operator orders separately, checks the inverse and target, and computes ranks and squared Frobenius norms exactly. Only K is rounded. The auxiliary output includes the five-label test and the first integer cutoffs for which the rank guarantee improves on the trivial bound with all nonempty first-wire labels. These large-cutoff computations count states only. The seven small cases test the algebra, not asymptotic optimality.

## Conditional formalization

With Lean 4.29.0 on PATH, run the following commands. The source imports only Init.

```sh
cd LeanCheck
lean Crossing.lean
python check.py
```

The second command checks the source. The Python driver additionally inspects dependencies for 22 declarations and requires three deliberately incorrect variants to fail. See [assumptions and notation](LeanCheck/README.md) and the [sample transcript](LeanCheck/verification.txt). The proofs cover selected implications given the grouped expansion, coefficient bounds and analytic inputs. They do not formalize the fermionic identity or prove the full theorem end to end.

## Reproducibility

GitHub Actions reruns both checks on pushes and pull requests. The Lean release archive is checked against its SHA-256 digest before extraction. Python and Lean sources were developed with assistance from OpenAI ChatGPT and Codex.
