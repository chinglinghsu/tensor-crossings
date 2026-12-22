# Conditional Lean certificates for tensor crossings

Companion to Ching-Ling Hsu, *Polynomial Cancellation for Tensor Crossings via Multispecies Fermions*, v0.7. The near-threshold bound now uses 101 instead of 250.

## Reproduce

Use Lean 4.29.0. The source imports only Init. From the extracted directory run

    lean Crossing.lean

For the automated dependency checks and three negative controls run

    python check.py

Python 3.9 or later with the standard library suffices. A path to the Lean executable can be supplied as the first argument. With elan the included lean-toolchain selects the version. No mathlib, Lake project or manuscript files are needed. The example transcript verification.txt records the Windows run. Platform and newline differences can affect the displayed hash.

## Scope

Each theorem is universally quantified over its explicit hypotheses. The ordered-field calculations use Lean.Grind.Field with an order. Products encode squares, and denominators are cleared. The file neither constructs real logarithms nor derives their analytic estimates. The following dictionary describes the intended specialization.

* Section 3. Write D = D_b(2H), E = D_b(H). RankCert witnesses a list of integer outer products. slotCount counts a Cartesian product of three ranges of length 2H and one of length D. normalize distributes a finite left linear combination over the supplied expansion and restricts the indices. Apply finiteBranch once per cut. It bounds the number of factors and the sum of squares on a supplied list of length d^4. Use a complete enumeration of the entries in the application. No theorem about a library matrix-rank function is used.
* fieldBound combines the assumed combinatorial and coefficient bounds. weighted, rawEntry and finalEntry control the absolute value of finite sums. The bounds on total coefficient mass and inverse row mass are inputs. frobBound operates on natural numbers. normCost takes the two squared norm inequalities in an ordered field, with d positive, M = 2^(34H) E D, and K d = u + v. Identifying the sum of squares with a real squared Frobenius norm is external.
* Section 4. In stateBudget, L = ln D_b(H). In widthBudget and uniform, s = sqrt n, x = b^2/n, y = b/n, w = b times the additive energy error divided by n, u = log2 D_b(2H), p = log2(8H^3), c = sqrt 2, r = log2 R, k = log2 K. cutoff checks the numerical margin for Hb/n^2. margins verifies rational endpoint comparisons by integer arithmetic. The enclosing intervals, entropy estimate, analytic error bounds and logarithmic transformations remain inputs.
* Corollary 2. threshold converts n >= 256 and epsilon^2 n >= 10000 to the square-root conditions. choose and fixed use e = epsilon and q = sqrt epsilon with 0 <= q <= 1. The two floor inequalities must be supplied. near uses a = n^(1/4), m = n^(3/4), m = a^3, a >= 20 and m <= b <= m+1. These theorems transfer numerical bounds for a given witness. They do not construct the witness or prove the existence of an integer rounding operation.
* The Wick identity, mode and state counting arguments leading to the expansion, integrality of the Pascal inverse, identification of the target, partition function estimates, analytic specialization and postselection model are outside this verification. No claim about optimality follows.

The script checks every reported dependency against propext, Classical.choice and Quot.sound. It also checks that Lean rejects temporary changes to the slot count, the near-threshold coefficient (101 to 99) and one numerical margin. The malformed copies are never used to prove a result.
