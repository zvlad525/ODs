# ODs

Lean 4 proofs of nonexistence results for orthogonal designs.

An orthogonal design OD(n; s_1, ..., s_u) is an n × n matrix D with entries 0, ±x_1, ..., ±x_u,
where the x_i are commuting variables, such that D Dᵀ = (s_1 x_1² + ... + s_u x_u²) I.
Writing D = x_1 M_1 + ... + x_u M_u, this is the same as a list of integer matrices M_1, ..., M_u with
entries in {0, 1, -1} and pairwise disjoint supports, such that M_i M_iᵀ = s_i I and
M_i M_jᵀ + M_j M_iᵀ = 0 for i ≠ j. In Lean this is the structure `IsOD n u s M`, defined in
[`OD2/Statement.lean`](OD2/Statement.lean) and [`OD3/Statement.lean`](OD3/Statement.lean).

Below, 1_m stands for m ones. The numbers s and t are positive integers, and x and y are integers
(0 is allowed).

## Orders of designs

| Theorem | Statement |
| --- | --- |
| [`od111123_sixteen_dvd_isOD`](ODs/StatementAll.lean#L45-L47) | If an OD(n; 1, 1, 1, 1, 2, 3) exists, then 16 divides n. |
| [`od11111123_thirtytwo_dvd_isOD`](ODs/StatementAll.lean#L50-L52) | If an OD(n; 1_6, 2, 3) exists, then 32 divides n. |
| [`thm7b_full`](ODs/StatementAll.lean#L55-L61) | If an OD(n; 1_m, 2, 3) exists, where m ≥ 2, and m ≤ 11 or m ≡ 0, 1, 2, 3, 7 (mod 8), then 2^(⌊m/2⌋+2) divides n. |
| [`thm5`](OD3/Statement.lean#L54-L62) | If an OD(n; 1_6, 2, t) exists and a prime ≡ 7 (mod 8), or primes ≡ 3 and ≡ 5 (mod 8), divide t to an odd exact power, then 32 divides n. |
| [`no_od_56_11111122`](OD2/Statement.lean#L99-L101) | There is no OD(56; 1_6, 2, 2). |

## Conditions on the weights

| Theorem | Design | Condition |
| --- | --- | --- |
| [`od_1111112t_mod4`](OD2/Statement.lean#L85-L88) | OD(n; 1_5, 2, t), n ≡ 8 (mod 16) | t ≡ 0 or 1 (mod 4) |
| [`od_1111112t_x2_8y2`](OD2/Statement.lean#L112-L122) | OD(n; 1_5, 2, t), n ≡ 8 (mod 16) | t = x² + 8y² (see the remark below) |
| [`thm6_a`](OD3/Statement.lean#L109-L113) | OD(n; 1_7, t), n ≡ 16 (mod 32) | t = x² + y² or x² + 2y² |
| [`thm6_b`](OD3/Statement.lean#L120-L124) | OD(n; 1_8, t), n ≡ 16 (mod 32) | t is a square or twice a square |
| [`thm6_d`](OD3/Statement.lean#L142-L146) | OD(n; 1_8, t), n ≡ 32 (mod 64) | t = x² + y² or x² + 2y² |
| [`thm6_c`](OD3/Statement.lean#L131-L135) | OD(n; 1_9, t), n ≡ 32 (mod 64) | t is a square or twice a square |
| [`b_oct_a, b_oct_b, b_oct_c, b_oct_d`](OD3/Statement.lean#L153-L200) | the last four types with 8q more ones, orders times 16^q | the same conditions |
| [`sevenst`](OD3/Statement.lean#L209-L216) | OD(n; 1_7, s, t), n ≡ 16 (mod 32) | st is a square and s, t are sums of two squares, or st is twice a square and s, t are of the form x² + 2y² |
| [`eightst_0`](OD3/Statement.lean#L385-L392) | OD(n; 1_8, s, t), n ≡ 32 (mod 64) | st is a square or twice a square, and each of s, t is of the form x² + y² or x² + 2y² |

Remark: `od_1111112t_x2_8y2` has the classical necessary condition t = x² + 2y² as a hypothesis. By
the theory of Shapiro and Wolfe, a design of this type and order gives a rational 7 × 8 matrix P with
P Pᵀ = diag(1, 1, 1, 1, 1, 2, t). This step is taken from the literature and is not proved here. The
second step, that such a P exists only if t = x² + 2y², is [`alg5`](OD3/StatementRat2.lean#L76-L82). All the other theorems have no such
hypothesis.

## Rational families

A rational family of type (s_1, ..., s_u) and order n is a list of rational matrices that satisfy the
equations above, without the conditions on the entries and the supports.

| Theorem | Statement |
| --- | --- |
| [`cor_b_rat_a1`](OD3/StatementRat.lean#L216-L218) | There is a rational family of type (1, 1, 1, 1, 2, 3) and order 8. |
| [`od111123_sixteen_dvd_isOD`](ODs/StatementAll.lean#L45-L47) | There is no orthogonal design of this type in any order 8k, k odd. |
| [`rat_family_oct_7`](OD3/StatementRat.lean#L252-L256) | There is a rational family of type (1_(8q+7), 7) and order 16^(q+1). |
| [`no_od_oct_7`](OD3/Statement.lean#L291-L296) | There is no orthogonal design of this type in any order 16^(q+1) k, k odd. |
| [`rat_family_ladder_8q8`](OD3/StatementRat.lean#L266-L271) | There is a rational family of type (1_(8q+8), 2, 3) and order 2^(4q+5). |
| [`no_od_ladder_8q8`](OD3/Statement.lean#L313-L319) | There is no orthogonal design of this type in any order 2^(4q+5) k, k odd. |
| [`no_int_rat_family_1111111_7`](OD3/StatementRat2.lean#L69-L73) | There is no rational family of type (1_7, 7) with integer entries in any order 16k, k odd. |

So for a = 3 and for every a ≥ 4 with a ≡ 0 or 1 (mod 4) there are types for which the rational matrices
exist in order 2^a, but no orthogonal design exists in any order 2^a k with k odd. These are counterexamples to
the Asymptotic Sufficiency Conjecture of Eades.

## Building

The Lean version is in `lean-toolchain` and the Mathlib commit is in `lakefile.toml`.

```
lake exe cache get
lake build
lake env lean CheckAll.lean
```

The last command prints the axioms used by the main theorems. They are the three standard ones:
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` in the project.

## Layout

* `ODs/`: the types (1, 1, 1, 1, 2, 3) and (1_6, 2, 3), and the full statement for (1_m, 2, 3).
* `OD2/`: the type (1_5, 2, t) in the orders n ≡ 8 (mod 16).
* `OD3/`: the remaining types and the rational families.

The statements are in the files `Statement*.lean`. `ODs/Example.lean` and `ODs/ExampleSix.lean` show
that the hypotheses of the `ODs` statements can be met (in the orders 16 and 32), `CheckAll.lean`
prints the axioms, and the other files contain the proofs.
