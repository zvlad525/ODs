# ODs

Lean 4 proofs of nonexistence and existence results for orthogonal designs.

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

Remark: the theorem [`od_1111112t_form`](OD4/FiveQ/StatementForm.lean#L46-L48) has the same conclusion without any extra hypothesis. The
older `od_1111112t_x2_8y2` has the classical necessary condition t = x² + 2y² as a hypothesis. By
the theory of Shapiro and Wolfe, a design of this type and order gives a rational 7 × 8 matrix P with
P Pᵀ = diag(1, 1, 1, 1, 1, 2, t). This step is taken from the literature and is not proved here. The
second step, that such a P exists only if t = x² + 2y², is [`alg5`](OD3/StatementRat2.lean#L76-L82). All the other theorems have no such
hypothesis.

## Complete answers

Here q is any natural number and s, t are positive.

| Theorem | Type | Orders | A design exists in some such order with k odd if and only if |
| --- | --- | --- | --- |
| [`ladder_iff`](OD4/Cell/Statement.lean#L43-L46) | (1_m, 2, 3), m ≥ 2 | n | (all orders n) 2^(⌊m/2⌋+2) divides n |
| [`ones1_of_three_squares, ones1_not_4e8f7`](OD4/FiveQ/Complete.lean#L37-L47) | (1_(8q+1), t) | 4 · 16^q · k | t is a sum of three squares (see the remark below) |
| [`ones2`](OD4/FiveQ/Complete.lean#L52-L55) | (1_(8q+2), t) | 4 · 16^q · k | t = x² + y² |
| [`ones5`](OD4/FiveQ/Complete.lean#L58-L62) | (1_(8q+5), 2, t) | 8 · 16^q · k | t = x² + 8y² |
| [`ones6`](OD4/FiveQ/Complete.lean#L65-L68) | (1_(8q+6), t) | 8 · 16^q · k | t = x² + y² |
| [`ones7_eight`](OD4/FiveQ/Complete.lean#L71-L74) | (1_(8q+7), t) | 8 · 16^q · k | t is a square |
| [`ones7`](OD4/FiveQ/Complete.lean#L77-L80) | (1_(8q+7), t) | 16^(q+1) · k | t = x² + y² or x² + 2y² |
| [`ones8`](OD4/FiveQ/Complete.lean#L83-L86) | (1_(8q+8), t) | 16^(q+1) · k | t is a square or twice a square |
| [`ones8_double`](OD4/FiveQ/Complete.lean#L89-L93) | (1_(8q+8), t) | 2 · 16^(q+1) · k | t = x² + y² or x² + 2y² |
| [`ones9`](OD4/FiveQ/Complete.lean#L96-L100) | (1_(8q+9), t) | 2 · 16^(q+1) · k | t is a square or twice a square |
| [`eights_two`](OD4/EightTwo/Complete.lean#L21-L26) | (1_(8q+8), s, t) | 2 · 16^(q+1) · k | st is a square and s = x² + y², or st is twice a square and s = x² + 2y² |

If a design exists in one of these orders with k odd, then designs exist for all large k
([`odd_k_iff_large_k`](OD4/FiveQ/Complete.lean#L105-L107)). Remark: for (1_(8q+1), t) the two theorems say that a design exists if t is
a sum of three squares, and that none exists if t = 4^e (8f + 7). The classical theorem of Legendre, that every
positive integer is of exactly one of these two forms, is not proved here.

## Designs of order 4n with four or two variables

The Asymptotic Sufficiency Conjecture of Eades says that a type that satisfies the algebraic conditions exists in all
large orders 2^a k. For a = 2 it is proved here for the following types.

| Theorem | Types |
| --- | --- |
| [`eades_two_any`](OD4/Pairs/Statement.lean#L65-L68) | the product of two of the four weights is a square |
| [`eades_two_ratio_any`](OD4/Ratio/Statement.lean#L68-L72) | the product of two of the four weights is twice a square |
| [`eades_two_families`](OD4/Ratio/Statement2.lean#L81-L85) | the squarefree parts of the weights are, in some order, those of g(1, 5, 6, 30) or g(2, 3, 10, 15), for any g ≥ 1 |

The next designs exist in all orders 4n with n large, for all natural numbers g, m_1, ..., m_4.

| Theorem | Types |
| --- | --- |
| [`theorem_ratio3`](OD4/Ratio/Statement.lean#L104-L106) | (gN m_1², 3gN m_2², 2g m_3², 6g m_4²), N = x² + 3y² |
| [`theorem_family_2_3`](OD4/Ratio/Statement2.lean#L135-L137) | (2gN m_1², 3gN m_2², 2g m_3², 3g m_4²), N = 2x² + 3y² |
| [`theorem_family_1_5`](OD4/Ratio/Statement4.lean#L23-L25) | (gN m_1², 5gN m_2², g m_3², 5g m_4²), N = x² + 5y² |
| [`theorem_family_1_6`](OD4/Ratio/Statement5.lean#L23-L25) | (gN m_1², 6gN m_2², g m_3², 6g m_4²), N = 2x² + 3y² |
| [`theorem_family_1_6_2_3`](OD4/Ratio/Statement7.lean#L23-L25) | (2gN m_1², 3gN m_2², g m_3², 6g m_4²), N = x² + 6y² |
| [`theorem_1_3_14_42`](OD4/Ratio/Statement3.lean#L63-L64) | (g m_1², 3g m_2², 14g m_3², 42g m_4²) |
| [`theorem_1_3_26_78`](OD4/Ratio/Types26.lean#L19-L20) | (g m_1², 3g m_2², 26g m_3², 78g m_4²) |
| [`theorem_1_3_38_114`](OD4/Ratio/Types38.lean#L19-L20) | (g m_1², 3g m_2², 38g m_3², 114g m_4²) |
| [`theorem_1_3_62_186`](OD4/Ratio/Types62.lean#L19-L20) | (g m_1², 3g m_2², 62g m_3², 186g m_4²) |
| [`theorem_1_3_86_258`](OD4/Ratio/Types86.lean#L19-L20) | (g m_1², 3g m_2², 86g m_3², 258g m_4²) |
| [`theorem_1_3_146_438`](OD4/Ratio/Types146.lean#L19-L20) | (g m_1², 3g m_2², 146g m_3², 438g m_4²) |
| [`theorem_1_3_182_546`](OD4/Ratio/Types182.lean#L19-L20) | (g m_1², 3g m_2², 182g m_3², 546g m_4²) |
| [`theorem_1_3_222_666`](OD4/Ratio/Types222.lean#L19-L20) | (g m_1², 3g m_2², 222g m_3², 666g m_4²) |
| [`eades_table`](OD4/Ratio/Statement.lean#L137-L139) | (1, 2, 11, 22), (2, 3, 10, 15), (3, 8, 10, 15), (2, 6, 7, 21) |

[`hasWeak_quat`](OD4/Ratio/Statement3.lean#L26-L34) reduces the types (1, 3, s, 3s) to one row of four circulant matrices. Single designs:
[OD(52; 1, 5, 6, 30)](OD4/Ratio/Statement2.lean#L24-L24), [OD(60; 1, 3, 14, 42)](OD4/Ratio/Statement3.lean#L58-L58).

For two weights:

| Theorem | Types, in all orders 4n with n large |
| --- | --- |
| [`theorem_A`](OD4/Two/Statement.lean#L105-L108) | (g a m², g b k²), where one of a, b is 1, 2, 3, 5 or 6 and ab is a sum of three squares |
| [`theorem_B`](OD4/Two/Statement.lean#L122-L124) | (s, t), where st = x² + y² or st = x² + 2y² |
| [`small_sum`](OD4/Two/StatementSmall.lean#L13-L15) | (s, t), where s + t ≤ 85 and st is a sum of three squares |

## Ten variables, and full designs

| Theorem | Statement |
| --- | --- |
| [`ten_variables_od`](OD4/TenVar/Statement.lean#L34-L38) | If an OD(32k; s_1, ..., s_10) exists, k odd, and an odd prime p divides at most two of the weights, then the exponent of p in s_1 ⋯ s_10 is even. |
| [`two_weights_od`](OD4/TwoP/Statement.lean#L35-L39) | If an OD(32k; s_1, ..., s_10) exists, k odd, p is an odd prime, s_i = pr and s_j = ps (i ≠ j) with r, s not divisible by p, and p divides no other weight, then −rs is a square modulo p. |
| [`two_weights`](OD4/TwoP/Statement.lean#L23-L32) | The same for integer matrices X_l of order 32k with X_l X_lᵀ = c_l I and X_l X_mᵀ + X_m X_lᵀ = 0 for l ≠ m, without conditions on the entries. |
| [`three_weights_a_od`](OD4/TwoQ/Statement.lean#L52-L57) | The same if exactly three weights are divisible by p, s_i = pr, s_j = ps, s_m = p² t with r, s, t not divisible by p: then −rs is a square modulo p. |
| [`three_weights_b_od`](OD4/TwoQ/Statement.lean#L71-L76) | The same if s_i = pr, s_j = p² s, s_m = p² t: then −st is a square modulo p. |
| [`three_weights_a, three_weights_b`](OD4/TwoQ/Statement.lean#L26-L49) | The last two statements for integer matrices, as for `two_weights`. |
| [`no_od_of_excl`](OD4/TwoP/Statement.lean#L50-L53) | If two weights satisfy the hypotheses of `two_weights_od` for an odd prime p and −rs is not a square modulo p, then there is no OD of this type in any order 32k, k odd. |
| [`no_od_of_exclA, no_od_of_exclB`](OD4/TwoQ/Statement.lean#L99-L130) | The same for the two criteria with three weights. |
| [`no_od_seven_types`](OD4/TwoQ/Statement.lean#L155-L165) | There is no OD(32k; s), k odd, for s = (1,2,2,2,2,2,2,3,3,9), (1,2,2,2,2,3,3,4,4,9), (1,2,2,2,2,3,3,4,5,5), (1,2,2,2,3,3,4,5,5,5), (2,2,2,2,2,2,3,3,5,5), (2,2,2,2,2,2,3,3,7,7) or (2,2,2,2,3,3,4,4,5,5). |
| [`full_family_d`](OD4/Full/Statement2.lean#L36-L37) | There is an OD(8(2g+1); 2_4, (4g)_4), without zeros, for g = 2^a, 3 · 2^a and 5 · 2^a. |
| [`full_families`](OD4/Full/Statement.lean#L125-L128) | There are an OD(8(4g+3); 4, 4, 8, 8, (8g)_4) and an OD(8(4g+3); 6_4, (8g)_4), without zeros, for g = 2^a and 3 · 2^a. |
| [`od96`](OD4/EightTwo/Statement.lean#L34-L34) | There is an OD(96; 1_8, 3, 6). |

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

For every a ≥ 3 there is a type for which the algebraic conditions hold and the rational matrices exist in order 2^a, but no
orthogonal design exists in any order 2^a k with k odd ([`strongFalse_all`](OD4/Eades/Statement.lean#L155-L155)). So the Asymptotic Sufficiency
Conjecture of Eades is false for every a ≥ 3 ([`not_asymptoticSufficiency`](OD4/Eades/Statement.lean#L168-L168)). The types are (1_4, 2, 3)
for a = 3, and for q ≥ 0: (1_(8q+7), 7) for a = 4q + 4, (1_(8q+9), 3) for a = 4q + 5, (1_(8q+10), 3) for a = 4q + 6, and
(1_(8q+13), 2, 3) for a = 4q + 7.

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
* `OD3/`: the types with seven, eight and nine ones, and the rational families.
* `OD4/`: the complete answers, the conjecture of Eades for every a ≥ 3 and for a = 2, ten variables, and full designs.

The statements are in the files `Statement*.lean` and `Complete.lean`. `ODs/Example.lean` and `ODs/ExampleSix.lean` show
that the hypotheses of the `ODs` statements can be met (in the orders 16 and 32), `CheckAll.lean`
prints the axioms, and the other files contain the proofs.
