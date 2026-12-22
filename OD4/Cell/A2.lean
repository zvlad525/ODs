import OD4.Cell.A1

/-!
# Lemma A, second tools: signs of products, and the reduction by eight maps

* `SC s X u`: `X u = s u X` (used with `s = 1` or `s = -1`). `Cl a r`: the elements
  `a 0, ..., a (r-1)` of a ring anticommute in pairs and have the square `-1`.
* `fix4 U b`: the vectors of `U` that four commuting products of four of the maps `b 0, ..., b 7`
  fix. `block8`: `dim U = 16 dim (fix4 U b)`.
* `core a U q`: this is done for `a 0, ..., a (8 q - 1)` in groups of eight.
  `core_finrank`: `dim U = 16 ^ q dim (core a U q)`. `core_map`: a map that commutes with all these
  `a i`, or anticommutes with all of them, respects the spaces `core`.
-/

open Module

namespace OD4.Cell

/-! ## Signs -/

section Signs

variable {R : Type*} [Ring R]

/-- `X u = s u X` -/
def SC (s : ℤ) (X u : R) : Prop := X * u = s • (u * X)

lemma SC.congr {s t : ℤ} {X u : R} (h : SC s X u) (hst : s = t) : SC t X u := hst ▸ h

lemma SC.mul_right {s t : ℤ} {X u v : R} (h : SC s X u) (h' : SC t X v) :
    SC (s * t) X (u * v) := by
  unfold SC at *
  rw [← mul_assoc, h, smul_mul_assoc, mul_assoc, h', mul_smul_comm, smul_smul, mul_assoc]

lemma SC.mul_left {s t : ℤ} {X Y u : R} (h : SC s X u) (h' : SC t Y u) :
    SC (s * t) (X * Y) u := by
  unfold SC at *
  rw [mul_assoc, h', mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul, mul_assoc,
    mul_comm t s]

lemma SC.symm {s : ℤ} (hs : s * s = 1) {X u : R} (h : SC s X u) : SC s u X := by
  unfold SC at *
  rw [h, smul_smul, hs, one_smul]

lemma SC.comm {X u : R} (h : SC 1 X u) : X * u = u * X := by
  unfold SC at h; rwa [one_smul] at h

lemma SC.anti {X u : R} (h : SC (-1) X u) : X * u = -(u * X) := by
  unfold SC at h; rwa [neg_one_smul] at h

lemma SC.of_comm {X u : R} (h : X * u = u * X) : SC 1 X u := by
  unfold SC; rw [one_smul, h]

lemma SC.of_anti {X u : R} (h : X * u = -(u * X)) : SC (-1) X u := by
  unfold SC; rw [neg_one_smul, h]

/-- the elements `a 0, ..., a (r-1)` anticommute in pairs and have the square `-1` -/
def Cl (a : ℕ → R) (r : ℕ) : Prop :=
  (∀ i < r, a i * a i = -1) ∧ ∀ i < r, ∀ j < r, i ≠ j → a i * a j = -(a j * a i)

/-- the sign between `a i` and `a j` -/
def ep (i j : ℕ) : ℤ := if i = j then 1 else -1

lemma Cl.mono {a : ℕ → R} {r r' : ℕ} (h : Cl a r) (hr : r' ≤ r) : Cl a r' :=
  ⟨fun i hi => h.1 i (by omega), fun i hi j hj => h.2 i (by omega) j (by omega)⟩

lemma Cl.shift {a : ℕ → R} {r : ℕ} (h : Cl a r) (o r' : ℕ) (hr : o + r' ≤ r) :
    Cl (fun i => a (o + i)) r' :=
  ⟨fun i hi => h.1 (o + i) (by omega), fun i hi j hj hij =>
    h.2 (o + i) (by omega) (o + j) (by omega) (by omega)⟩

lemma Cl.sc {a : ℕ → R} {r : ℕ} (h : Cl a r) {i j : ℕ} (hi : i < r) (hj : j < r) :
    SC (ep i j) (a i) (a j) := by
  unfold ep
  split_ifs with hij
  · subst hij; exact SC.of_comm rfl
  · exact SC.of_anti (h.2 i hi j hj hij)

lemma sq_anti {x y : R} (hx : x * x = -1) (hy : y * y = -1) (h : x * y = -(y * x)) :
    (x * y) * (x * y) = -1 := by
  have h' : y * x = -(x * y) := by rw [h, neg_neg]
  rw [mul_assoc, ← mul_assoc y, h', neg_mul, mul_neg, mul_assoc x y, hy, ← mul_assoc, hx]
  simp

lemma sq_comm {x y : R} (h : x * y = y * x) : (x * y) * (x * y) = (x * x) * (y * y) := by
  rw [mul_assoc, ← mul_assoc y, ← h, mul_assoc x y, ← mul_assoc x x]

variable {b : ℕ → R} {n : ℕ}

/-- the sign between `b x` and a product of three `b i` -/
lemma Cl.sc3 (h : Cl b n) {x i j k : ℕ} (hx : x < n) (hi : i < n) (hj : j < n) (hk : k < n) :
    SC (ep x i * ep x j * ep x k) (b x) (b i * b j * b k) :=
  ((h.sc hx hi).mul_right (h.sc hx hj)).mul_right (h.sc hx hk)

/-- the sign between `b x` and a product of four `b i` -/
lemma Cl.sc4 (h : Cl b n) {x i j k l : ℕ} (hx : x < n) (hi : i < n) (hj : j < n) (hk : k < n)
    (hl : l < n) :
    SC (ep x i * ep x j * ep x k * ep x l) (b x) (b i * b j * b k * b l) :=
  (h.sc3 hx hi hj hk).mul_right (h.sc hx hl)

lemma sc3_of {X : R} {s : ℤ} (hX : ∀ i < n, SC s X (b i)) {i j k : ℕ} (hi : i < n) (hj : j < n)
    (hk : k < n) : SC (s * s * s) X (b i * b j * b k) :=
  ((hX i hi).mul_right (hX j hj)).mul_right (hX k hk)

lemma sc4_of {X : R} {s : ℤ} (hs : s * s = 1) (hX : ∀ i < n, SC s X (b i)) {i j k l : ℕ}
    (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n) : SC 1 X (b i * b j * b k * b l) :=
  (((hX i hi).mul_right (hX j hj)).mul_right (hX k hk) |>.mul_right (hX l hl)).congr (by
    rw [hs, one_mul, hs])

/-- a product of three different `b i` has the square `1` -/
lemma Cl.sq3 (h : Cl b n) {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : (b i * b j * b k) * (b i * b j * b k) = 1 := by
  have h1 : SC (ep i j * ep i k) (b i) (b j * b k) := (h.sc hi hj).mul_right (h.sc hi hk)
  have h2 := (h1.congr (t := 1) (by simp [ep, hij, hik])).comm
  rw [mul_assoc (b i), sq_comm h2, h.1 i hi, sq_anti (h.1 j hj) (h.1 k hk) (h.2 j hj k hk hjk)]
  simp

/-- a product of four different `b i` has the square `1` -/
lemma Cl.sq4 (h : Cl b n) {i j k l : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (b i * b j * b k * b l) * (b i * b j * b k * b l) = 1 := by
  have h1 : SC (ep i k * ep j k) (b i * b j) (b k) := (h.sc hi hk).mul_left (h.sc hj hk)
  have h2 : SC (ep i l * ep j l) (b i * b j) (b l) := (h.sc hi hl).mul_left (h.sc hj hl)
  have h3 := ((h1.mul_right h2).congr (t := 1) (by simp [ep, hik, hjk, hil, hjl])).comm
  rw [mul_assoc (b i * b j), sq_comm h3, sq_anti (h.1 i hi) (h.1 j hj) (h.2 i hi j hj hij),
    sq_anti (h.1 k hk) (h.1 l hl) (h.2 k hk l hl hkl)]
  simp

/-- the sign between two products of four -/
lemma Cl.sc44 (h : Cl b n) {i j k l i' j' k' l' : ℕ} (hi : i < n) (hj : j < n) (hk : k < n)
    (hl : l < n) (hi' : i' < n) (hj' : j' < n) (hk' : k' < n) (hl' : l' < n) :
    SC ((ep i i' * ep i j' * ep i k' * ep i l') * (ep j i' * ep j j' * ep j k' * ep j l') *
      (ep k i' * ep k j' * ep k k' * ep k l') * (ep l i' * ep l j' * ep l k' * ep l l'))
      (b i * b j * b k * b l) (b i' * b j' * b k' * b l') :=
  (((h.sc4 hi hi' hj' hk' hl').mul_left (h.sc4 hj hi' hj' hk' hl')).mul_left
    (h.sc4 hk hi' hj' hk' hl')).mul_left (h.sc4 hl hi' hj' hk' hl')

end Signs

/-! ## Eight maps -/

section Eight

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- the vectors of `U` that four commuting products of four of the `b i` fix -/
def fix4 (U : Submodule ℚ V) (b : ℕ → Module.End ℚ V) : Submodule ℚ V :=
  fixS (fixS (fixS (fixS U (b 0 * b 1 * b 2 * b 7)) (b 0 * b 3 * b 4 * b 7))
    (b 1 * b 3 * b 5 * b 7)) (b 0 * b 1 * b 3 * b 6)

lemma fix4_le (U : Submodule ℚ V) (b : ℕ → Module.End ℚ V) : fix4 U b ≤ U :=
  (fixS_le _ _).trans ((fixS_le _ _).trans ((fixS_le _ _).trans (fixS_le _ _)))

lemma fixS_map {U U' : Submodule ℚ V} {X P : Module.End ℚ V} (hX : ∀ v ∈ U, X v ∈ U')
    (h : X * P = P * X) : ∀ v ∈ fixS U P, X v ∈ fixS U' P := by
  intro v hv
  rw [mem_fixS] at hv ⊢
  exact ⟨hX v hv.1, by rw [← apply_comm h, hv.2]⟩

lemma fix4_map {U U' : Submodule ℚ V} {b : ℕ → Module.End ℚ V} {X : Module.End ℚ V} {s : ℤ}
    (hs : s * s = 1) (hX : ∀ v ∈ U, X v ∈ U') (h : ∀ i < 8, SC s X (b i)) :
    ∀ v ∈ fix4 U b, X v ∈ fix4 U' b :=
  fixS_map (fixS_map (fixS_map (fixS_map hX
    (sc4_of hs h (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comm)
    (sc4_of hs h (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comm)
    (sc4_of hs h (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comm)
    (sc4_of hs h (by norm_num) (by norm_num) (by norm_num) (by norm_num)).comm

lemma inj_of_sq {Y : Module.End ℚ V} {c : ℚ} (hc : c ≠ 0) (hY : Y * Y = c • 1) :
    ∀ v, Y v = 0 → v = 0 := by
  intro v hv
  have h := LinearMap.congr_fun hY v
  rw [Module.End.mul_apply, hv, map_zero, LinearMap.smul_apply, Module.End.one_apply] at h
  exact (smul_eq_zero.1 h.symm).resolve_left hc

lemma inj_of_sq_neg_one {Y : Module.End ℚ V} (hY : Y * Y = -1) : ∀ v, Y v = 0 → v = 0 :=
  inj_of_sq (c := -1) (by norm_num) (by rw [hY]; simp)

variable [FiniteDimensional ℚ V]

theorem block8 {U : Submodule ℚ V} {b : ℕ → Module.End ℚ V} (h : Cl b 8)
    (hU : ∀ i < 8, Stab U (b i)) : finrank ℚ U = 16 * finrank ℚ (fix4 U b) := by
  have st4 : ∀ {W : Submodule ℚ V} {i j k l : ℕ}, Stab W (b i) → Stab W (b j) → Stab W (b k) →
      Stab W (b l) → Stab W (b i * b j * b k * b l) :=
    fun hi hj hk hl => ((hi.mul hj).mul hk).mul hl
  have u0 := hU 0 (by norm_num)
  have u1 := hU 1 (by norm_num)
  have u2 := hU 2 (by norm_num)
  have u3 := hU 3 (by norm_num)
  have u4 := hU 4 (by norm_num)
  have u5 := hU 5 (by norm_num)
  have u6 := hU 6 (by norm_num)
  have u7 := hU 7 (by norm_num)
  have inj : ∀ i < 8, ∀ W : Submodule ℚ V, ∀ v ∈ W, b i v = 0 → v = 0 :=
    fun i hi W v _ => inj_of_sq_neg_one (h.1 i hi) v
  -- the first product
  have e1 := half (st4 u0 u1 u2 u7) u2
    (h.sq4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    ((h.sc4 (x := 2) (i := 0) (j := 1) (k := 2) (l := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).congr (by decide)).anti (inj 2 (by norm_num) U)
  -- the second product
  have c21 := ((h.sc44 (i := 0) (j := 3) (k := 4) (l := 7) (i' := 0) (j' := 1) (k' := 2) (l' := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have c41 := ((h.sc4 (x := 4) (i := 0) (j := 1) (k := 2) (l := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have e2 := half ((st4 u0 u3 u4 u7).fix c21) (u4.fix c41)
    (h.sq4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    ((h.sc4 (x := 4) (i := 0) (j := 3) (k := 4) (l := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).congr (by decide)).anti (inj 4 (by norm_num) _)
  -- the third product
  have c31 := ((h.sc44 (i := 1) (j := 3) (k := 5) (l := 7) (i' := 0) (j' := 1) (k' := 2) (l' := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have c32 := ((h.sc44 (i := 1) (j := 3) (k := 5) (l := 7) (i' := 0) (j' := 3) (k' := 4) (l' := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have c51 := ((h.sc4 (x := 5) (i := 0) (j := 1) (k := 2) (l := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have c52 := ((h.sc4 (x := 5) (i := 0) (j := 3) (k := 4) (l := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have e3 := half (((st4 u1 u3 u5 u7).fix c31).fix c32) ((u5.fix c51).fix c52)
    (h.sq4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    ((h.sc4 (x := 5) (i := 1) (j := 3) (k := 5) (l := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).congr (by decide)).anti (inj 5 (by norm_num) _)
  -- the fourth product
  have d1 := ((h.sc44 (i := 0) (j := 1) (k := 3) (l := 6) (i' := 0) (j' := 1) (k' := 2) (l' := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have d2 := ((h.sc44 (i := 0) (j := 1) (k := 3) (l := 6) (i' := 0) (j' := 3) (k' := 4) (l' := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have d3 := ((h.sc44 (i := 0) (j := 1) (k := 3) (l := 6) (i' := 1) (j' := 3) (k' := 5) (l' := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have c61 := ((h.sc4 (x := 6) (i := 0) (j := 1) (k := 2) (l := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have c62 := ((h.sc4 (x := 6) (i := 0) (j := 3) (k := 4) (l := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have c63 := ((h.sc4 (x := 6) (i := 1) (j := 3) (k := 5) (l := 7) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have e4 := half ((((st4 u0 u1 u3 u6).fix d1).fix d2).fix d3) (((u6.fix c61).fix c62).fix c63)
    (h.sq4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    ((h.sc4 (x := 6) (i := 0) (j := 1) (k := 3) (l := 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).congr (by decide)).anti (inj 6 (by norm_num) _)
  unfold fix4
  omega

/-- the reduction for the first `8 q` maps -/
def core (a : ℕ → Module.End ℚ V) (U : Submodule ℚ V) : ℕ → Submodule ℚ V
  | 0 => U
  | q + 1 => fix4 (core a U q) (fun i => a (8 * q + i))

omit [FiniteDimensional ℚ V] in
lemma core_le (a : ℕ → Module.End ℚ V) (U : Submodule ℚ V) (q : ℕ) : core a U q ≤ U := by
  induction q with
  | zero => exact le_rfl
  | succ q ih => exact (fix4_le _ _).trans ih

omit [FiniteDimensional ℚ V] in
/-- a map that commutes with the `a i`, or anticommutes with them, respects the spaces `core` -/
lemma core_map {a : ℕ → Module.End ℚ V} {U U' : Submodule ℚ V} {X : Module.End ℚ V} {s : ℤ}
    (hs : s * s = 1) (hX : ∀ v ∈ U, X v ∈ U') (q : ℕ) (h : ∀ i < 8 * q, SC s X (a i)) :
    ∀ v ∈ core a U q, X v ∈ core a U' q := by
  induction q with
  | zero => exact hX
  | succ q ih =>
    exact fix4_map hs (ih fun i hi => h i (by omega)) fun i hi => h (8 * q + i) (by omega)

omit [FiniteDimensional ℚ V] in
lemma Stab.toCore {a : ℕ → Module.End ℚ V} {U : Submodule ℚ V} {X : Module.End ℚ V} {s : ℤ}
    (hs : s * s = 1) (hX : Stab U X) (q : ℕ) (h : ∀ i < 8 * q, SC s X (a i)) :
    Stab (core a U q) X := core_map hs hX q h

omit [FiniteDimensional ℚ V] in
/-- the later `a i` map the space `core` into itself -/
lemma Cl.stab_core {a : ℕ → Module.End ℚ V} {U : Submodule ℚ V} {r : ℕ} (h : Cl a r)
    (hU : ∀ i < r, Stab U (a i)) (q : ℕ) {i : ℕ} (hi : 8 * q ≤ i) (hir : i < r) :
    Stab (core a U q) (a i) :=
  (hU i hir).toCore (s := -1) (by norm_num) q fun j hj =>
    SC.of_anti (h.2 i hir j (by omega) (by omega))

theorem core_finrank {a : ℕ → Module.End ℚ V} {U : Submodule ℚ V} {r : ℕ} (h : Cl a r)
    (hU : ∀ i < r, Stab U (a i)) (q : ℕ) (hq : 8 * q ≤ r) :
    finrank ℚ U = 16 ^ q * finrank ℚ (core a U q) := by
  induction q with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ q ih =>
    have h1 := block8 (U := core a U q) (h.shift (8 * q) 8 (by omega)) fun i hi =>
      h.stab_core hU q (by omega) (by omega)
    rw [ih (by omega), h1, pow_succ, mul_assoc]
    rfl

end Eight

end OD4.Cell
