import OD4.Cell.A2
import OD4.Cell.Defs

/-!
# Lemma A for linear maps

`a 0, ..., a (r-1)` are maps of a rational space `V` that anticommute in pairs and have the square
`-1` (`Cl a r`), `r = 8 q + 3` or `r = 8 q + 5`, and `U` is a subspace that they map into itself.

* `half_dvd`: `d` divides `2 dim U`.
* `dvd_of_three`: if a map `X` of `U` with `X ^ 2 = -3` anticommutes with the `a i`, then `d`
  divides `dim U`.
* `dvd_of_pair`: the same for a map `M` with `M ^ 2 = -1` if there is a map `t` with `t ^ 2 = -1`
  that commutes with `M` and with the `a i`.
* `irr`: if `2 dim U = d`, then `U` has no smaller nonzero subspace that the `a i` map into itself.
* `anti_zero`: if `2 dim U = d` and `r = 8 q + 3`, then no nonzero map of `U` anticommutes with the
  `a i`.
* `count_three`, `count_five`: at most 4 (at most 2) linearly independent maps `U' → U` anticommute
  with the `a i`, if `2 dim U = 2 dim U' = d`.
-/

open Module

namespace OD4.Cell

lemma dd_three (q : ℕ) : dd (8 * q + 3) = 8 * 16 ^ q := by
  have h : (8 * q + 3 + 3) / 2 = 3 + 4 * q := by omega
  unfold dd
  rw [h, pow_add, pow_mul]
  norm_num

lemma dd_five (q : ℕ) : dd (8 * q + 5) = 16 * 16 ^ q := by
  have h : (8 * q + 5 + 3) / 2 = 4 + 4 * q := by omega
  unfold dd
  rw [h, pow_add, pow_mul]
  norm_num

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {a : ℕ → Module.End ℚ V} {U : Submodule ℚ V}
  {r q : ℕ}

lemma apply_sq {Y : Module.End ℚ V} (hY : Y * Y = -1) (v : V) : Y (Y v) = -v :=
  LinearMap.congr_fun hY v

variable [FiniteDimensional ℚ V]

/-! ## `r = 8 q + 3` -/

section Three

lemma four_dvd_of_two (h : Cl a r) {i j : ℕ} (hi : i < r) (hj : j < r) (hij : i ≠ j)
    {W : Submodule ℚ V} (h0 : Stab W (a i)) (h1 : Stab W (a j)) : 4 ∣ finrank ℚ W := by
  refine four_dvd_finrank h0 h1 (-1) (-1) (fun v _ => ?_) (fun v _ => ?_)
    (fun v _ => apply_anti (h.2 i hi j hj hij) v) aniso_one
  · rw [apply_sq (h.1 i hi), neg_one_smul]
  · rw [apply_sq (h.1 j hj), neg_one_smul]

theorem dvd_three (h : Cl a (8 * q + 3)) (hU : ∀ i < 8 * q + 3, Stab U (a i)) :
    4 * 16 ^ q ∣ finrank ℚ U := by
  rw [core_finrank h hU q (by omega), mul_comm 4]
  exact Nat.mul_dvd_mul_left _ (four_dvd_of_two h (i := 8 * q) (j := 8 * q + 1) (by omega)
    (by omega) (by omega) (h.stab_core hU q (by omega) (by omega))
    (h.stab_core hU q (by omega) (by omega)))

theorem dvd_three' (h : Cl a (8 * q + 3)) (hU : ∀ i < 8 * q + 3, Stab U (a i))
    {X : Module.End ℚ V} (hX : Stab U X) (hXa : ∀ i < 8 * q + 3, X * a i = -(a i * X))
    (hinj : ∀ v ∈ U, X v = 0 → v = 0) : 8 * 16 ^ q ∣ finrank ℚ U := by
  have hx : Cl (fun i => a (8 * q + i)) 3 := h.shift (8 * q) 3 le_rfl
  have st : ∀ i < 3, Stab (core a U q) (a (8 * q + i)) := fun i hi =>
    h.stab_core hU q (by omega) (by omega)
  have stX : Stab (core a U q) X := hX.toCore (s := -1) (by norm_num) q fun i hi =>
    SC.of_anti (hXa i (by omega))
  have hXx : ∀ i < 3, SC (-1) X ((fun i => a (8 * q + i)) i) := fun i hi =>
    SC.of_anti (hXa _ (by omega))
  have e := half (((st 0 (by norm_num)).mul (st 1 (by norm_num))).mul (st 2 (by norm_num))) stX
    (hx.sq3 (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    ((sc3_of hXx (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)).congr
      (t := -1) (by norm_num)).anti
    fun v hv => hinj v (core_le _ _ _ hv)
  have c0 := ((hx.sc3 (x := 0) (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have c1 := ((hx.sc3 (x := 1) (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).congr (t := 1) (by decide)).comm
  have h4 := four_dvd_of_two hx (i := 0) (j := 1) (by norm_num) (by norm_num) (by norm_num)
    ((st 0 (by norm_num)).fix c0) ((st 1 (by norm_num)).fix c1)
  rw [core_finrank h hU q (by omega), e]
  obtain ⟨k, hk⟩ := h4
  rw [hk]
  exact ⟨k, by ring⟩

end Three

/-! ## `r = 8 q + 5` -/

section Five

/-- the product of `a (8 q), a (8 q + 1), a (8 q + 2)` -/
def s1 (a : ℕ → Module.End ℚ V) (q : ℕ) : Module.End ℚ V :=
  a (8 * q + 0) * a (8 * q + 1) * a (8 * q + 2)

/-- the product of `a (8 q), a (8 q + 3), a (8 q + 4)` -/
def s2 (a : ℕ → Module.End ℚ V) (q : ℕ) : Module.End ℚ V :=
  a (8 * q + 0) * a (8 * q + 3) * a (8 * q + 4)

/-- the product of `a (8 q), ..., a (8 q + 4)` -/
def JJ (a : ℕ → Module.End ℚ V) (q : ℕ) : Module.End ℚ V :=
  s1 a q * (a (8 * q + 3) * a (8 * q + 4))

/-- the space on which `s1` and `s2` are the identity -/
def W1 (a : ℕ → Module.End ℚ V) (U : Submodule ℚ V) (q : ℕ) : Submodule ℚ V :=
  fixS (fixS (core a U q) (s1 a q)) (s2 a q)

variable (h : Cl a (8 * q + 5))

include h

omit [FiniteDimensional ℚ V] in
lemma last5 : Cl (fun i => a (8 * q + i)) 5 := h.shift (8 * q) 5 le_rfl

omit [FiniteDimensional ℚ V] in
lemma sc_s1 {i : ℕ} (hi : i < 5) :
    SC (ep i 0 * ep i 1 * ep i 2) (a (8 * q + i)) (s1 a q) :=
  (last5 h).sc3 (x := i) (i := 0) (j := 1) (k := 2) hi (by norm_num) (by norm_num) (by norm_num)

omit [FiniteDimensional ℚ V] in
lemma sc_s2 {i : ℕ} (hi : i < 5) :
    SC (ep i 0 * ep i 3 * ep i 4) (a (8 * q + i)) (s2 a q) :=
  (last5 h).sc3 (x := i) (i := 0) (j := 3) (k := 4) hi (by norm_num) (by norm_num) (by norm_num)

omit [FiniteDimensional ℚ V] in
lemma s1_sq : s1 a q * s1 a q = 1 :=
  (last5 h).sq3 (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

omit [FiniteDimensional ℚ V] in
lemma s2_sq : s2 a q * s2 a q = 1 :=
  (last5 h).sq3 (i := 0) (j := 3) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

omit [FiniteDimensional ℚ V] in
lemma s2_s1 : s2 a q * s1 a q = s1 a q * s2 a q :=
  ((((sc_s1 h (i := 0) (by norm_num)).mul_left (sc_s1 h (i := 3) (by norm_num))).mul_left
    (sc_s1 h (i := 4) (by norm_num))).congr (t := 1) (by decide)).comm

omit [FiniteDimensional ℚ V] in
/-- `JJ` commutes with the last five maps -/
lemma sc_JJ {i : ℕ} (hi : i < 5) : SC 1 (JJ a q) (a (8 * q + i)) := by
  have h1 := (sc_s1 h hi).mul_right (((last5 h).sc hi (show 3 < 5 by norm_num)).mul_right
    ((last5 h).sc hi (show 4 < 5 by norm_num)))
  have h2 : ep i 0 * ep i 1 * ep i 2 * (ep i 3 * ep i 4) = 1 := by
    interval_cases i <;> decide
  exact (h1.congr h2).symm (by norm_num)

omit [FiniteDimensional ℚ V] in
lemma JJ_s1 : JJ a q * s1 a q = s1 a q * JJ a q :=
  ((((sc_JJ h (i := 0) (by norm_num)).mul_right (sc_JJ h (i := 1) (by norm_num))).mul_right
    (sc_JJ h (i := 2) (by norm_num))).congr (t := 1) (by norm_num)).comm

omit [FiniteDimensional ℚ V] in
lemma JJ_s2 : JJ a q * s2 a q = s2 a q * JJ a q :=
  ((((sc_JJ h (i := 0) (by norm_num)).mul_right (sc_JJ h (i := 3) (by norm_num))).mul_right
    (sc_JJ h (i := 4) (by norm_num))).congr (t := 1) (by norm_num)).comm

omit [FiniteDimensional ℚ V] in
lemma JJ_sq : JJ a q * JJ a q = -1 := by
  have h3 : SC (-1) (s1 a q) (a (8 * q + 3)) :=
    ((sc_s1 h (i := 3) (by norm_num)).congr (t := -1) (by decide)).symm (by norm_num)
  have h4 : SC (-1) (s1 a q) (a (8 * q + 4)) :=
    ((sc_s1 h (i := 4) (by norm_num)).congr (t := -1) (by decide)).symm (by norm_num)
  have h5 := ((h3.mul_right h4).congr (t := 1) (by norm_num)).comm
  unfold JJ
  rw [sq_comm h5, s1_sq h, sq_anti (h.1 _ (by omega)) (h.1 _ (by omega))
    (h.2 _ (by omega) _ (by omega) (by omega)), one_mul]

theorem rank_W1 (hU : ∀ i < 8 * q + 5, Stab U (a i)) :
    finrank ℚ U = 16 ^ q * (4 * finrank ℚ (W1 a U q)) := by
  have st : ∀ i < 5, Stab (core a U q) (a (8 * q + i)) := fun i hi =>
    h.stab_core hU q (by omega) (by omega)
  have e1 := half (((st 0 (by norm_num)).mul (st 1 (by norm_num))).mul (st 2 (by norm_num)))
    (st 3 (by norm_num)) (s1_sq h)
    ((sc_s1 h (i := 3) (by norm_num)).congr (t := -1) (by decide)).anti
    fun v _ => inj_of_sq_neg_one (h.1 _ (by omega)) v
  have e2 := half
    ((((st 0 (by norm_num)).mul (st 3 (by norm_num))).mul (st 4 (by norm_num))).fix (s2_s1 h))
    ((st 1 (by norm_num)).fix ((sc_s1 h (i := 1) (by norm_num)).congr (t := 1) (by decide)).comm)
    (s2_sq h)
    ((sc_s2 h (i := 1) (by norm_num)).congr (t := -1) (by decide)).anti
    fun v _ => inj_of_sq_neg_one (h.1 _ (by omega)) v
  have e0 := core_finrank h hU q (by omega)
  have e3 : finrank ℚ (core a U q) = 4 * finrank ℚ (W1 a U q) := by
    have e2' : finrank ℚ (fixS (core a U q) (s1 a q)) = 2 * finrank ℚ (W1 a U q) := e2
    have e1' : finrank ℚ (core a U q) = 2 * finrank ℚ (fixS (core a U q) (s1 a q)) := e1
    omega
  rw [e0, e3]

omit [FiniteDimensional ℚ V] in
lemma stab_JJ (hU : ∀ i < 8 * q + 5, Stab U (a i)) : Stab (W1 a U q) (JJ a q) := by
  have st : ∀ i < 5, Stab (core a U q) (a (8 * q + i)) := fun i hi =>
    h.stab_core hU q (by omega) (by omega)
  have h1 : Stab (core a U q) (JJ a q) :=
    (((st 0 (by norm_num)).mul (st 1 (by norm_num))).mul (st 2 (by norm_num))).mul
      ((st 3 (by norm_num)).mul (st 4 (by norm_num)))
  exact (h1.fix (JJ_s1 h)).fix (JJ_s2 h)

theorem dvd_five (hU : ∀ i < 8 * q + 5, Stab U (a i)) : 8 * 16 ^ q ∣ finrank ℚ U := by
  obtain ⟨k, hk⟩ := even_finrank (stab_JJ h hU) fun v _ => apply_sq (JJ_sq h) v
  rw [rank_W1 h hU, hk]
  exact ⟨k, by ring⟩

/-! ### A map `X` that anticommutes with all `a i` -/

variable {X : Module.End ℚ V} (hXa : ∀ i < 8 * q + 5, X * a i = -(a i * X))

include hXa

omit [FiniteDimensional ℚ V] in
/-- the map `a (8 q + 1) a (8 q + 3) X` commutes with `s1` and `s2` -/
lemma pp_comm : (a (8 * q + 1) * a (8 * q + 3) * X) * s1 a q =
      s1 a q * (a (8 * q + 1) * a (8 * q + 3) * X) ∧
    (a (8 * q + 1) * a (8 * q + 3) * X) * s2 a q =
      s2 a q * (a (8 * q + 1) * a (8 * q + 3) * X) := by
  have hXx : ∀ i < 5, SC (-1) X ((fun i => a (8 * q + i)) i) := fun i hi =>
    SC.of_anti (hXa _ (by omega))
  have t1 := sc3_of hXx (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)
  have t2 := sc3_of hXx (i := 0) (j := 3) (k := 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨((((sc_s1 h (i := 1) (by norm_num)).mul_left (sc_s1 h (i := 3) (by norm_num))).mul_left
      t1).congr (t := 1) (by decide)).comm,
    ((((sc_s2 h (i := 1) (by norm_num)).mul_left (sc_s2 h (i := 3) (by norm_num))).mul_left
      t2).congr (t := 1) (by decide)).comm⟩

omit [FiniteDimensional ℚ V] in
lemma pp_map {U' : Submodule ℚ V} (hU : ∀ i < 8 * q + 5, Stab U (a i))
    (hX : ∀ v ∈ U', X v ∈ U) :
    ∀ v ∈ W1 a U' q, (a (8 * q + 1) * a (8 * q + 3) * X) v ∈ W1 a U q := by
  have hc : ∀ v ∈ core a U' q, (a (8 * q + 1) * a (8 * q + 3) * X) v ∈ core a U q := by
    intro v hv
    have h1 := core_map (s := -1) (by norm_num) hX q
      (fun i hi => SC.of_anti (hXa i (by omega))) v hv
    exact h.stab_core hU q (i := 8 * q + 1) (by omega) (by omega) _
      (h.stab_core hU q (i := 8 * q + 3) (by omega) (by omega) _ h1)
  exact fixS_map (fixS_map hc (pp_comm h hXa).1) (pp_comm h hXa).2

omit [FiniteDimensional ℚ V] in
lemma pp_sq : (a (8 * q + 1) * a (8 * q + 3) * X) * (a (8 * q + 1) * a (8 * q + 3) * X) =
    -(X * X) := by
  have h1 : SC (-1) X (a (8 * q + 1)) := SC.of_anti (hXa _ (by omega))
  have h3 : SC (-1) X (a (8 * q + 3)) := SC.of_anti (hXa _ (by omega))
  have h5 := ((h1.mul_right h3).congr (t := 1) (by norm_num)).comm
  rw [sq_comm h5.symm, sq_anti (h.1 _ (by omega)) (h.1 _ (by omega))
    (h.2 _ (by omega) _ (by omega) (by omega)), neg_one_mul]

omit [FiniteDimensional ℚ V] in
lemma JJ_pp : JJ a q * (a (8 * q + 1) * a (8 * q + 3) * X) =
    -((a (8 * q + 1) * a (8 * q + 3) * X) * JJ a q) := by
  have hXx : ∀ i < 5, SC (-1) X ((fun i => a (8 * q + i)) i) := fun i hi =>
    SC.of_anti (hXa _ (by omega))
  have t1 := (sc3_of hXx (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num)
    (by norm_num)).mul_right ((hXx 3 (by norm_num)).mul_right (hXx 4 (by norm_num)))
  have t2 : SC (-1) (JJ a q) X := (t1.congr (t := -1) (by norm_num)).symm (by norm_num)
  exact ((((sc_JJ h (i := 1) (by norm_num)).mul_right (sc_JJ h (i := 3) (by norm_num))).mul_right
    t2).congr (t := -1) (by norm_num)).anti

theorem dvd_five_three (hU : ∀ i < 8 * q + 5, Stab U (a i)) (hX : Stab U X)
    (hXX : X * X = (-3 : ℚ) • 1) : 16 * 16 ^ q ∣ finrank ℚ U := by
  have hp := pp_sq h hXa
  rw [hXX] at hp
  obtain ⟨k, hk⟩ := four_dvd_finrank (stab_JJ h hU) (pp_map h hXa hU hX) (-1) 3
    (fun v _ => by rw [apply_sq (JJ_sq h), neg_one_smul])
    (fun v _ => by
      have := LinearMap.congr_fun hp v
      rw [Module.End.mul_apply] at this
      rw [this]
      simp)
    (fun v _ => apply_anti (JJ_pp h hXa) v) aniso_three
  rw [rank_W1 h hU, hk]
  exact ⟨k, by ring⟩

theorem dvd_five_pair (hU : ∀ i < 8 * q + 5, Stab U (a i)) (hX : Stab U X)
    (hXX : X * X = -1) {t : Module.End ℚ V} (ht : Stab U t)
    (hta : ∀ i < 8 * q + 5, t * a i = a i * t) (htX : t * X = X * t) (htt : t * t = -1) :
    16 * 16 ^ q ∣ finrank ℚ U := by
  have hp := pp_sq h hXa
  rw [hXX, neg_neg] at hp
  have hJ := stab_JJ h hU
  have e := half (pp_map h hXa hU hX) hJ hp (JJ_pp h hXa)
    fun v _ => inj_of_sq_neg_one (JJ_sq h) v
  have hta' : ∀ i < 5, SC 1 t (a (8 * q + i)) := fun i hi => SC.of_comm (hta _ (by omega))
  have t1 := ((((hta' 0 (by norm_num)).mul_right (hta' 1 (by norm_num))).mul_right
    (hta' 2 (by norm_num))).congr (t := 1) (by norm_num)).comm
  have t2 := ((((hta' 0 (by norm_num)).mul_right (hta' 3 (by norm_num))).mul_right
    (hta' 4 (by norm_num))).congr (t := 1) (by norm_num)).comm
  have t3 := ((((hta' 1 (by norm_num)).mul_right (hta' 3 (by norm_num))).mul_right
    (SC.of_comm htX)).congr (t := 1) (by norm_num)).comm
  have stt : Stab (core a U q) t := ht.toCore (s := 1) (by norm_num) q fun i hi =>
    SC.of_comm (hta i (by omega))
  obtain ⟨k, hk⟩ := even_finrank (((stt.fix t1).fix t2).fix t3) fun v _ => apply_sq htt v
  rw [rank_W1 h hU, e]
  have hk' : finrank ℚ (fixS (W1 a U q) (a (8 * q + 1) * a (8 * q + 3) * X)) = 2 * k := hk
  rw [hk']
  exact ⟨k, by ring⟩

end Five

/-! ## The statements for both cases -/

lemma cases_r (hr : r % 8 = 3 ∨ r % 8 = 5) : ∃ q, r = 8 * q + 3 ∨ r = 8 * q + 5 :=
  ⟨r / 8, by omega⟩

theorem half_dvd (hr : r % 8 = 3 ∨ r % 8 = 5) (h : Cl a r) (hU : ∀ i < r, Stab U (a i)) :
    dd r ∣ 2 * finrank ℚ U := by
  obtain ⟨q, rfl | rfl⟩ := cases_r hr
  · obtain ⟨k, hk⟩ := dvd_three h hU
    rw [dd_three, hk]; exact ⟨k, by ring⟩
  · obtain ⟨k, hk⟩ := dvd_five h hU
    rw [dd_five, hk]; exact ⟨k, by ring⟩

theorem dvd_of_three (hr : r % 8 = 3 ∨ r % 8 = 5) (h : Cl a r) (hU : ∀ i < r, Stab U (a i))
    {X : Module.End ℚ V} (hX : Stab U X) (hXa : ∀ i < r, X * a i = -(a i * X))
    (hXX : X * X = (-3 : ℚ) • 1) : dd r ∣ finrank ℚ U := by
  obtain ⟨q, rfl | rfl⟩ := cases_r hr
  · rw [dd_three]
    exact dvd_three' h hU hX hXa fun v _ => inj_of_sq (by norm_num) hXX v
  · rw [dd_five]
    exact dvd_five_three h hXa hU hX hXX

theorem dvd_of_pair (hr : r % 8 = 3 ∨ r % 8 = 5) (h : Cl a r) (hU : ∀ i < r, Stab U (a i))
    {M t : Module.End ℚ V} (hM : Stab U M) (hMa : ∀ i < r, M * a i = -(a i * M))
    (hMM : M * M = -1) (ht : Stab U t) (hta : ∀ i < r, t * a i = a i * t) (htM : t * M = M * t)
    (htt : t * t = -1) : dd r ∣ finrank ℚ U := by
  obtain ⟨q, rfl | rfl⟩ := cases_r hr
  · rw [dd_three]
    exact dvd_three' h hU hM hMa fun v _ => inj_of_sq_neg_one hMM v
  · rw [dd_five]
    exact dvd_five_pair h hMa hU hM hMM ht hta htM htt

/-- if `2 dim U = d`, then `U` has no smaller nonzero subspace that the `a i` map into itself -/
theorem irr (hr : r % 8 = 3 ∨ r % 8 = 5) (h : Cl a r) (hd : 2 * finrank ℚ U = dd r)
    {K : Submodule ℚ V} (hKU : K ≤ U) (hK : ∀ i < r, Stab K (a i)) (hK0 : K ≠ ⊥) : K = U := by
  apply Submodule.eq_of_le_of_finrank_le hKU
  have h1 := half_dvd hr h hK
  have h2 : 0 < finrank ℚ K := by
    rw [Nat.pos_iff_ne_zero]
    exact fun h0 => hK0 (Submodule.finrank_eq_zero.1 h0)
  have h3 := Nat.le_of_dvd (by omega) h1
  omega

omit [FiniteDimensional ℚ V] in
/-- the vectors of `U` that a map kills form a subspace that the `a i` respect -/
lemma stab_ker (hU : ∀ i < r, Stab U (a i)) {X : Module.End ℚ V}
    (hXa : ∀ i < r, X * a i = -(a i * X)) :
    ∀ i < r, Stab (U ⊓ LinearMap.ker X) (a i) := by
  intro i hi v hv
  refine ⟨hU i hi v hv.1, ?_⟩
  have h0 : X v = 0 := hv.2
  show X (a i v) = 0
  rw [apply_anti (hXa i hi), h0, map_zero, neg_zero]

theorem anti_zero (hr : r % 8 = 3) (h : Cl a r) (hU : ∀ i < r, Stab U (a i))
    (hd : 2 * finrank ℚ U = dd r) {X : Module.End ℚ V} (hX : Stab U X)
    (hXa : ∀ i < r, X * a i = -(a i * X)) : ∀ v ∈ U, X v = 0 := by
  by_cases hK : U ⊓ LinearMap.ker X = ⊥
  · exfalso
    obtain ⟨q, rfl⟩ : ∃ q, r = 8 * q + 3 := ⟨r / 8, by omega⟩
    have hinj : ∀ v ∈ U, X v = 0 → v = 0 := by
      intro v hv h0
      have : v ∈ U ⊓ LinearMap.ker X := ⟨hv, h0⟩
      rwa [hK, Submodule.mem_bot] at this
    have h1 := dvd_three' h hU hX hXa hinj
    rw [dd_three] at hd
    have hp : 0 < 16 ^ q := by positivity
    have h2 := Nat.le_of_dvd (by omega) h1
    omega
  · have hKU := irr (Or.inl hr) h hd inf_le_left (stab_ker hU hXa) hK
    intro v hv
    rw [← hKU] at hv
    exact hv.2

/-! ## Counting maps -/

section Count

variable {κ : Type*} [Fintype κ]

/-- `|κ|` maps from `U'` that anticommute with the `a i` and are linearly independent: their values
at one vector are linearly independent. -/
theorem count_aux {U' T : Submodule ℚ V} (hU' : ∀ i < r, Stab U' (a i))
    (hirr : ∀ K : Submodule ℚ V, K ≤ U' → (∀ i < r, Stab K (a i)) → K ≠ ⊥ → K = U')
    {X : κ → Module.End ℚ V} (hXa : ∀ k, ∀ i < r, X k * a i = -(a i * X k))
    {y : Module.End ℚ V} (hy : ∀ v, y v = 0 → v = 0) {w : V} (hw : w ∈ U') (hw0 : w ≠ 0)
    (hT : ∀ k, y (X k w) ∈ T)
    (hind : ∀ c : κ → ℚ, (∀ u ∈ U', ∑ k, c k • X k u = 0) → c = 0) :
    Fintype.card κ ≤ finrank ℚ T := by
  by_contra hlt
  push Not at hlt
  let Φ : (κ → ℚ) →ₗ[ℚ] T :=
    ∑ k, (LinearMap.proj k : (κ → ℚ) →ₗ[ℚ] ℚ).smulRight (⟨y (X k w), hT k⟩ : T)
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) (by
    rw [Module.finrank_fintype_fun_eq_card]; exact hlt)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  apply hc0
  let Z : Module.End ℚ V := ∑ k, c k • X k
  have hZ : ∀ u, Z u = ∑ k, c k • X k u := by
    intro u
    simp only [Z, LinearMap.sum_apply, LinearMap.smul_apply]
  have hZw : Z w = 0 := by
    apply hy
    have h1 : ((Φ c : T) : V) = 0 := by
      rw [LinearMap.mem_ker.1 hc]; rfl
    simp only [Φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [hZ, map_sum]
    simp only [map_smul]
    exact h1
  have hZa : ∀ i < r, Z * a i = -(a i * Z) := by
    intro i hi
    simp only [Z, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hXa _ i hi,
      smul_neg, Finset.sum_neg_distrib]
  have hK := hirr (U' ⊓ LinearMap.ker Z) inf_le_left (stab_ker hU' hZa) (by
    intro h0
    have : w ∈ U' ⊓ LinearMap.ker Z := ⟨hw, hZw⟩
    rw [h0, Submodule.mem_bot] at this
    exact hw0 this)
  apply hind
  intro u hu
  rw [← hK] at hu
  rw [← hZ]
  exact hu.2

variable {U' : Submodule ℚ V} (hU : ∀ i < r, Stab U (a i)) (hU' : ∀ i < r, Stab U' (a i))
  (hd : 2 * finrank ℚ U = dd r) (hd' : 2 * finrank ℚ U' = dd r)
  {X : κ → Module.End ℚ V} (hXa : ∀ k, ∀ i < r, X k * a i = -(a i * X k))
  (hXU : ∀ k, ∀ v ∈ U', X k v ∈ U)
  (hind : ∀ c : κ → ℚ, (∀ u ∈ U', ∑ k, c k • X k u = 0) → c = 0)

include hU hU' hd hd' hXa hXU hind

theorem count_three (hr : r % 8 = 3) (h : Cl a r) : Fintype.card κ ≤ 4 := by
  have hirr := fun K hKU hK hK0 => irr (K := K) (Or.inl hr) h hd' hKU hK hK0
  obtain ⟨q, rfl⟩ : ∃ q, r = 8 * q + 3 := ⟨r / 8, by omega⟩
  have hp : 0 < 16 ^ q := by positivity
  have e := core_finrank h hU q (by omega)
  have e' := core_finrank h hU' q (by omega)
  rw [dd_three] at hd hd'
  have f : finrank ℚ (core a U q) = 4 := by
    apply Nat.eq_of_mul_eq_mul_left hp; omega
  have f' : finrank ℚ (core a U' q) = 4 := by
    apply Nat.eq_of_mul_eq_mul_left hp; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := core a U' q) (by
    intro h0; rw [h0, finrank_bot] at f'; omega)
  rw [← f]
  exact count_aux hU' hirr hXa (y := 1) (fun v hv => hv) (core_le _ _ _ hw) hw0
    (fun k => core_map (s := -1) (by norm_num) (hXU k) q
      (fun i hi => SC.of_anti (hXa k i (by omega))) w hw) hind

theorem count_five (hr : r % 8 = 5) (h : Cl a r) : Fintype.card κ ≤ 2 := by
  have hirr := fun K hKU hK hK0 => irr (K := K) (Or.inr hr) h hd' hKU hK hK0
  obtain ⟨q, rfl⟩ : ∃ q, r = 8 * q + 5 := ⟨r / 8, by omega⟩
  have hp : 0 < 16 ^ q := by positivity
  have e := rank_W1 h hU
  have e' := rank_W1 h hU'
  rw [dd_five] at hd hd'
  have f : finrank ℚ (W1 a U q) = 2 := by
    apply Nat.eq_of_mul_eq_mul_left hp; linarith
  have f' : finrank ℚ (W1 a U' q) = 2 := by
    apply Nat.eq_of_mul_eq_mul_left hp; linarith
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W1 a U' q) (by
    intro h0; rw [h0, finrank_bot] at f'; omega)
  rw [← f]
  refine count_aux hU' hirr hXa (y := a (8 * q + 1) * a (8 * q + 3)) ?_
    (core_le _ _ _ (fixS_le _ _ (fixS_le _ _ hw))) hw0
    (fun k => pp_map h (hXa k) hU (hXU k) w hw) hind
  exact inj_of_sq_neg_one (sq_anti (h.1 _ (by omega)) (h.1 _ (by omega))
    (h.2 _ (by omega) _ (by omega) (by omega)))

end Count

end OD4.Cell
