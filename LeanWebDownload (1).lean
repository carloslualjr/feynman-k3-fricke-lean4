import Mathlib.Tactic
import Mathlib.Data.Rat.Defs

/-!
# Suavidade (Δ > 0) e Torção Máxima Z/2Z × Z/6Z no Diagrama Sunrise Pitagórico

Para qualquer tripla pitagórica não degenerada X² + Y² = Z² sobre ℚ (X, Y, Z ≠ 0),
com massas m₁ = Z - X, m₂ = Y, m₃ = Z e fatia cinemática t = m₁² + m₂² - m₃²:
  1. O discriminante quártico da cúbica de Symanzik fatora identicamente como
     Δ = 2¹² · 3³ · X⁶ Y⁴ Z⁶ (Z - X)⁴ (2Z - X)² (Z - 2X)²;
  2. Como √3 ∉ ℚ, tem-se estritamente Δ > 0 (curva elíptica suave com 3 raízes reais);
  3. Os 6 pontos de fronteira do triângulo de Feynman satisfazem as 7 fatorações
     exatas de retas tangentes e cordas que geram a torção Z/2Z × Z/6Z (ordem 12).
-/

/-- Segundo polinômio de Symanzik homogeneizado (cúbica planar em P²). -/
def symanzikF (a b c t x y z : ℚ) : ℚ :=
  (a * x + b * y + c * z) * (x * y + y * z + z * x) - t * x * y * z

/-- Discriminante quártico Δ = 4 I³ - J² associado à cúbica de Symanzik. -/
def symanzikDelta (a b c t : ℚ) : ℚ :=
  let sk := a + b + c - t
  let c4 := a ^ 2
  let c3 := 2 * a * sk - 4 * a * b
  let c2 := sk ^ 2 + 2 * a * c - 4 * b * (a + c)
  let c1 := 2 * c * sk - 4 * b * c
  let c0 := c ^ 2
  let I := 12 * c4 * c0 - 3 * c3 * c1 + c2 ^ 2
  let J := 72 * c4 * c2 * c0 + 9 * c3 * c2 * c1 - 27 * c4 * c1 ^ 2 - 27 * c0 * c3 ^ 2 - 2 * c2 ^ 3
  4 * I ^ 3 - J ^ 2

-- ============================================================================
-- PARTE 1: IRRACIONALIDADE DE √3 (DESCENSO INFINITO AUTOCONTIDO)
-- ============================================================================

theorem no_nat_sq_eq_three_mul_sq : ∀ b a : ℕ, b ≠ 0 → a ^ 2 ≠ 3 * b ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hb h
    set k := a / 3
    set r := a % 3
    have ha : a = 3 * k + r := (Nat.div_add_mod a 3).symm
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · have ha0 : a = 3 * k := by omega
      have hb2 : b ^ 2 = 3 * k ^ 2 := by
        have h3 : 3 * b ^ 2 = 3 * (3 * k ^ 2) := by rw [← h, ha0]; ring
        omega
      have hk0 : k ≠ 0 := by
        intro hk
        have hb0 : b * b = 0 := by
          have h1 : b ^ 2 = b * b := by ring
          rw [← h1, hb2, hk]; ring
        rcases Nat.mul_eq_zero.mp hb0 with h0 | h0 <;> exact hb h0
      have hkb : k < b := by
        by_contra hnot
        have hle : b ≤ k := Nat.le_of_not_lt hnot
        have hsq : b * b ≤ k * k := Nat.mul_le_mul hle hle
        have hkpos : 0 < k * k :=
          Nat.mul_pos (Nat.pos_of_ne_zero hk0) (Nat.pos_of_ne_zero hk0)
        have hb2' : b * b = 3 * (k * k) := by
          have h1 : b ^ 2 = b * b := by ring
          have h2 : k ^ 2 = k * k := by ring
          rw [← h1, ← h2]
          exact hb2
        omega
      exact ih k hkb b hk0 hb2
    · have ha1 : a = 3 * k + 1 := by omega
      have h1 : 3 * b ^ 2 = 3 * (3 * k ^ 2 + 2 * k) + 1 := by rw [← h, ha1]; ring
      omega
    · have ha2 : a = 3 * k + 2 := by omega
      have h2 : 3 * b ^ 2 = 3 * (3 * k ^ 2 + 4 * k + 1) + 1 := by rw [← h, ha2]; ring
      omega

theorem rat_sq_ne_three (q : ℚ) : q ^ 2 ≠ 3 := by
  intro hq
  have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hq2 : (q.num : ℚ) ^ 2 = 3 * (q.den : ℚ) ^ 2 := by
    rw [← hmul]
    linear_combination (q.den : ℚ) ^ 2 * hq
  have hint : (q.num : ℤ) ^ 2 = 3 * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hq2
  set a := q.num.natAbs
  have h_eq : q.num = (a : ℤ) ∨ q.num = -(a : ℤ) := Int.natAbs_eq q.num
  have h1 : (a : ℤ) ^ 2 = q.num ^ 2 := by
    rcases h_eq with h | h
    · rw [h]
    · rw [h]; ring
  have hnat_int : (a : ℤ) ^ 2 = 3 * (q.den : ℤ) ^ 2 := h1.trans hint
  have hnat : a ^ 2 = 3 * q.den ^ 2 := by
    exact_mod_cast hnat_int
  exact no_nat_sq_eq_three_mul_sq q.den a q.den_nz hnat

-- ============================================================================
-- PARTE 2: FATORAÇÃO EXATA E POSITIVIDADE ESTRITA DO DISCRIMINANTE (Δ > 0)
-- ============================================================================

theorem pythagorean_discriminant_factorization (X Y Z : ℚ)
    (hpyth : X ^ 2 + Y ^ 2 = Z ^ 2) :
    symanzikDelta ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) ((Z - X) ^ 2 + Y ^ 2 - Z ^ 2) =
      2 ^ 12 * 3 ^ 3 * X ^ 6 * Y ^ 4 * Z ^ 6 * (Z - X) ^ 4 * (2 * Z - X) ^ 2 * (Z - 2 * X) ^ 2 := by
  have hY2 : Y ^ 2 = Z ^ 2 - X ^ 2 := by linear_combination hpyth
  have hY4 : Y ^ 4 = (Z ^ 2 - X ^ 2) ^ 2 := by
    rw [show Y ^ 4 = (Y ^ 2) ^ 2 by ring, hY2]
  unfold symanzikDelta
  dsimp only
  rw [hY4, hY2]
  ring

theorem pythagorean_discriminant_pos (X Y Z : ℚ)
    (hpyth : X ^ 2 + Y ^ 2 = Z ^ 2)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    0 < symanzikDelta ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) ((Z - X) ^ 2 + Y ^ 2 - Z ^ 2) := by
  rw [pythagorean_discriminant_factorization X Y Z hpyth]
  have hZX : Z - X ≠ 0 := by
    intro h0
    have hY2 : Y ^ 2 = 0 := by linear_combination hpyth + (Z + X) * h0
    have hYpos : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
    linarith
  have h2ZX : 2 * Z - X ≠ 0 := by
    intro h0
    have hsum : Y ^ 2 + 3 * Z ^ 2 = 0 := by linear_combination hpyth + (X + 2 * Z) * h0
    have hZ2 : 0 < Z ^ 2 := sq_pos_of_ne_zero hZ
    have hY2 : 0 ≤ Y ^ 2 := sq_nonneg Y
    linarith
  have hZ2X : Z - 2 * X ≠ 0 := by
    intro h0
    have hYsq : (Y / X) ^ 2 = 3 := by
      have h1 : Y ^ 2 = 3 * X ^ 2 := by linear_combination hpyth + (Z + 2 * X) * h0
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hX)]
      exact h1
    exact rat_sq_ne_three (Y / X) hYsq
  have hprod_ne :
      X ^ 3 * Y ^ 2 * Z ^ 3 * (Z - X) ^ 2 * (2 * Z - X) * (Z - 2 * X) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
    · exact pow_ne_zero 3 hX
    · exact pow_ne_zero 2 hY
    · exact pow_ne_zero 3 hZ
    · exact pow_ne_zero 2 hZX
    · exact h2ZX
    · exact hZ2X
  have hsq_pos :
      0 < (X ^ 3 * Y ^ 2 * Z ^ 3 * (Z - X) ^ 2 * (2 * Z - X) * (Z - 2 * X)) ^ 2 :=
    sq_pos_of_ne_zero hprod_ne
  have hrew :
      2 ^ 12 * 3 ^ 3 * X ^ 6 * Y ^ 4 * Z ^ 6 * (Z - X) ^ 4 * (2 * Z - X) ^ 2 * (Z - 2 * X) ^ 2 =
      (2 ^ 12 * 3 ^ 3 : ℚ) *
        (X ^ 3 * Y ^ 2 * Z ^ 3 * (Z - X) ^ 2 * (2 * Z - X) * (Z - 2 * X)) ^ 2 := by
    ring
  rw [hrew]
  exact mul_pos (by norm_num) hsq_pos

-- ============================================================================
-- PARTE 3: FATORAÇÕES DE TORÇÃO Z/2Z × Z/6Z DOS 6 PONTOS DE FRONTEIRA
-- ============================================================================

theorem pythagorean_mass_identity (X Y Z : ℚ) (hpyth : X ^ 2 + Y ^ 2 = Z ^ 2) :
    (Z - X) ^ 2 + Y ^ 2 = 2 * (Z - X) * Z := by
  linear_combination hpyth

theorem tangent_at_O_factorization (a b c x y : ℚ) :
    symanzikF a b c (a + b - c) x y (-y) = (b - c) * y ^ 2 * (x - y) := by
  unfold symanzikF; ring

theorem order2_V2_tangent_hits_W (a b c x y : ℚ) :
    symanzikF a b c (a + b - c) x y (-x) = (a - c) * x ^ 2 * (y - x) := by
  unfold symanzikF; ring

theorem order2_Q1_tangent_hits_W (a b c u v : ℚ) :
    symanzikF a b c (a + b - c) v (c * u + v) (-b * u - v) =
      (a + b - c) * (c - b) * u * v ^ 2 := by
  unfold symanzikF; ring

theorem order2_Q2_tangent_hits_W (a b c u v : ℚ) :
    symanzikF a b c (a + b - c) (c * u + v) v (-a * u - v) =
      (a + b - c) * (c - a) * u * v ^ 2 := by
  unfold symanzikF; ring

theorem order3_V3_tangent_factorization (m₁ m₃ b x z : ℚ)
    (hcond : m₁ ^ 2 + b = 2 * m₁ * m₃) :
    symanzikF (m₁ ^ 2) b (m₃ ^ 2) (m₁ ^ 2 + b - m₃ ^ 2) x (-x) z =
      2 * (m₁ - m₃) * x ^ 2 * (m₃ * z - m₁ * x) := by
  unfold symanzikF
  have hb : b = 2 * m₁ * m₃ - m₁ ^ 2 := by linear_combination hcond
  rw [hb]; ring

theorem order3_V3_chord_OT3_factorization (m₁ m₃ b x u : ℚ)
    (hcond : m₁ ^ 2 + b = 2 * m₁ * m₃) :
    symanzikF (m₁ ^ 2) b (m₃ ^ 2) (m₁ ^ 2 + b - m₃ ^ 2) x (-m₃ * u) (m₁ * u) =
      m₁ ^ 2 * (m₁ - m₃) * u * (x - m₃ * u) * (x + m₃ * u) := by
  unfold symanzikF
  have hb : b = 2 * m₁ * m₃ - m₁ ^ 2 := by linear_combination hcond
  rw [hb]; ring

theorem order3_V3_closure_hits_W (m₁ m₃ b x z : ℚ)
    (hcond : m₁ ^ 2 + b = 2 * m₁ * m₃) :
    symanzikF (m₁ ^ 2) b (m₃ ^ 2) (m₁ ^ 2 + b - m₃ ^ 2) x x z =
      2 * m₃ * x * (x + z) * (m₁ * x + m₃ * z) := by
  unfold symanzikF
  have hb : b = 2 * m₁ * m₃ - m₁ ^ 2 := by linear_combination hcond
  rw [hb]; ring

-- ============================================================================
-- TEOREMA PRINCIPAL CONSOLIDADO (SUAVIDADE Δ > 0 + TORÇÃO Z/2Z × Z/6Z)
-- ============================================================================

theorem pythagorean_sunrise_smooth_Z2xZ6_torsion (X Y Z x y z u v : ℚ)
    (hpyth : X ^ 2 + Y ^ 2 = Z ^ 2)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    let m₁ := Z - X
    let m₂ := Y
    let m₃ := Z
    let a := m₁ ^ 2
    let b := m₂ ^ 2
    let c := m₃ ^ 2
    let t := a + b - c
    0 < symanzikDelta a b c t ∧
    symanzikF a b c t x y (-y) = (b - c) * y ^ 2 * (x - y) ∧
    symanzikF a b c t x y (-x) = (a - c) * x ^ 2 * (y - x) ∧
    symanzikF a b c t v (c * u + v) (-b * u - v) = (a + b - c) * (c - b) * u * v ^ 2 ∧
    symanzikF a b c t (c * u + v) v (-a * u - v) = (a + b - c) * (c - a) * u * v ^ 2 ∧
    symanzikF a b c t x (-x) z = 2 * (m₁ - m₃) * x ^ 2 * (m₃ * z - m₁ * x) ∧
    symanzikF a b c t x (-m₃ * u) (m₁ * u) = m₁ ^ 2 * (m₁ - m₃) * u * (x - m₃ * u) * (x + m₃ * u) ∧
    symanzikF a b c t x x z = 2 * m₃ * x * (x + z) * (m₁ * x + m₃ * z) := by
  have hcond : (Z - X) ^ 2 + Y ^ 2 = 2 * (Z - X) * Z :=
    pythagorean_mass_identity X Y Z hpyth
  dsimp only
  exact ⟨
    pythagorean_discriminant_pos X Y Z hpyth hX hY hZ,
    tangent_at_O_factorization ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) x y,
    order2_V2_tangent_hits_W ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) x y,
    order2_Q1_tangent_hits_W ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) u v,
    order2_Q2_tangent_hits_W ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) u v,
    order3_V3_tangent_factorization (Z - X) Z (Y ^ 2) x z hcond,
    order3_V3_chord_OT3_factorization (Z - X) Z (Y ^ 2) x u hcond,
    order3_V3_closure_hits_W (Z - X) Z (Y ^ 2) x z hcond
  ⟩

#print axioms pythagorean_sunrise_smooth_Z2xZ6_torsion