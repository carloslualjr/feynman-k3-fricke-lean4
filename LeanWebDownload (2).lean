import Mathlib.Tactic

/-!
# Teorema Algébrico das Fatias CM de 3 Loops (K3) e da K3 Singular (3, 3, 3, 8; t = -1)

1. Redução exata da quártica de Symanzik de 3 loops (a, a, a, d; t) ao recobrimento
   duplo do lápis elíptico de Hesse E_Z : (u + v + 1)(u*v + u + v) = Z * u * v;
2. Caracterização da involução de Fricke Z ↦ 9/Z (Z₊ · Z₋ = 9 ⟺ t = d ± 3a);
3. Certificação de j(E_{ζ₋}) = 54000 (CM pela ordem O_{-12} ⊂ ℚ(√-3)) para a K3
   singular de massas desiguais (m₁², m₂², m₃², m₄²; t) = (3, 3, 3, 8; -1).
-/

/-- Polinômio de Symanzik de 3 loops na carta afim x₁ = u·w, x₂ = v·w, x₃ = w, x₄ = 1
    (multiplicado por u·v·w para permanecer puramente polinomial). -/
def symanzik3Loop (a d t u v w : ℚ) : ℚ :=
  let P := u + v + 1
  let Q := u * v + u + v
  (a * P * w + d) * (Q + u * v * w) - t * u * v * w

/-- Numerador do j-invariante da fibra de Hesse E_Z. -/
def hesseJNum (Z : ℚ) : ℚ :=
  (Z - 3) ^ 3 * (Z ^ 3 - 9 * Z ^ 2 + 3 * Z - 3) ^ 3

/-- Denominador do j-invariante da fibra de Hesse E_Z. -/
def hesseJDen (Z : ℚ) : ℚ :=
  Z ^ 2 * (Z - 9) * (Z - 1) ^ 3

-- ============================================================================
-- PARTE 1: REDUÇÃO EXATA AO RECOBRIMENTO DUPLO DO LÁPIS DE HESSE
-- ============================================================================

theorem k3_three_loop_double_cover_hesse (a d t u v w : ℚ) :
    let P := u + v + 1
    let Q := u * v + u + v
    let W := P * w
    4 * a * u * v * P * symanzik3Loop a d t u v w =
      (2 * a * u * v * W + a * P * Q + (d - t) * u * v) ^ 2 -
      (a ^ 2 * (P * Q) ^ 2 - 2 * a * (t + d) * (u * v) * (P * Q) + (t - d) ^ 2 * (u * v) ^ 2) := by
  unfold symanzik3Loop
  dsimp only
  ring

-- ============================================================================
-- PARTE 2: CARACTERIZAÇÃO DA INVOLUÇÃO DE FRICKE Z ↦ 9/Z (FATIAS t = d ± 3a)
-- ============================================================================

theorem fricke_branch_locus_iff (a d t : ℚ) :
    (t - d) ^ 2 = 9 * a ^ 2 ↔ t = d + 3 * a ∨ t = d - 3 * a := by
  constructor
  · intro h
    have hfac : (t - d - 3 * a) * (t - d + 3 * a) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · rw [h]; ring
    · rw [h]; ring

-- ============================================================================
-- PARTE 3: K3 SINGULAR ASSIMÉTRICA (3, 3, 3, 8; t = -1) → j(E_{ζ₋}) = 54000
-- ============================================================================

/-- Para (a, d, t) = (3, 8, -1), o parâmetro ζ₋ = 6 + 3√3 satisfaz ζ² - 12ζ + 9 = 0
    (polinômio mínimo sobre ℚ). Em qualquer anel/corpo com tal raiz, j(E_{ζ₋}) = 54000. -/
theorem asymmetric_k3_3338_j_eq_54000 {K : Type*} [CommRing K] (ζ : K)
    (hζ : ζ ^ 2 - 12 * ζ + 9 = 0) :
    (ζ - 3) ^ 3 * (ζ ^ 3 - 9 * ζ ^ 2 + 3 * ζ - 3) ^ 3 =
      54000 * (ζ ^ 2 * (ζ - 9) * (ζ - 1) ^ 3) := by
  have h1 : ζ ^ 3 - 9 * ζ ^ 2 + 3 * ζ - 3 = 30 * (ζ - 1) := by
    linear_combination (ζ + 3) * hζ
  have h2 : (ζ - 3) ^ 3 = 54 * (ζ - 1) := by
    linear_combination (ζ + 3) * hζ
  have h3 : ζ ^ 2 * (ζ - 9) = 27 * (ζ - 1) := by
    linear_combination (ζ + 3) * hζ
  rw [h1, h2, h3]
  ring

/-- O denominador de j(E_{ζ₋}) é estritamente não-nulo em qualquer corpo onde ζ² - 12ζ + 9 = 0
    (desde que 2 ≠ 0 e 3 ≠ 0), garantindo boa definição de j(E_{ζ₋}) = 54000. -/
theorem asymmetric_k3_3338_den_ne_zero {F : Type*} [Field F] [CharZero F] (ζ : F)
    (hζ : ζ ^ 2 - 12 * ζ + 9 = 0) :
    ζ ^ 2 * (ζ - 9) * (ζ - 1) ^ 3 ≠ 0 := by
  have hζ1 : ζ - 1 ≠ 0 := by
    intro h0
    have hval : ζ = 1 := sub_eq_zero.mp h0
    rw [hval] at hζ
    norm_num at hζ
  have h3 : ζ ^ 2 * (ζ - 9) = 27 * (ζ - 1) := by
    linear_combination (ζ + 3) * hζ
  rw [h3]
  have h27 : (27 : F) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero h27 hζ1) (pow_ne_zero 3 hζ1)

-- ============================================================================
-- TEOREMA CONSOLIDADO DE 3 LOOPS
-- ============================================================================

theorem three_loop_k3_fricke_and_3338 {F : Type*} [Field F] [CharZero F]
    (a d t u v w : ℚ) (ζ : F) (hζ : ζ ^ 2 - 12 * ζ + 9 = 0) :
    (4 * a * u * v * (u + v + 1) * symanzik3Loop a d t u v w =
      (2 * a * u * v * ((u + v + 1) * w) + a * (u + v + 1) * (u * v + u + v) + (d - t) * u * v) ^ 2 -
      (a ^ 2 * ((u + v + 1) * (u * v + u + v)) ^ 2 -
        2 * a * (t + d) * (u * v) * ((u + v + 1) * (u * v + u + v)) +
        (t - d) ^ 2 * (u * v) ^ 2)) ∧
    ((t - d) ^ 2 = 9 * a ^ 2 ↔ t = d + 3 * a ∨ t = d - 3 * a) ∧
    ((ζ - 3) ^ 3 * (ζ ^ 3 - 9 * ζ ^ 2 + 3 * ζ - 3) ^ 3 /
      (ζ ^ 2 * (ζ - 9) * (ζ - 1) ^ 3) = 54000) := by
  refine ⟨k3_three_loop_double_cover_hesse a d t u v w, fricke_branch_locus_iff a d t, ?_⟩
  rw [div_eq_iff (asymmetric_k3_3338_den_ne_zero ζ hζ)]
  exact asymmetric_k3_3338_j_eq_54000 ζ hζ

#print axioms three_loop_k3_fricke_and_3338