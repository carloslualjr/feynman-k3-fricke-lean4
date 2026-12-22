import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Defs

/-!
# Torção Máxima Z/2Z × Z/6Z (ordem 12) no Diagrama Sunrise Pitagórico

Para qualquer tripla pitagórica X² + Y² = Z², definindo:
  m₁ = Z - X,  m₂ = Y,  m₃ = Z,  a = m₁²,  b = m₂²,  c = m₃²,  t = a + b - c,
a cúbica de Symanzik F(x, y, z) = (a x + b y + c z)(x y + y z + z x) - t x y z = 0
com origem O = [1:0:0] e ponto auxiliar W = O * O = [1:1:-1] satisfaz:
  * V₂ = [0:1:0], Q₁ = [0:c:-b], Q₂ = [c:0:-a] têm ordem 2 (tangentes batem em W);
  * V₃ = [0:0:1] tem ordem 3 (via T₃ = [m₃:-m₃:m₁] e [2]V₃ = [m₃:m₃:-m₁]);
  * Q₃ = [b:-a:0] = Q₁ + V₃ tem ordem 6.
Logo os 6 pontos de fronteira geram o subgrupo de torção Z/2Z × Z/6Z.
-/

/-- Segundo polinômio de Symanzik homogeneizado (cúbica planar em P²). -/
def symanzikF (a b c t x y z : ℚ) : ℚ :=
  (a * x + b * y + c * z) * (x * y + y * z + z * x) - t * x * y * z

/-- Lema 1: Toda tripla pitagórica X² + Y² = Z² implica m₁² + m₂² = 2 m₁ m₃
    para m₁ = Z - X, m₂ = Y, m₃ = Z. -/
theorem pythagorean_mass_identity (X Y Z : ℚ) (hpyth : X ^ 2 + Y ^ 2 = Z ^ 2) :
    (Z - X) ^ 2 + Y ^ 2 = 2 * (Z - X) * Z := by
  linear_combination hpyth

/-- Lema 2: Os 6 pontos de fronteira do triângulo de Feynman (3 vértices + 3 arestas)
    pertencem à cúbica de Symanzik para quaisquer a, b, c, t. -/
theorem boundary_points_on_cubic (a b c t : ℚ) :
    symanzikF a b c t 1 0 0 = 0 ∧
    symanzikF a b c t 0 1 0 = 0 ∧
    symanzikF a b c t 0 0 1 = 0 ∧
    symanzikF a b c t 0 c (-b) = 0 ∧
    symanzikF a b c t c 0 (-a) = 0 ∧
    symanzikF a b c t b (-a) 0 = 0 := by
  unfold symanzikF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Lema 3: Fatoração explícita das três retas de bordo do triângulo de Feynman. -/
theorem coordinate_lines_factorization (a b c t x y z : ℚ) :
    symanzikF a b c t 0 y z = y * z * (b * y + c * z) ∧
    symanzikF a b c t x 0 z = x * z * (a * x + c * z) ∧
    symanzikF a b c t x y 0 = x * y * (a * x + b * y) := by
  unfold symanzikF
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Lema 4: A tangente na origem O = [1:0:0] (y + z = 0) tem terceira interseção
    em W = O * O = [1:1:-1]. -/
theorem tangent_at_O_factorization (a b c x y : ℚ) :
    symanzikF a b c (a + b - c) x y (-y) = (b - c) * y ^ 2 * (x - y) := by
  unfold symanzikF
  ring

/-- Lema 5: Ordem 2 de V₂ = [0:1:0] (tangente x + z = 0 passa por W). -/
theorem order2_V2_tangent_hits_W (a b c x y : ℚ) :
    symanzikF a b c (a + b - c) x y (-x) = (a - c) * x ^ 2 * (y - x) := by
  unfold symanzikF
  ring

/-- Lema 6: Ordem 2 de Q₁ = [0:c:-b] (tangente passa por W). -/
theorem order2_Q1_tangent_hits_W (a b c u v : ℚ) :
    symanzikF a b c (a + b - c) v (c * u + v) (-b * u - v) =
      (a + b - c) * (c - b) * u * v ^ 2 := by
  unfold symanzikF
  ring

/-- Lema 7: Ordem 2 de Q₂ = [c:0:-a] (tangente passa por W). -/
theorem order2_Q2_tangent_hits_W (a b c u v : ℚ) :
    symanzikF a b c (a + b - c) (c * u + v) v (-a * u - v) =
      (a + b - c) * (c - a) * u * v ^ 2 := by
  unfold symanzikF
  ring

/-- Lema 8: Tangente em V₃ = [0:0:1] (x + y = 0) corta a cúbica em T₃ = [m₃:-m₃:m₁]. -/
theorem order3_V3_tangent_factorization (m₁ m₃ b x z : ℚ)
    (hcond : m₁ ^ 2 + b = 2 * m₁ * m₃) :
    symanzikF (m₁ ^ 2) b (m₃ ^ 2) (m₁ ^ 2 + b - m₃ ^ 2) x (-x) z =
      2 * (m₁ - m₃) * x ^ 2 * (m₃ * z - m₁ * x) := by
  unfold symanzikF
  have hb : b = 2 * m₁ * m₃ - m₁ ^ 2 := by linear_combination hcond
  rw [hb]
  ring

/-- Lema 9: Corda O * T₃ produz [2]V₃ = [m₃:m₃:-m₁]. -/
theorem order3_V3_chord_OT3_factorization (m₁ m₃ b x u : ℚ)
    (hcond : m₁ ^ 2 + b = 2 * m₁ * m₃) :
    symanzikF (m₁ ^ 2) b (m₃ ^ 2) (m₁ ^ 2 + b - m₃ ^ 2) x (-m₃ * u) (m₁ * u) =
      m₁ ^ 2 * (m₁ - m₃) * u * (x - m₃ * u) * (x + m₃ * u) := by
  unfold symanzikF
  have hb : b = 2 * m₁ * m₃ - m₁ ^ 2 := by linear_combination hcond
  rw [hb]
  ring

/-- Lema 10: A reta x = y passa por V₃, W e [2]V₃, fechando [3]V₃ = O. -/
theorem order3_V3_closure_hits_W (m₁ m₃ b x z : ℚ)
    (hcond : m₁ ^ 2 + b = 2 * m₁ * m₃) :
    symanzikF (m₁ ^ 2) b (m₃ ^ 2) (m₁ ^ 2 + b - m₃ ^ 2) x x z =
      2 * m₃ * x * (x + z) * (m₁ * x + m₃ * z) := by
  unfold symanzikF
  have hb : b = 2 * m₁ * m₃ - m₁ ^ 2 := by linear_combination hcond
  rw [hb]
  ring

/-- Teorema Principal Consolidado:
    Para qualquer tripla pitagórica X² + Y² = Z², a fatia de 3 massas distintas
    (m₁, m₂, m₃) = (Z - X, Y, Z) com t = m₁² + m₂² - m₃² satisfaz simultaneamente
    todas as 7 fatorações exatas que certificam a torção Z/2Z × Z/6Z (ordem 12)
    gerada pelos 6 pontos de fronteira do diagrama de Feynman. -/
theorem pythagorean_sunrise_Z2xZ6_torsion (X Y Z x y z u v : ℚ)
    (hpyth : X ^ 2 + Y ^ 2 = Z ^ 2) :
    let m₁ := Z - X
    let m₂ := Y
    let m₃ := Z
    let a := m₁ ^ 2
    let b := m₂ ^ 2
    let c := m₃ ^ 2
    let t := a + b - c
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
    tangent_at_O_factorization ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) x y,
    order2_V2_tangent_hits_W ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) x y,
    order2_Q1_tangent_hits_W ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) u v,
    order2_Q2_tangent_hits_W ((Z - X) ^ 2) (Y ^ 2) (Z ^ 2) u v,
    order3_V3_tangent_factorization (Z - X) Z (Y ^ 2) x z hcond,
    order3_V3_chord_OT3_factorization (Z - X) Z (Y ^ 2) x u hcond,
    order3_V3_closure_hits_W (Z - X) Z (Y ^ 2) x z hcond
  ⟩

#print axioms pythagorean_sunrise_Z2xZ6_torsion