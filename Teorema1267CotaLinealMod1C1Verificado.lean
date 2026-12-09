import Teorema1267CotaLinealMod1C1
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Logro Matemático #09 — Teorema #1267 de MILO (`teorema_cota_lineal_mod1_c1`) — Módulo Verificado

Contiene el Teorema #1267 puro junto con cuatro motores estructurales y el Teorema Maestro
para la cota lineal `mod1` en congruencias asimétricas de `c = 1` (Sección 8.90):

1. Motor 1 (`identidades_paralelogramo_asimetrico_1267`): rango exacto `M0 ≤ |wX + 2 s wY|^2 ≤ 9 M0`,
   identidad dual `|wX + 2 s wY|^2 + |wX - 2 s wY|^2 = 10 M0`, y familia infinita
   `wX = (m, m+1), wY = (m+1, m)` que alcanza `|wX + 2 wY|^2 = 9 M0 - 4` (optimalidad asintótica de `9`).
2. Motor 2 (`generalizacion_coeficiente_k_mod1_1267`): generalización para todo coeficiente entero
   `k ≥ 2`: `|wX + k s wY|^2 + k |wX - s wY|^2 = (k + 1)^2 M0` y `D * N_U < (k + 1)^2 * PQW^2`.
3. Motor 3 (`necesidad_hipotesis_1267`): necesidad estricta de `wX ≠ s wY` (igualdad `9 = 9` sin `<`)
   y de `s^2 = 1` (contraejemplo `s = 2` con `D * N_U = 17 ≥ 9`).
4. Motor 4 (`testigos_aritmeticos_consistencia_1267`): tres testigos gaussianos exactos
   (ortogonal `M0 = 5`, cercano a la cota `221 < 225` en `M0 = 25`, y mínimo exacto `25 = M0`).
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_90

/-- Motor 1: Identidades 2D del paralelogramo asimétrico, rango exacto `M0 ≤ |wX + 2 s wY|^2 ≤ 9 M0`
    y familia infinita `wX = (m, m+1), wY = (m+1, m)` con `|wX + 2 wY|^2 = 9 M0 - 4`. -/
theorem identidades_paralelogramo_asimetrico_1267
    (xX yX xY yY s M0 : ℤ)
    (hs : s ^ 2 = 1)
    (hX : xX ^ 2 + yX ^ 2 = M0)
    (hY : xY ^ 2 + yY ^ 2 = M0) :
    ((xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 =
      M0 + 2 * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2)) ∧
    ((xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 +
      2 * ((xX - s * xY) ^ 2 + (yX - s * yY) ^ 2) = 9 * M0) ∧
    ((xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 +
      ((xX - 2 * s * xY) ^ 2 + (yX - 2 * s * yY) ^ 2) = 10 * M0) ∧
    (M0 ≤ (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 ∧
      (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 ≤ 9 * M0) ∧
    (∀ m : ℤ,
      let M := m ^ 2 + (m + 1) ^ 2
      (m + 2 * (m + 1)) ^ 2 + ((m + 1) + 2 * m) ^ 2 = 9 * M - 4) := by
  have h1 : (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 =
      M0 + 2 * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) := by
    calc (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2
        = 2 * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) - (xX ^ 2 + yX ^ 2) + 2 * s ^ 2 * (xY ^ 2 + yY ^ 2) := by ring
      _ = 2 * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) - M0 + 2 * 1 * M0 := by rw [hX, hY, hs]
      _ = M0 + 2 * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) := by ring
  have h2 : (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 +
      2 * ((xX - s * xY) ^ 2 + (yX - s * yY) ^ 2) = 9 * M0 := by
    calc (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 +
         2 * ((xX - s * xY) ^ 2 + (yX - s * yY) ^ 2)
        = 3 * (xX ^ 2 + yX ^ 2) + 6 * s ^ 2 * (xY ^ 2 + yY ^ 2) := by ring
      _ = 3 * M0 + 6 * 1 * M0 := by rw [hX, hY, hs]
      _ = 9 * M0 := by ring
  have h3 : (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 +
      ((xX - 2 * s * xY) ^ 2 + (yX - 2 * s * yY) ^ 2) = 10 * M0 := by
    calc (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 +
         ((xX - 2 * s * xY) ^ 2 + (yX - 2 * s * yY) ^ 2)
        = 2 * (xX ^ 2 + yX ^ 2) + 8 * s ^ 2 * (xY ^ 2 + yY ^ 2) := by ring
      _ = 2 * M0 + 8 * 1 * M0 := by rw [hX, hY, hs]
      _ = 10 * M0 := by ring
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have ha : 0 ≤ (xX + s * xY) ^ 2 + (yX + s * yY) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hb : 0 ≤ (xX - s * xY) ^ 2 + (yX - s * yY) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact ⟨by linarith, by linarith⟩
  · intro m; dsimp only; ring

/-- Motor 2: Generalización de `#1267` a todo coeficiente entero `k ≥ 2`:
    `|wX + k s wY|^2 + k |wX - s wY|^2 = (k + 1)^2 M0` y `D * N_U < (k + 1)^2 * PQW^2`. -/
theorem generalizacion_coeficiente_k_mod1_1267
    (xX yX xY yY s k D NU M0 PQW : ℤ)
    (hs : s ^ 2 = 1)
    (hk : 2 ≤ k)
    (hX : xX ^ 2 + yX ^ 2 = M0)
    (hY : xY ^ 2 + yY ^ 2 = M0)
    (hM0_pos : 0 < M0)
    (hNU_pos : 0 < NU)
    (hprod : NU * M0 = PQW ^ 2)
    (hneq : xX - s * xY ≠ 0 ∨ yX - s * yY ≠ 0)
    (hdvd : D ∣ (xX + k * s * xY) ^ 2 + (yX + k * s * yY) ^ 2) :
    ((xX + k * s * xY) ^ 2 + (yX + k * s * yY) ^ 2 +
      k * ((xX - s * xY) ^ 2 + (yX - s * yY) ^ 2) = (k + 1) ^ 2 * M0) ∧
    ((xX + k * s * xY) ^ 2 + (yX + k * s * yY) ^ 2 =
      (k - 1) ^ 2 * M0 + k * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2)) ∧
    D * NU < (k + 1) ^ 2 * PQW ^ 2 := by
  have hup : (xX + k * s * xY) ^ 2 + (yX + k * s * yY) ^ 2 +
      k * ((xX - s * xY) ^ 2 + (yX - s * yY) ^ 2) = (k + 1) ^ 2 * M0 := by
    calc (xX + k * s * xY) ^ 2 + (yX + k * s * yY) ^ 2 +
         k * ((xX - s * xY) ^ 2 + (yX - s * yY) ^ 2)
        = (k + 1) * (xX ^ 2 + yX ^ 2) + (k ^ 2 + k) * s ^ 2 * (xY ^ 2 + yY ^ 2) := by ring
      _ = (k + 1) * M0 + (k ^ 2 + k) * 1 * M0 := by rw [hX, hY, hs]
      _ = (k + 1) ^ 2 * M0 := by ring
  have hlo : (xX + k * s * xY) ^ 2 + (yX + k * s * yY) ^ 2 =
      (k - 1) ^ 2 * M0 + k * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) := by
    calc (xX + k * s * xY) ^ 2 + (yX + k * s * yY) ^ 2
        = k * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) + (1 - k) * (xX ^ 2 + yX ^ 2) +
          (k ^ 2 - k) * s ^ 2 * (xY ^ 2 + yY ^ 2) := by ring
      _ = k * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) + (1 - k) * M0 + (k ^ 2 - k) * 1 * M0 := by
          rw [hX, hY, hs]
      _ = (k - 1) ^ 2 * M0 + k * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) := by ring
  refine ⟨hup, hlo, ?_⟩
  have hdiff_pos : 0 < (xX - s * xY) ^ 2 + (yX - s * yY) ^ 2 := by
    rcases hneq with hx | hy
    · have := sq_pos_of_ne_zero hx; have := sq_nonneg (yX - s * yY); linarith
    · have := sq_nonneg (xX - s * xY); have := sq_pos_of_ne_zero hy; linarith
  have hk_pos : 0 < k := by linarith
  have hkm1_pos : 0 < (k - 1) ^ 2 := by nlinarith
  have hsum_pos : 0 < (xX + k * s * xY) ^ 2 + (yX + k * s * yY) ^ 2 := by
    have hnn : 0 ≤ (xX + s * xY) ^ 2 + (yX + s * yY) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hprod_pos : 0 < (k - 1) ^ 2 * M0 := mul_pos hkm1_pos hM0_pos
    have hk_nn : 0 ≤ k * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) := mul_nonneg (le_of_lt hk_pos) hnn
    linarith
  have hD_le : D ≤ (xX + k * s * xY) ^ 2 + (yX + k * s * yY) ^ 2 := Int.le_of_dvd hsum_pos hdvd
  have hkdiff : 0 < k * ((xX - s * xY) ^ 2 + (yX - s * yY) ^ 2) := mul_pos hk_pos hdiff_pos
  have hD_lt : D < (k + 1) ^ 2 * M0 := by linarith
  have hmul : NU * D < NU * ((k + 1) ^ 2 * M0) := mul_lt_mul_of_pos_left hD_lt hNU_pos
  have hR : NU * ((k + 1) ^ 2 * M0) = (k + 1) ^ 2 * PQW ^ 2 := by
    calc NU * ((k + 1) ^ 2 * M0) = (k + 1) ^ 2 * (NU * M0) := by ring
      _ = (k + 1) ^ 2 * PQW ^ 2 := by rw [hprod]
  linarith

/-- Motor 3: Necesidad estricta de `wX ≠ s wY` (igualdad `9 = 9`) y de `s^2 = 1`
    (contraejemplo `s = 2` con `D * N_U = 17 ≥ 9`). -/
theorem necesidad_hipotesis_1267 :
    (∃ xX yX xY yY s D NU M0 PQW : ℤ,
      s ^ 2 = 1 ∧ xX ^ 2 + yX ^ 2 = M0 ∧ xY ^ 2 + yY ^ 2 = M0 ∧
      0 < M0 ∧ 0 < NU ∧ NU * M0 = PQW ^ 2 ∧
      D ∣ (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 ∧
      ¬ (D * NU < 9 * PQW ^ 2)) ∧
    (∃ xX yX xY yY s D NU M0 PQW : ℤ,
      xX ^ 2 + yX ^ 2 = M0 ∧ xY ^ 2 + yY ^ 2 = M0 ∧
      0 < M0 ∧ 0 < NU ∧ NU * M0 = PQW ^ 2 ∧
      (xX - s * xY ≠ 0 ∨ yX - s * yY ≠ 0) ∧
      D ∣ (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 ∧
      ¬ (D * NU < 9 * PQW ^ 2)) := by
  constructor
  · refine ⟨1, 0, 1, 0, 1, 9, 1, 1, 1, by decide⟩
  · refine ⟨1, 0, 0, 1, 2, 17, 1, 1, 1, by decide⟩

/-- Motor 4: Tres testigos gaussianos exactos (ortogonal `M0 = 5`, cercano a la cota
    `221 < 225` en `M0 = 25`, y mínimo exacto `25 = M0`). -/
theorem testigos_aritmeticos_consistencia_1267 :
    -- Testigo A (ortogonal M0 = 5, NU = 5, PQW = 5)
    ((1 : ℤ) ^ 2 + 2 ^ 2 = 5 ∧ (-2 : ℤ) ^ 2 + 1 ^ 2 = 5 ∧
      (1 + 2 * (-2) : ℤ) ^ 2 + (2 + 2 * 1 : ℤ) ^ 2 = 25 ∧
      25 * 5 < 9 * 5 ^ 2) ∧
    -- Testigo B (cercano a 9: M0 = 25, NU = 1, PQW = 5, |wX + 2 wY|^2 = 221 < 225)
    ((3 : ℤ) ^ 2 + 4 ^ 2 = 25 ∧ (4 : ℤ) ^ 2 + 3 ^ 2 = 25 ∧
      (3 + 2 * 4 : ℤ) ^ 2 + (4 + 2 * 3 : ℤ) ^ 2 = 221 ∧
      221 + 2 * ((3 - 4 : ℤ) ^ 2 + (4 - 3 : ℤ) ^ 2) = 9 * 25 ∧
      221 * 1 < 9 * 5 ^ 2) ∧
    -- Testigo C (mínimo exacto M0 = 25)
    ((3 : ℤ) ^ 2 + 4 ^ 2 = 25 ∧ (-3 : ℤ) ^ 2 + (-4 : ℤ) ^ 2 = 25 ∧
      (3 + 2 * (-3) : ℤ) ^ 2 + (4 + 2 * (-4) : ℤ) ^ 2 = 25) := by
  decide

/-- Teorema Maestro del Logro #09 (Teorema #1267): unifica la cota lineal `mod1`,
    el rango exacto `M0 ≤ |wX + 2 s wY|^2 < 9 M0` y la familia asintótica `9 M0 - 4`. -/
theorem teorema_1267_maestro_cota_lineal_mod1_c1
    (xX yX xY yY s D NU M0 PQW : ℤ)
    (hs : s ^ 2 = 1)
    (hX : xX ^ 2 + yX ^ 2 = M0)
    (hY : xY ^ 2 + yY ^ 2 = M0)
    (hM0_pos : 0 < M0)
    (hNU_pos : 0 < NU)
    (hprod : NU * M0 = PQW ^ 2)
    (hneq : xX - s * xY ≠ 0 ∨ yX - s * yY ≠ 0)
    (hdvd : D ∣ (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2) :
    D * NU < 9 * PQW ^ 2 ∧
    M0 ≤ (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 ∧
    (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 < 9 * M0 ∧
    (∀ m : ℤ, (m + 2 * (m + 1)) ^ 2 + ((m + 1) + 2 * m) ^ 2 = 9 * (m ^ 2 + (m + 1) ^ 2) - 4) := by
  have h1267 := teorema_cota_lineal_mod1_c1 xX yX xY yY s D NU M0 PQW hs hX hY hM0_pos hNU_pos hprod hneq hdvd
  have hm1 := identidades_paralelogramo_asimetrico_1267 xX yX xY yY s M0 hs hX hY
  have hdiff_pos : 0 < (xX - s * xY) ^ 2 + (yX - s * yY) ^ 2 := by
    rcases hneq with hx | hy
    · have := sq_pos_of_ne_zero hx; have := sq_nonneg (yX - s * yY); linarith
    · have := sq_nonneg (xX - s * xY); have := sq_pos_of_ne_zero hy; linarith
  exact ⟨h1267, hm1.2.2.2.1.1, by linarith [hm1.2.1], hm1.2.2.2.2⟩

#print axioms teorema_cota_lineal_mod1_c1
#print axioms identidades_paralelogramo_asimetrico_1267
#print axioms generalizacion_coeficiente_k_mod1_1267
#print axioms necesidad_hipotesis_1267
#print axioms testigos_aritmeticos_consistencia_1267
#print axioms teorema_1267_maestro_cota_lineal_mod1_c1

end CuadradosMagicos3x3.Nivel3.Seccion8_90
