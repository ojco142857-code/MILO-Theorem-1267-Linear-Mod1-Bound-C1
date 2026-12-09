import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Teorema #1267 del Índice Maestro de MILO — Extracto puro (`teorema_cota_lineal_mod1_c1`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/CotaCuarticaC1_CierreTotalDC_46Cierres_8_90.lean`, líneas 369–413 (Sección 8.90).

Teorema de cota lineal `mod1` para congruencias asimétricas en `c = 1`:
si `|wX|^2 = |wY|^2 = M0 > 0`, `s^2 = 1`, `wX ≠ s * wY`, `N_U * M0 = PQW^2`,
`N_U > 0` y `D ∣ |wX + 2 * s * wY|^2`, entonces `D * N_U < 9 * PQW^2`.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_90

/-- Teorema #1267 del Índice Maestro de MILO (`teorema_cota_lineal_mod1_c1`):
    Si `wX, wY` tienen igual norma `M0 > 0`, `s^2 = 1`, `wX ≠ s * wY`, `N_U * M0 = PQW^2`,
    `0 < N_U` y `D ∣ |wX + 2*s*wY|^2`, entonces `D * N_U < 9 * PQW^2`. -/
theorem teorema_cota_lineal_mod1_c1
    (xX yX xY yY s D NU M0 PQW : ℤ)
    (hs : s ^ 2 = 1)
    (hX : xX ^ 2 + yX ^ 2 = M0)
    (hY : xY ^ 2 + yY ^ 2 = M0)
    (hM0_pos : 0 < M0)
    (hNU_pos : 0 < NU)
    (hprod : NU * M0 = PQW ^ 2)
    (hneq : xX - s * xY ≠ 0 ∨ yX - s * yY ≠ 0)
    (hdvd : D ∣ (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2) :
    D * NU < 9 * PQW ^ 2 := by
  have hdiff_pos : 0 < (xX - s * xY) ^ 2 + (yX - s * yY) ^ 2 := by
    rcases hneq with hx | hy
    · have h1 : 0 < (xX - s * xY) ^ 2 := sq_pos_of_ne_zero hx
      have h2 : 0 ≤ (yX - s * yY) ^ 2 := sq_nonneg _
      linarith
    · have h1 : 0 ≤ (xX - s * xY) ^ 2 := sq_nonneg _
      have h2 : 0 < (yX - s * yY) ^ 2 := sq_pos_of_ne_zero hy
      linarith
  have hsum_pos : 0 < (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 := by
    have hid_pos :
        (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 =
        M0 + 2 * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) := by
      calc (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2
          = 2 * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) - (xX ^ 2 + yX ^ 2) + 2 * s ^ 2 * (xY ^ 2 + yY ^ 2) := by ring
        _ = 2 * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) - M0 + 2 * 1 * M0 := by rw [hX, hY, hs]
        _ = M0 + 2 * ((xX + s * xY) ^ 2 + (yX + s * yY) ^ 2) := by ring
    have hnn : 0 ≤ (xX + s * xY) ^ 2 + (yX + s * yY) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hid9 :
      (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 +
      2 * ((xX - s * xY) ^ 2 + (yX - s * yY) ^ 2) = 9 * M0 := by
    calc (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 +
         2 * ((xX - s * xY) ^ 2 + (yX - s * yY) ^ 2)
        = 3 * (xX ^ 2 + yX ^ 2) + 6 * s ^ 2 * (xY ^ 2 + yY ^ 2) := by ring
      _ = 3 * M0 + 6 * 1 * M0 := by rw [hX, hY, hs]
      _ = 9 * M0 := by ring
  have hD_le : D ≤ (xX + 2 * s * xY) ^ 2 + (yX + 2 * s * yY) ^ 2 :=
    Int.le_of_dvd hsum_pos hdvd
  have hD_lt : D < 9 * M0 := by linarith
  have hmul : NU * D < NU * (9 * M0) := mul_lt_mul_of_pos_left hD_lt hNU_pos
  have hR : NU * (9 * M0) = 9 * PQW ^ 2 := by
    calc NU * (9 * M0) = 9 * (NU * M0) := by ring
      _ = 9 * PQW ^ 2 := by rw [hprod]
  linarith

#print axioms teorema_cota_lineal_mod1_c1

end CuadradosMagicos3x3.Nivel3.Seccion8_90
