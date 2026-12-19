module

public import PathLaws.LastPassage.RescaledBrownianMelon

/-! # Normalisation check of the melon scaling

The parabolic Airy line ensemble of the DOV package is the limit of `rescaledBrownianMelonRow`,
`y ↦ n^{1/6} (W(1 + 2 y n^{-1/3}) - 2 √n - 2 y n^{1/6})`. Three checks of the constants used in
U7m (DAU24-PLAN §1.5):

* `rescaledMelon_diffusion_two`: a rate-1 path read in these coordinates has variance
  `n^{1/3} · (2 (y - x) n^{-1/3}) = 2 (y - x)`, i.e. diffusion coefficient `2`, the rate of the
  reference Brownian motion in U7m;
* `rescaledBrownianMelonRow_zero`: at `y = 0` the row is `n^{1/6} (W(1) - 2 √n)`;
* `melon_upper_tail_exponent`: the exponent `(4/3) n^{1/4} x^{3/2}` of the package's
  `brownian_bulk_upper_tail_three_halves` (at `T = 1`) is `(4/3) m^{3/2}` at `x = m n^{-1/6}`, the
  Tracy–Widom upper-tail exponent. -/

public section

namespace KPZIdentification.Dau24.Tails

open PathLaws PathLaws.DL

/-- The rescaled melon has diffusion coefficient `2`. -/
theorem rescaledMelon_diffusion_two (n : ℕ+) (x y : ℝ) :
    rescaledMelonScale n ^ 2 * (rescaledMelonTime n y - rescaledMelonTime n x) = 2 * (y - x) := by
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have h : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    norm_num
  unfold rescaledMelonScale rescaledMelonTime
  linear_combination 2 * (y - x) * h

theorem rescaledBrownianMelonRow_zero (n : ℕ+) (f : NonnegativePath) :
    rescaledBrownianMelonRow n f 0 = rescaledMelonScale n * (f 1 - 2 * Real.sqrt (n : ℝ)) := by
  simp [rescaledBrownianMelonRow, rescaledMelonTime]

/-- The finite-`n` melon tail exponent is the Tracy–Widom one in rescaled units. -/
theorem melon_upper_tail_exponent (n : ℕ+) {m : ℝ} (hm : 0 ≤ m) :
    (4 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) * (m / rescaledMelonScale n) ^ ((3 : ℝ) / 2) =
      4 / 3 * m ^ ((3 : ℝ) / 2) := by
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have h : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul hn.le]
    norm_num
  have hp : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn _
  unfold rescaledMelonScale
  rw [Real.div_rpow hm (Real.rpow_pos_of_pos hn _).le, h]
  field_simp

end KPZIdentification.Dau24.Tails

end
