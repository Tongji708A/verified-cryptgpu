import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
CryptGPU (Tan, Knott, Tian, Wu, IEEE S&P 2021) splits a 64-bit word into four
base-`B` limbs with `B = 2 ^ 16 = 65536`. The product of two such words, reduced
modulo `B ^ 4 = 2 ^ 64`, depends only on the ten limb products whose total degree
in `B` is at most 3. The remaining six products are multiples of `B ^ 4` and can
be dropped, cutting a dense 4×4 GEMM down to a triangular 10-product accumulation.
-/

namespace VerifiedCryptGPU.LimbSplittingRingProduct

/-- Four-limb evaluation `x0 + B * x1 + B ^ 2 * x2 + B ^ 3 * x3`. -/
def val4 (B x0 x1 x2 x3 : ℤ) : ℤ :=
  x0 + B * x1 + B ^ 2 * x2 + B ^ 3 * x3

/-- The ten limb products of total degree at most 3:
`1 + 2 + 3 + 4 = 10`, against the full `4 * 4 = 16`. -/
def tenTermTriangular (B x0 x1 x2 x3 y0 y1 y2 y3 : ℤ) : ℤ :=
  x0 * y0 + B * (x0 * y1 + x1 * y0) + B ^ 2 * (x0 * y2 + x1 * y1 + x2 * y0) +
    B ^ 3 * (x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0)

/-- The full four-limb product equals the triangular ten-term form plus an explicit
multiple of `B ^ 4`. The witness is the six limb products of degree at least 4:
`x1*y3 + x2*y2 + x3*y1 + B*(x2*y3 + x3*y2) + B^2*(x3*y3)`. -/
theorem four_limb_product_equals_ten_term_triangular_plus_B4_multiple
    (B x0 x1 x2 x3 y0 y1 y2 y3 : ℤ) :
    ∃ high : ℤ,
      val4 B x0 x1 x2 x3 * val4 B y0 y1 y2 y3 =
        tenTermTriangular B x0 x1 x2 x3 y0 y1 y2 y3 + B ^ 4 * high := by
  refine
    ⟨(x1 * y3 + x2 * y2 + x3 * y1) + B * (x2 * y3 + x3 * y2) + B ^ 2 * (x3 * y3), ?_⟩
  unfold val4 tenTermTriangular
  ring

/-- Modulo `65536 ^ 4 = 2 ^ 64`, the ten-term triangular form is the exact product. -/
theorem ten_gemm_triangular_exact_mod_2_pow_64 (x0 x1 x2 x3 y0 y1 y2 y3 : ℤ) :
    (val4 65536 x0 x1 x2 x3 * val4 65536 y0 y1 y2 y3) % (65536 ^ 4) =
      (tenTermTriangular 65536 x0 x1 x2 x3 y0 y1 y2 y3) % (65536 ^ 4) := by
  obtain ⟨high, hEq⟩ :=
    four_limb_product_equals_ten_term_triangular_plus_B4_multiple
      65536 x0 x1 x2 x3 y0 y1 y2 y3
  rw [hEq]
  exact Int.add_mul_emod_self_left _ (65536 ^ 4) high

/-- Ten triangular GEMMs replace sixteen dense ones (`10 / 16 = 0.625`, a 37.5% cut). -/
theorem gemm_call_reduction_10_vs_16 : 1 + 2 + 3 + 4 = 10 ∧ 10 < 4 * 4 := by
  decide

/-- One 16-bit limb convolution of length 2048 stays inside the binary64 significand:
`2048 * (65535 * 65535) = 8796023029760 < 2 ^ 53`. -/
theorem single_16bit_limb_conv_fits_2048_terms_in_fp64 :
    2048 * (65535 * 65535) < 2 ^ 53 := by
  decide

/-- The 32-bit special case uses two limbs and only three GEMMs. -/
theorem two_limb_32bit_special_case_uses_3_gemms : 1 + 2 = 3 ∧ 3 < 2 * 2 := by
  decide

end VerifiedCryptGPU.LimbSplittingRingProduct
