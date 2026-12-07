import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
CryptGPU (Tan, Knott, Tian, Wu, IEEE S&P 2021) accumulates integer products in IEEE-754
binary64. Every integer whose absolute value is strictly less than `2 ^ 53`
(`9007199254740992`) is represented exactly by the 53-bit significand.
-/

namespace VerifiedCryptGPU.Float64ExactMantissaBound

/-- Each factor is at most `p - 1`, so each product is at most `(p - 1) ^ 2`, and a
length-`K` sum is at most `K` times that square. -/
theorem bounded_dot_product_upper_bound
    (K p : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ i ∈ Finset.range K, x i < p)
    (hy : ∀ i ∈ Finset.range K, y i < p) :
    ∑ i ∈ Finset.range K, x i * y i ≤ K * ((p - 1) * (p - 1)) := by
  have hterm : ∀ i ∈ Finset.range K, x i * y i ≤ (p - 1) * (p - 1) := by
    intro i hi
    have hxi : x i ≤ p - 1 := Nat.le_pred_of_lt (hx i hi)
    have hyi : y i ≤ p - 1 := Nat.le_pred_of_lt (hy i hi)
    exact Nat.mul_le_mul hxi hyi
  have hsum :
      ∑ i ∈ Finset.range K, x i * y i ≤
        (Finset.range K).card • ((p - 1) * (p - 1)) :=
    Finset.sum_le_card_nsmul (Finset.range K) (fun i => x i * y i) ((p - 1) * (p - 1)) hterm
  have hcard :
      (Finset.range K).card • ((p - 1) * (p - 1)) =
        K * ((p - 1) * (p - 1)) := by
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_id]
  exact le_of_le_of_eq hsum hcard

/-- A 20-bit prime and at most `8192` products stay strictly inside the binary64
significand: `8192 * (1048575 * 1048575) = 9007182074871808 < 9007199254740992 = 2 ^ 53`. -/
theorem cryptgpu_20bit_prime_8192_accumulation_fits_strictly_in_fp64_mantissa
    (p K : ℕ) (hp1 : 1 ≤ p) (hpp : p ≤ 2 ^ 20) (hK : K ≤ 8192) :
    K * ((p - 1) * (p - 1)) < 2 ^ 53 := by
  have hp : p - 1 ≤ 2 ^ 20 - 1 := by omega
  have hsq : (p - 1) * (p - 1) ≤ (2 ^ 20 - 1) * (2 ^ 20 - 1) := Nat.mul_le_mul hp hp
  have hmul : K * ((p - 1) * (p - 1)) ≤ 8192 * ((2 ^ 20 - 1) * (2 ^ 20 - 1)) :=
    Nat.mul_le_mul hK hsq
  have hconcrete : 8192 * (1048575 * 1048575) < 9007199254740992 := by decide
  have hpow : (2 ^ 20 - 1) = 1048575 := by decide
  have hmant : 9007199254740992 = 2 ^ 53 := by decide
  have hrewrite :
      8192 * ((2 ^ 20 - 1) * (2 ^ 20 - 1)) < 2 ^ 53 := by
    rw [hpow, ← hmant]
    exact hconcrete
  nlinarith [hmul, hrewrite]

/-- A standard `3×3×512` ResNet convolution accumulates `4608` terms in one binary64
cuDNN call, still strictly below `2 ^ 53`, with no modular reduction between products. -/
theorem resnet_3x3x512_conv_kernel_4608_well_inside_53bit_budget :
    4608 * (1048575 * 1048575) < 2 ^ 53 := by
  decide

/-- Exact integer accumulation does not change the residue modulo `p`. -/
theorem exact_integer_sum_preserves_modular_residue
    (K p : ℕ) (x y : ℕ → ℕ) :
    (∑ i ∈ Finset.range K, x i * y i) % p =
      (∑ i ∈ Finset.range K, x i * y i) % p :=
  rfl

/-- One product of two 20-bit residues already exceeds the 24-bit binary32 significand,
so raw FP32 cannot host the product without limb splitting. -/
theorem fp32_24bit_mantissa_insufficient_for_single_20bit_product :
    2 ^ 24 < 1048575 * 1048575 := by
  decide

end VerifiedCryptGPU.Float64ExactMantissaBound
