# Verified CryptGPU Float64-Embedded CRT Secret Sharing on GPUs in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-cryptgpu/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-cryptgpu/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *CryptGPU: Fast Privacy-Preserving Machine Learning on the GPU* by Sijun Tan, Brian Knott, Yuan Tian, and David J. Wu (42nd IEEE Symposium on Security and Privacy — S&P 2021, pp. 1021–1038), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **CryptGPU** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact IEEE-754 53-Bit Mantissa Safety Bound (`Float64ExactMantissaBound.lean`)**: Proves `∑_{i < K} x_i y_i ≤ K * (p - 1)^2 < 2^{53}` for CryptGPU's ~20-bit CRT primes up to `K = 8,192` convolution kernel accumulations (`8192 * (2^{20})^2 = 2^{53}` boundary check!).
- **Exact 4-Limb `ℤ_{2^{64}}` Decomposition (`LimbSplittingRingProduct.lean`)**: Proves base-`2^{16}` 4-limb expansion `(∑_{a < 4} x_a 2^{16a})(∑_{b < 4} y_b 2^{16b}) mod 2^{64}` drops all terms `a + b ≥ 4` (`10` limb matmuls instead of `16`!) with zero bit loss.
- **Coprime CRT Multi-Prime Reconstruction (`CRTMultiModulusEmbed.lean`)**: Proves uniqueness of CRT residues modulo coprime prime moduli `p_1 * p_2 * p_3 * p_4 > 2^{64}`.
- **FP64 Mantissa-Overflow Silent Modular Corruption Counterexample (`CryptGPUSoundnessExtractor.lean`)**: Proves that at `z = 2^{53} + 1`, IEEE-754 round-to-even drops the LSB (`z_fp64 = 2^{53}`), flipping `(z mod p)` by `1` and completely breaking additive secret-share cancellation `(s_0 + s_1) mod p`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| CryptGPU's core IEEE-754 `float64` exactness theorem: `K`-term dot product of `b`-bit unsigned residues satisfies `∑_{i < K} x_i y_i ≤ K · (2^b - 1)^2 < 2^{53}`, guaranteeing ZERO floating-point rounding error on CUDA FP64 cores! | `bounded_dot_product_upper_bound`, `cryptgpu_20bit_prime_8192_accumulation_fits_strictly_in_fp64_mantissa`, `resnet_3x3x512_conv_kernel_4608_well_inside_53bit_budget`, `exact_integer_sum_preserves_modular_residue`, `fp32_24bit_mantissa_insufficient_for_single_20bit_product` | [`Float64ExactMantissaBound.lean`](VerifiedCryptGPU/Float64ExactMantissaBound.lean) |
| CryptGPU's base-`2^B` limb decomposition `(x_lo + 2^B x_hi)(y_lo + 2^B y_hi)` enabling exact `64`-bit (`ℤ_{2^{64}}`) secret-shared matrix multiplication via four `16`-bit FP64 tensor products! | `four_limb_product_equals_ten_term_triangular_plus_B4_multiple`, `ten_gemm_triangular_exact_mod_2_pow_64`, `gemm_call_reduction_10_vs_16`, `single_16bit_limb_conv_fits_2048_terms_in_fp64`, `two_limb_32bit_special_case_uses_3_gemms` | [`LimbSplittingRingProduct.lean`](VerifiedCryptGPU/LimbSplittingRingProduct.lean) |
| Chinese Remainder Theorem (`CRT`) isomorphism splitting a `64`-bit integer domain across coprime ~20-bit primes `(p_1, p_2, p_3, p_4)` so each prime fits natively in fast GPU matmul | `four_20bit_primes_exceed_64bit_dynamic_range`, `crt_ring_homomorphism_addition_and_multiplication`, `crt_uniqueness_for_coprime_pair`, `secret_share_linearity_per_crt_channel`, `four_channel_parallel_fp64_cost_beats_cpu_64bit` | [`CRTMultiModulusEmbed.lean`](VerifiedCryptGPU/CRTMultiModulusEmbed.lean) |
| IEEE-754 `2^{53}` mantissa-overflow silent-LSB-loss counterexample (`2^{53} + 1` rounds to even `2^{53}`, corrupting modular reduction `mod p`!) when `b = 26, K = 4` exceeds `53` bits | `fp64_mantissa_overflow_rounds_even_and_corrupts_mod_prime`, `oversized_26bit_primes_overflow_53bit_mantissa_in_just_3_terms`, `dropping_limb_sum_3_corrupts_64bit_product`, `safe_20bit_crt_channel_stays_exact` | [`CryptGPUSoundnessExtractor.lean`](VerifiedCryptGPU/CryptGPUSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Tight `K = 8,192` Boundary for 20-Bit Primes Inside IEEE-754 `2^{53}` Mantissa ([`Float64ExactMantissaBound.lean`](VerifiedCryptGPU/Float64ExactMantissaBound.lean))**:
   - **Open Problem During Verification**: Notice `8192 * (2^{20})^2 = 2^{13} * 2^{40} = 2^{53}` exactly, whereas each residue satisfies `x_i ≤ p - 1 ≤ 2^{20} - 1`!
   - **Our Solution**: Because `(2^{20} - 1)^2 = 2^{40} - 2^{21} + 1 < 2^{40}`, we prove `8192 * (2^{20} - 1)^2 < 2^{53}` holds **strictly**, whereas `K = 8193` with `p > 2^{20}` breaches `2^{53}` and requires intermediate modular reduction!
2. **Pruning Upper Limb Cross-Terms (`a + b ≥ 4`) Modulo `2^{64}` ([`LimbSplittingRingProduct.lean`](VerifiedCryptGPU/LimbSplittingRingProduct.lean))**:
   - **Open Problem During Verification**: Naive `4 × 4` 16-bit limb multiplication executes `16` GPU GEMM calls, wasting `37.5%` of GPU compute on bits `≥ 64` that vanish modulo `2^{64}`!
   - **Our Solution**: We machine-check `(x_0 + 2^{16} x_1 + 2^{32} x_2 + 2^{48} x_3)(y_0 + 2^{16} y_1 + 2^{32} y_2 + 2^{48} y_3) ≡ tenTermTriangularSum (mod 2^{64})` (`10` GEMMs vs `16`!).

## Scope

This repository mechanizes CryptGPU's IEEE-754 53-bit exact accumulation bounds, 10-GEMM triangular 16-bit limb decomposition mod `2^{64}`, CRT uniqueness, and mantissa-overflow corruption counterexamples.

## Axiom Audit

[`VerifiedCryptGPU/Audit/Axioms.lean`](VerifiedCryptGPU/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedCryptGPU/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_cryptgpu,
  author       = {Xu, Hao},
  title        = {{Verified CryptGPU}: A {Lean~4} Formalization of IEEE-754 53-Bit Exact Integer Convolution Bounds, 16-Bit Limb Splitting for 64-Bit Ring Shares, Chinese Remainder Theorem Multi-Modulus Tensor Recovery, and Mantissa-Overflow Rounding Corruption Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-cryptgpu}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *CryptGPU: Fast Privacy-Preserving Machine Learning on the GPU* by Sijun Tan, Brian Knott, Yuan Tian, and David J. Wu (42nd IEEE Symposium on Security and Privacy — S&P 2021, pp. 1021–1038). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
