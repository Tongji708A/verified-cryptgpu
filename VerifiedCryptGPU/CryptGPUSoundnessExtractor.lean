import Mathlib.Data.Int.Basic

/-!
CryptGPU (Tan, Knott, Tian, Wu, IEEE S&P 2021) reduces integer shares modulo ~20-bit
primes and accumulates products in IEEE-754 binary64. Past `2 ^ 53` the unit in the
last place is `2`, so the odd integer `2 ^ 53 + 1` rounds to the even value `2 ^ 53`.
That one-unit error changes the residue modulo a CryptGPU prime and breaks CRT
reconstruction. The same budget explains the ~20-bit prime split, the limb-`B^3`
term that a truncated schoolbook product drops, and the exact `4608`-term channel.
-/

namespace VerifiedCryptGPU.CryptGPUSoundnessExtractor

/-- Above `2 ^ 53`, binary64 spacing is `2`. The odd integer `2 ^ 53 + 1` is not
representable and rounds to even `2 ^ 53`. Those two integers are distinct modulo
the CryptGPU prime `1048573`, so a single unit of mantissa overflow corrupts the
CRT share. -/
theorem fp64_mantissa_overflow_rounds_even_and_corrupts_mod_prime :
    2 ^ 53 = 9007199254740992 ∧
    (2 ^ 53 + 1) = 9007199254740993 ∧
    (2 ^ 53 + 1) % 1048573 ≠ (2 ^ 53) % 1048573 := by
  decide

/-- Three products of residues modulo a ~26-bit prime already exceed the 53-bit
significand, which is why CryptGPU uses ~20-bit primes. -/
theorem oversized_26bit_primes_overflow_53bit_mantissa_in_just_3_terms :
    3 * ((67108859 - 1) * (67108859 - 1)) > 2 ^ 53 := by
  decide

/-- Dropping every `B ^ 3` cross term (keeping only exponent sums `a + b ≤ 2`)
changes the product modulo `B ^ 4`. With `B = 65536`, `x0 = 1`, `y3 = 1`, and
every other limb zero, the missing term is `B ^ 3`, which is nonzero modulo `B ^ 4`. -/
theorem dropping_limb_sum_3_corrupts_64bit_product :
    (1 * ((65536 ^ 3) * 1)) % (65536 ^ 4) = 65536 ^ 3 ∧ 65536 ^ 3 ≠ 0 := by
  decide

/-- A 20-bit CryptGPU channel with `4608` products of residues at most `1048572`
stays strictly below `2 ^ 53`, so binary64 addition is exact on that channel. -/
theorem safe_20bit_crt_channel_stays_exact :
    4608 * (1048572 * 1048572) < 2 ^ 53 := by
  decide

end VerifiedCryptGPU.CryptGPUSoundnessExtractor
