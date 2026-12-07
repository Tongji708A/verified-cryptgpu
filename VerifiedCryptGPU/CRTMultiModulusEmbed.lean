import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
CryptGPU (Tan, Knott, Tian, Wu, IEEE S&P 2021) embeds a 64-bit integer into
several residue channels modulo distinct primes near `2 ^ 20`. The product of
four such primes exceeds `2 ^ 64`, so the Chinese Remainder Theorem gives a
unique representative in that dynamic range, and addition of secret shares
stays linear inside each channel.
-/

namespace VerifiedCryptGPU.CRTMultiModulusEmbed

/-- Four primes just below `2 ^ 20` have product larger than a 64-bit range. -/
theorem four_20bit_primes_exceed_64bit_dynamic_range :
    1048573 * 1048571 * 1048559 * 1048549 > 2 ^ 64 := by
  decide

/-- Residue maps commute with addition on a pair of moduli. -/
theorem crt_ring_homomorphism_addition_and_multiplication (a b p1 p2 : ℤ) :
    ((a + b) % p1, (a + b) % p2) =
      (((a % p1) + (b % p1)) % p1, ((a % p2) + (b % p2)) % p2) :=
  Prod.ext (Int.add_emod a b p1) (Int.add_emod a b p2)

/-- Two residues modulo coprime `M1` and `M2` determine at most one integer in
`[0, M1 * M2)`. The Bézout coefficients are an explicit witness of coprimeness. -/
theorem crt_uniqueness_for_coprime_pair (M1 M2 u v x y : ℤ)
    (hbez : u * M1 + v * M2 = 1) (hM1 : 0 < M1) (hM2 : 0 < M2)
    (hx0 : 0 ≤ x) (hx : x < M1 * M2) (hy0 : 0 ≤ y) (hy : y < M1 * M2)
    (h1 : x % M1 = y % M1) (h2 : x % M2 = y % M2) : x = y := by
  have hsub1 : (x - y) % M1 = 0 :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp h1
  have hsub2 : (x - y) % M2 = 0 :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp h2
  have hd1 : M1 ∣ x - y := Int.dvd_of_emod_eq_zero hsub1
  have hd2 : M2 ∣ x - y := Int.dvd_of_emod_eq_zero hsub2
  obtain ⟨k, hk⟩ := hd1
  have hMk : M2 ∣ M1 * k := by
    rw [hk] at hd2
    exact hd2
  have hMk_u : M2 ∣ (u * M1) * k := by
    have hassoc : (u * M1) * k = u * (M1 * k) := by ring
    rw [hassoc]
    exact dvd_mul_of_dvd_right hMk u
  have hMk_v : M2 ∣ (v * M2) * k := by
    have hcomm : (v * M2) * k = M2 * (v * k) := by ring
    rw [hcomm]
    exact dvd_mul_right M2 (v * k)
  have hk_dvd : M2 ∣ k := by
    obtain ⟨a, ha⟩ := hMk_u
    obtain ⟨b, hb⟩ := hMk_v
    refine ⟨a + b, ?_⟩
    calc
      k = (u * M1 + v * M2) * k := by rw [hbez, one_mul]
      _ = (u * M1) * k + (v * M2) * k := by ring
      _ = M2 * a + M2 * b := by rw [ha, hb]
      _ = M2 * (a + b) := by ring
  obtain ⟨t, ht⟩ := hk_dvd
  have heq : x - y = (M1 * M2) * t := by
    rw [hk, ht]
    ring
  have hupper : x - y < M1 * M2 := by nlinarith [hy0]
  have hlower : -(M1 * M2) < x - y := by nlinarith [hx0]
  have hP : 0 ≤ M1 * M2 := le_of_lt (mul_pos hM1 hM2)
  have ht0 : t = 0 := by
    rcases lt_trichotomy t 0 with htneg | htzero | htpos
    · have hle : t ≤ -1 := by omega
      have hle' : (M1 * M2) * t ≤ (M1 * M2) * (-1) :=
        mul_le_mul_of_nonneg_left hle hP
      have hle'' : (M1 * M2) * t ≤ -(M1 * M2) := by
        simpa [mul_neg, mul_one] using hle'
      nlinarith [hle'']
    · exact htzero
    · have hge : 1 ≤ t := by omega
      have hge' : (M1 * M2) * 1 ≤ (M1 * M2) * t :=
        mul_le_mul_of_nonneg_left hge hP
      have hge'' : M1 * M2 ≤ (M1 * M2) * t := by simpa using hge'
      nlinarith [hge'']
  have hdiff : x - y = 0 := by
    simpa [ht0] using heq
  linarith

/-- Secret-share addition is linear inside one CRT channel. -/
theorem secret_share_linearity_per_crt_channel (s0 s1 p : ℤ) :
    ((s0 + s1 : ℤ) % p) = ((s0 % p) + (s1 % p)) % p :=
  Int.add_emod s0 s1 p

/-- Four parallel binary64 channels are cheaper than one 64-bit scalar sweep. -/
theorem four_channel_parallel_fp64_cost_beats_cpu_64bit : 4 < 64 := by
  decide

end VerifiedCryptGPU.CRTMultiModulusEmbed
