-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Sha256.Spec

/-!
# SHA-256: theorems
-/

namespace Odo.Spec.Sha256

/-! ## Constants (sections 4.2.2 and 5.3.3) -/

/-- The round constants are the first 32 bits of the fractional parts of the
cube roots of the first 64 primes: `n` is `2 ^ 32` times the root of `p`,
rounded down, for the whole part `n / 2 ^ 32`. -/
theorem constants_eq_cubeRoots :
    (primesBelow 312).length = 64 ∧ constants.length = 64 ∧
      ((primesBelow 312).zip constants).all (fun (p, k) => (List.range 7).any fun whole =>
        let n := whole * 2 ^ 32 + k.toNat
        n ^ 3 ≤ p * 2 ^ 96 ∧ p * 2 ^ 96 < (n + 1) ^ 3) = true := by
  decide +kernel

/-- The initial hash value is the first 32 bits of the fractional parts of the
square roots of the first 8 primes. -/
theorem initial_eq_squareRoots :
    (primesBelow 20).length = 8 ∧
      ((primesBelow 20).zip initial.words).all (fun (p, k) => (List.range 5).any fun whole =>
        let n := whole * 2 ^ 32 + k.toNat
        n ^ 2 ≤ p * 2 ^ 64 ∧ p * 2 ^ 64 < (n + 1) ^ 2) = true := by
  decide +kernel

end Odo.Spec.Sha256
