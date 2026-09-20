```lean
/-
NariaiFacts, emitted by pyCICY.theories.nariai_lean.

Mathlib-free: the only tactics used are `decide`, `omega`, `simp` with core
lemmas, and explicit term proofs. Nothing here depends on `sorryAx` or on
`Classical.choice`.

What is proved is the finite algebra of Appendix B: the exponent balance that
makes the modular weight cancel, the sumset mechanism behind the vanishing of
the interference functional, and the ring identities behind the one-mode sum
rule. The analysis is not here and is not claimed.
-/

namespace Nariai

/-- The three exponents of `exp(kappa u)` in the modular weight, the boost
Jacobian, and the squared first derivative. -/
def wExp : Int := -1
def derExp : Int := 2
def jacExp : Int := -1

/-- Whether any two entries of a spectrum sum to zero. This is the whole
content of the vanishing: `I2` is the zero-frequency component of the square,
whose spectrum is the sumset. -/
def sumsetHasZero (ws : List Int) : Bool :=
  ws.any (fun a => ws.any (fun b => a + b == 0))

/-- The packet's spectrum, as the integers it actually is. -/
def packetSpectrum : List Int := [20,21,22,23,24]

/-- The weight, the Jacobian and the squared derivative cancel:
in exponents of `exp(kappa u)` the three factors are `-1, +2, -1`. -/
theorem modular_weight_balances : wExp + derExp + jacExp = 0 := by decide

/-- And they do not cancel without the derivative factors, which is
why the naive form of the identity is false. -/
theorem weight_without_derivatives_fails : wExp + jacExp ≠ 0 := by decide

/-- The residue is exactly `-2`, which is the missing
`exp(2 kappa u)`. -/
theorem weight_without_derivatives_residue : wExp + jacExp = -2 := by decide

/-- A strictly positive spectrum has no two elements summing to
zero, for every finite spectrum, not merely the one computed. -/
theorem positive_spectrum_avoids_zero (ws : List Int) (h : ∀ w ∈ ws, 0 < w) :
    sumsetHasZero ws = false := by
  simp [sumsetHasZero]
  intro a ha b hb
  have h1 := h a ha
  have h2 := h b hb
  omega

/-- A symmetric spectrum always does, which is the boost-blind
case where the detector reads one. -/
theorem symmetric_spectrum_hits_zero (w : Int) :
    sumsetHasZero [w, -w] = true := by
  simp [sumsetHasZero]
  omega

/-- The packet this package actually builds has a positive
spectrum, as a property of integers with no tail to truncate. -/
theorem packet_positive : ∀ w ∈ packetSpectrum, 0 < w := by decide

/-- Hence its interference functional vanishes identically. -/
theorem packet_avoids_zero : sumsetHasZero packetSpectrum = false := by decide

/-- And every frequency of the square is at least twice the
lowest frequency of the packet, so zero is not merely absent, it is far. -/
theorem packet_sumset_lower_bound :
    packetSpectrum.all (fun a => packetSpectrum.all (fun b => 40 ≤ a + b)) = true := by
  decide

/-- Squares are non-negative over `Int`, proved rather than
imported, since Mathlib is not available. -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have e : (-x) * (-x) = x * x := by
      simp [Int.neg_mul, Int.mul_neg]
    omega

/-- The wedge-locality detector never exceeds one. -/
theorem detector_bounded (p q : Int) : 2*(p*q) ≤ q*q + p*p := by
  have h : 0 ≤ (p - q) * (p - q) := sq_nonneg (p - q)
  simp [Int.mul_sub, Int.mul_comm] at h
  omega

/-- And reaches one exactly on real data, where the positive and
negative parts have equal weight. -/
theorem detector_saturates_iff_equal (p q : Int) :
    2*(p*q) = q*q + p*p ↔ p = q := by
  constructor
  · intro h
    have hz : 0 ≤ (p - q) * (p - q) := sq_nonneg (p - q)
    simp [Int.mul_sub, Int.mul_comm] at hz
    have e : (p - q) * (p - q) = 0 := by
      simp [Int.mul_sub, Int.mul_comm]; omega
    rcases Int.mul_eq_zero.mp e with h0 | h0 <;> omega
  · intro h
    subst h
    omega

/-- The one-mode trace gap, before any constraint. Written as a
sum rather than with a coefficient so it stays inside what `omega`
normalises. -/
theorem energy_gap_identity (nu s t : Int) :
    nu*s*s + nu*t*t - (nu*(s*t) + nu*(s*t)) = nu*((s-t)*(s-t)) := by
  simp [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
        Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- So a wedge-local squeeze never lowers the boost energy, for
any physical thermal state. -/
theorem energy_gap_nonneg (nu s t : Int) (h : 0 ≤ nu) :
    0 ≤ nu*((s-t)*(s-t)) :=
  Int.mul_nonneg h (sq_nonneg (s-t))

/-- And it vanishes only when there is no squeeze at all. -/
theorem energy_gap_zero_iff_trivial (nu s t : Int) (hnu : 0 < nu)
    (h : nu*((s-t)*(s-t)) = 0) : s = t := by
  rcases Int.mul_eq_zero.mp h with h0 | h0
  · omega
  · rcases Int.mul_eq_zero.mp h0 with h1 | h1 <;> omega

/-- The determinant of the squeezed covariance, which is what the
von Neumann entropy depends on. -/
theorem squeeze_det_identity (nu s t : Int) :
    (nu*s*s) * (nu*t*t) = (nu*nu)*((s*t)*(s*t)) := by
  simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Squeezing is symplectic, so the determinant -- hence the
symplectic eigenvalue, hence the von Neumann entropy -- does not move. -/
theorem squeeze_det_invariant (nu s t : Int) (h : s*t = 1) :
    (nu*s*s) * (nu*t*t) = nu*nu := by
  rw [squeeze_det_identity, h]; simp

end Nariai

#print axioms Nariai.modular_weight_balances
#print axioms Nariai.weight_without_derivatives_fails
#print axioms Nariai.weight_without_derivatives_residue
#print axioms Nariai.positive_spectrum_avoids_zero
#print axioms Nariai.symmetric_spectrum_hits_zero
#print axioms Nariai.packet_positive
#print axioms Nariai.packet_avoids_zero
#print axioms Nariai.packet_sumset_lower_bound
#print axioms Nariai.sq_nonneg
#print axioms Nariai.detector_bounded
#print axioms Nariai.detector_saturates_iff_equal
#print axioms Nariai.energy_gap_identity
#print axioms Nariai.energy_gap_nonneg
#print axioms Nariai.energy_gap_zero_iff_trivial
#print axioms Nariai.squeeze_det_identity
#print axioms Nariai.squeeze_det_invariant
```