import DrsConjecture.TailDeterminant

namespace DrsConjecture

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The unshifted local energy identity, retaining the two monotonicity slacks
in `step_slacks`. These terms can be dropped when taking a lower bound. -/
theorem small_local_energy_identity (C : CanonicalDrs H) (k : ℕ) (θ : ℝ) (hθ : θ < 2) :
    let i := (k:ℝ)+1
    let t := (k:ℝ)*C.lam
    let u := i*C.lam
    let D := C.d k-C.d (k+1)
    let B := C.a k-C.a (k+1)
    E_pot C k - E_pot C (k+1) =
      step_slacks C k + θ/(2*C.r)*(C.lam*‖C.a k‖^2+u*‖B‖^2)
      + (2-θ)*C.lam/(2*C.r)*‖C.a k + (2*C.r*i/(2-θ)) • D‖^2
      + i*(2*(1+t)-(C.lam+2*C.r/(2-θ))*u)*‖D‖^2
      + i*(2*t/C.r-2+(2-θ)*C.lam/(2*C.r))*‖B‖^2 := by
  intro i t u D B
  have h := V_pot_diff_identity C k
  change (E_pot C k-t/C.r*‖C.a k‖^2) -
    (E_pot C (k+1)-((k+1:ℕ):ℝ)*C.lam/C.r*‖C.a (k+1)‖^2) = _ at h
  have han : C.a (k+1) = C.a k-B := by dsimp only [B]; abel
  have halg (a d b : H) (j l r : ℝ) (hj : j ≠ 0) (hl : l ≠ 0) (hr : r ≠ 0) :
      2*l/r*‖a+(r*j/2) • d-(j/2) • b‖^2
      + l*j^2*((2-l+2*(1-l)/(j*l)-r/2)*‖d‖^2+inner ℝ d b+
        (2/r-2/(j*l)-1/(2*r))*‖b‖^2)
      + (j-1)*l/r*‖a‖^2-j*l/r*‖a-b‖^2 =
      θ/(2*r)*(l*‖a‖^2+j*l*‖b‖^2)
      + (2-θ)*l/(2*r)*‖a + (2*r*j/(2-θ)) • d‖^2
      + j*(2*(1+(j-1)*l)-(l+2*r/(2-θ))*(j*l))*‖d‖^2
      + j*(2*((j-1)*l)/r-2+(2-θ)*l/(2*r))*‖b‖^2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
      inner_add_right, real_inner_smul_right, real_inner_comm]
    field_simp [hr, hl, hj, (sub_pos.mpr hθ).ne']
    ring
  have hi : 0 < i := by dsimp only [i]; positivity
  have g := halg (C.a k) D B i C.lam C.r hi.ne' C.hlam.ne' C.hr.ne'
  have ht : (i-1)*C.lam = t := by simp [i,t]
  rw [ht] at g
  change (E_pot C k-t/C.r*‖C.a k‖^2) -
    (E_pot C (k+1)-((k+1:ℕ):ℝ)*C.lam/C.r*‖C.a (k+1)‖^2) =
    step_slacks C k + (2*C.lam/C.r)*‖C.a k+(C.r*i/2) • D-(i/2) • B‖^2 +
      (C.lam*i^2)*((2-C.lam+2*(1-C.lam)/(i*C.lam)-C.r/2)*‖D‖^2+inner ℝ D B+
        (2/C.r-2/(i*C.lam)-1/(2*C.r))*‖B‖^2) at h
  calc
    _ = step_slacks C k + (2*C.lam/C.r*‖C.a k+(C.r*i/2) • D-(i/2) • B‖^2
      + C.lam*i^2*((2-C.lam+2*(1-C.lam)/(i*C.lam)-C.r/2)*‖D‖^2+inner ℝ D B+
        (2/C.r-2/(i*C.lam)-1/(2*C.r))*‖B‖^2)
      + t/C.r*‖C.a k‖^2-i*C.lam/C.r*‖C.a k-B‖^2) := by
        rw [← han]
        rw [Nat.cast_add_one] at h
        linarith only [h]
    _ = _ := by rw [g]; dsimp only [u]; ring

end DrsConjecture
