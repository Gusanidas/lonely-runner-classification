module

public import Spectrum.Task3.Restore

@[expose] public section

namespace Spectrum.Work3

theorem shifted_preliminary {M a k : ℕ} (hk : 2 ≤ k) (small : 2*k*a < M) :
    PreliminaryBound M a k := by
  rw [mul_assoc] at small
  by_cases two : k = 2
  · subst k; exact Or.inl ⟨rfl,by omega⟩
  right
  rw [mul_assoc]
  exact ⟨by omega,by omega⟩

theorem shiftRestore : DyadicGoal → ShiftRestoreGoal := by
  intro dyadic M V h big shifted
  unfold cutoff at big
  obtain ⟨K,rows,short⟩ := choose_rows h (fun e l => 2*l*e < M) (by
    intro e he
    obtain ⟨l,hl,lt,mem⟩ := shifted e he
    exact ⟨l,hl,mem,shifted_preliminary hl lt,lt⟩)
  apply rows.paired
  intro a ha ham hk
  by_contra! bad
  let m := K a*a/2
  obtain ⟨low,above⟩ := offender_bounds ha hk bad
  have small := short a ha ham hk
  rw [mul_assoc] at small
  obtain ⟨p,q,r,hp,hq,hr,mp,pq,qr,rm⟩ := dyadic m (by unfold m; omega)
  have sq : M < p*p := by
    unfold m at mp
    have := Nat.mul_le_mul_right p (show 8 ≤ p by omega)
    omega
  apply rows.three_primes ha ham hk hp hq hr pq qr sq
  intro F hf fp fr cp
  unfold m at mp rm
  have u : TestUnit M a (K a) F := ⟨by omega,by omega,by omega,cp⟩
  refine ⟨u,fun e he hem hl => ?_⟩
  by_cases eq : e = a
  · subst e; exact safe_target u
  have bound := short e he hem hl
  rw [mul_assoc] at bound
  exact ⟨safe_prime_integral hf ha u.1 he (by omega) eq, fun _ => by omega⟩

end Spectrum.Work3
