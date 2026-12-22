import Target

/-!
Wu's conjecture follows from a finite modular computation. Starting at the
residue of 2^(2^16), advance one progression term by 36 modular squarings.
For each prime up to 271, the initial residue lies on a short periodic orbit.
The sole smaller prime with a zero residue is 67, at progression index 1
modulo 5, which is excluded by the hypothesis.
-/

private def squareIter (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % d
  | k + 1, x =>
    let y := squareIter d k x
    (y * y) % d

private theorem squareIter_mod (d k x : ℕ) :
    squareIter d k x % d = squareIter d k x := by
  cases k <;> simp [squareIter]

private theorem squareIter_add (d i j x : ℕ) :
    squareIter d (i + j) x = squareIter d j (squareIter d i x) := by
  induction j with
  | zero => simp [squareIter, squareIter_mod]
  | succ j ih =>
    change (squareIter d (i + j) x * squareIter d (i + j) x) % d =
      (squareIter d j (squareIter d i x) * squareIter d j (squareIter d i x)) % d
    rw [ih]

private theorem squareIter_eq (d k x : ℕ) :
    squareIter d k x = x ^ (2 ^ k) % d := by
  induction k with
  | zero => simp [squareIter]
  | succ k ih =>
    simp only [squareIter, ih, pow_succ (2 : ℕ), pow_mul, pow_two]
    exact (Nat.mul_mod _ _ _).symm

private def orbit (d n : ℕ) : ℕ :=
  squareIter d (36 * n + 16) 2

private theorem orbit_succ (d n : ℕ) :
    orbit d (n + 1) = squareIter d 36 (orbit d n) := by
  unfold orbit
  rw [show 36 * (n + 1) + 16 = (36 * n + 16) + 36 by omega, squareIter_add]

private theorem orbit_reduce (d t n : ℕ) (ht : 0 < t)
    (period : orbit d t = orbit d 0) :
    orbit d n = orbit d (n % t) := by
  have shift (i : ℕ) : orbit d (t + i) = orbit d i := by
    induction i with
    | zero => simpa using period
    | succ i ih => simp only [Nat.add_succ, orbit_succ, ih]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < t
    · rw [Nat.mod_eq_of_lt h]
    · have hle : t ≤ n := by omega
      have hn : t + (n - t) = n := by omega
      calc
        orbit d n = orbit d (n - t) := by
          conv_lhs => rw [← hn]
          exact shift (n - t)
        _ = orbit d ((n - t) % t) := ih (n - t) (by omega)
        _ = orbit d (n % t) := by
          apply congrArg (orbit d)
          symm
          calc
            n % t = (t + (n - t)) % t := congrArg (· % t) hn.symm
            _ = (n - t) % t := by
              rw [Nat.add_mod]
              simp

private theorem residue_eq (d n : ℕ) :
    (2 ^ (2 ^ (36 * n + 16) + 2) + 3) % d = (orbit d n * 4 + 3) % d := by
  have h : 2 ^ (2 ^ (36 * n + 16)) ≡ orbit d n [MOD d] := by
    simp [Nat.ModEq, orbit, squareIter_eq]
  have h' := (h.mul (Nat.ModEq.refl 4)).add (Nat.ModEq.refl 3)
  simpa [Nat.ModEq, pow_add] using h'

private theorem avoids (d t n : ℕ) (ht : 0 < t)
    (period : orbit d t = orbit d 0)
    (check : ∀ r : Fin t, (orbit d r * 4 + 3) % d ≠ 0) :
    (orbit d n * 4 + 3) % d ≠ 0 := by
  rw [orbit_reduce d t n ht period]
  exact check ⟨n % t, Nat.mod_lt n ht⟩

private theorem avoids67 (n : ℕ) (hn : n % 5 ≠ 1) :
    (orbit 67 n * 4 + 3) % 67 ≠ 0 := by
  rw [orbit_reduce 67 5 n (by decide) (by decide +kernel)]
  have check : ∀ r : Fin 5, r.val ≠ 1 → (orbit 67 r * 4 + 3) % 67 ≠ 0 := by
    decide +kernel
  exact check ⟨n % 5, Nat.mod_lt n (by decide)⟩ hn

/-- A period of the initial modular squaring residue for each prime below 271. -/
private def periodFor : ℕ → ℕ
  | 103 | 137 | 239 => 2
  | 163 => 3
  | 23 | 67 | 83 | 89 | 101 | 151 | 199 => 5
  | 59 | 173 | 197 | 227 | 233 => 7
  | 47 | 139 | 179 | 269 => 11
  | 107 => 13
  | 251 => 25
  | 167 => 41
  | 263 => 65
  | _ => 1

private theorem primeCertificate :
    ∀ p : Fin 271, p.val.Prime → p.val ≠ 67 →
      0 < periodFor p.val ∧
      orbit p.val (periodFor p.val) = orbit p.val 0 ∧
      (∀ r : Fin (periodFor p.val), (orbit p.val r * 4 + 3) % p.val ≠ 0) := by
  decide +kernel

private theorem avoidsSmallPrime (p n : ℕ) (hp : p.Prime) (hsmall : p < 271)
    (hn : n % 5 ≠ 1) : (orbit p n * 4 + 3) % p ≠ 0 := by
  by_cases h67 : p = 67
  · subst p
    exact avoids67 n hn
  · obtain ⟨hpos, period, check⟩ := primeCertificate ⟨p, hsmall⟩ hp h67
    exact avoids p (periodFor p) n hpos period check

private theorem divisible271 (n : ℕ) :
    271 ∣ 2 ^ (2 ^ (36 * n + 16) + 2) + 3 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [residue_eq, orbit_reduce 271 1 n (by decide) (by decide)]
  simp only [Nat.mod_one]
  decide

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  let N := 2 ^ (2 ^ (36 * n + 16) + 2) + 3
  change N.minFac = 271
  have hN : N ≠ 1 :=
    Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_left 3 _))
  have hp : N.minFac.Prime := Nat.minFac_prime hN
  have hdvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hle : N.minFac ≤ 271 := Nat.minFac_le_of_dvd (by decide) (divisible271 n)
  by_contra h
  have hlt : N.minFac < 271 := by omega
  have hbad := avoidsSmallPrime N.minFac n hp hlt hn
  have hzero : N % N.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
  change (2 ^ (2 ^ (36 * n + 16) + 2) + 3) % N.minFac = 0 at hzero
  rw [residue_eq] at hzero
  exact hbad hzero
