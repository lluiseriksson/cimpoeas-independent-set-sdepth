/-
  Pure-Init Lean 4.36.0 formalization for:
  "Refuting Cimpoeas's Conjecture on the Stanley Depth of the Monomial Ideal
   of Independent Sets of a Graph" (Lluis Eriksson, 2026)

  Zero Mathlib, zero native_decide, zero sorry, warningAsError = true.
-/

namespace CimpoeasIndepSdepth

/-- Standard binomial coefficient via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Fast multiplicative binomial coefficient: (n * (n-1) * ... * (n-k+1)) / k!. -/
def fallProd : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 =>
    if n < k + 1 then 0
    else n * fallProd (n - 1) k

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

def chooseFast (n k : Nat) : Nat :=
  fallProd n k / fact k

theorem fact_pos : ∀ k : Nat, 0 < fact k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (fact_pos k)

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    simp [choose, choose_eq_zero_of_lt h1, choose_eq_zero_of_lt h2]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp [choose, choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by simp [choose, choose_one n]; omega

theorem mul_choose_succ_pascal : ∀ (a b : Nat), (b + 1) * choose (a + 1) (b + 1) = (a + 1) * choose a b
  | 0, 0 => by decide
  | 0, b + 1 => by simp [choose]
  | a + 1, 0 => by
    have h1 : choose (a + 2) 1 = a + 2 := choose_one (a + 2)
    have h0 : choose (a + 1) 0 = 1 := rfl
    rw [Nat.zero_add, Nat.one_mul, h1, h0, Nat.mul_one]
  | a + 1, b + 1 => by
    have ih1 := mul_choose_succ_pascal a b
    have ih2 := mul_choose_succ_pascal a (b + 1)
    change (b + 2) * (choose (a + 1) (b + 1) + choose (a + 1) (b + 2)) =
           (a + 2) * (choose a b + choose a (b + 1))
    have e1 : (b + 2) * choose (a + 1) (b + 1) =
              (b + 1) * choose (a + 1) (b + 1) + choose (a + 1) (b + 1) :=
      Nat.succ_mul (b + 1) _
    have e2 : (a + 2) * choose a b = (a + 1) * choose a b + choose a b :=
      Nat.succ_mul (a + 1) _
    have e3 : (a + 2) * choose a (b + 1) = (a + 1) * choose a (b + 1) + choose a (b + 1) :=
      Nat.succ_mul (a + 1) _
    have hpas : choose (a + 1) (b + 1) = choose a b + choose a (b + 1) := rfl
    rw [Nat.mul_add, e1, ih1, ih2, Nat.mul_add, e2, e3, hpas]
    omega

theorem fallProd_eq_choose_mul_fact : ∀ (n k : Nat), fallProd n k = choose n k * fact k
  | n, 0 => by simp [fallProd, choose, fact]
  | 0, k + 1 => by simp [fallProd, choose, fact]
  | n + 1, k + 1 => by
    unfold fallProd
    by_cases hlt : n + 1 < k + 1
    · rw [ite_eq_left hlt, choose_eq_zero_of_lt hlt, Nat.zero_mul]
    · rw [ite_eq_right hlt, Nat.add_sub_cancel, fallProd_eq_choose_mul_fact n k]
      change (n + 1) * (choose n k * fact k) = choose (n + 1) (k + 1) * ((k + 1) * fact k)
      have hmul := mul_choose_succ_pascal n k
      calc (n + 1) * (choose n k * fact k)
          = ((n + 1) * choose n k) * fact k := (Nat.mul_assoc _ _ _).symm
        _ = ((k + 1) * choose (n + 1) (k + 1)) * fact k := by rw [hmul]
        _ = choose (n + 1) (k + 1) * ((k + 1) * fact k) := by
            rw [Nat.mul_comm (k + 1) _, Nat.mul_assoc]

theorem chooseFast_eq_choose (n k : Nat) : chooseFast n k = choose n k := by
  unfold chooseFast
  rw [fallProd_eq_choose_mul_fact]
  exact Nat.mul_div_cancel _ (fact_pos k)

theorem choose_symm : ∀ (a b : Nat), b ≤ a → choose a b = choose a (a - b)
  | 0, b, hb => by have := Nat.eq_zero_of_le_zero hb; subst this; rfl
  | a + 1, 0, _ => by simp [choose, choose_self]
  | a + 1, b + 1, hb => by
    by_cases htop : b = a
    · subst htop
      rw [Nat.sub_self, choose_self]
      rfl
    · have hlt : b < a := Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ hb) htop
      have h1 := choose_symm a b (Nat.le_of_lt hlt)
      have h2 := choose_symm a (b + 1) hlt
      have hs1 : a + 1 - (b + 1) = a - b := by omega
      have hs2 : a - b = (a - (b + 1)) + 1 := by omega
      rw [hs1, hs2]
      change choose a b + choose a (b + 1) =
             choose a (a - (b + 1)) + choose a ((a - (b + 1)) + 1)
      rw [← hs2, h1, h2, Nat.add_comm]

theorem sub_mul_choose (n k : Nat) (h : k ≤ n) :
    (n - k) * choose n k = n * choose (n - 1) k := by
  cases n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk; simp [choose]
  | succ n' =>
    by_cases heq : k = n' + 1
    · subst heq
      rw [Nat.sub_self, Nat.zero_mul, Nat.add_sub_cancel,
          choose_eq_zero_of_lt (Nat.lt_succ_self n'), Nat.mul_zero]
    · have hk : k ≤ n' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      have h1 := choose_symm (n' + 1) k (Nat.le_succ_of_le hk)
      have h2 := choose_symm n' k hk
      rw [Nat.add_sub_cancel]
      rw [h1, h2]
      have hpos : n' + 1 - k = (n' - k) + 1 := by omega
      rw [hpos]
      exact mul_choose_succ_pascal n' (n' - k)

theorem choose_le_choose_of_le_left : ∀ {a b : Nat} (k : Nat), a ≤ b → choose a k ≤ choose b k
  | a, b, 0, _ => by simp [choose]
  | a, 0, k + 1, h => by
    have ha : a = 0 := Nat.eq_zero_of_le_zero h
    subst ha; exact Nat.le_refl _
  | a, b' + 1, k + 1, h => by
    by_cases hab : a = b' + 1
    · subst hab; exact Nat.le_refl _
    · have hle : a ≤ b' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hab)
      have h1 : choose a (k + 1) ≤ choose b' (k + 1) := choose_le_choose_of_le_left (k + 1) hle
      exact Nat.le_trans h1 (Nat.le_add_left _ _)

/-- Sum over i in [0, m] (m + 1 terms: f 0 + ... + f m). -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | m + 1, f => sumNat m f + f (m + 1)

theorem sumNat_le_sumNat {m : Nat} {f g : Nat → Nat} (h : ∀ i, i ≤ m → f i ≤ g i) :
    sumNat m f ≤ sumNat m g := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m' ih =>
    unfold sumNat
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ m'))))
      (h (m' + 1) (Nat.le_refl _))

/-- Chu-Vandermonde identity: sum_{j=0}^k choose n j * choose m (k - j) = choose (n + m) k. -/
theorem chu_vandermonde : ∀ (n m k : Nat),
    sumNat k (fun j => choose n j * choose m (k - j)) = choose (n + m) k
  | 0, m, k => by
    cases k with
    | zero => simp [sumNat, choose]
    | succ k' =>
      change sumNat k' (fun j => choose 0 j * choose m (k' + 1 - j)) +
             choose 0 (k' + 1) * choose m (k' + 1 - (k' + 1)) = choose (0 + m) (k' + 1)
      have hz : choose 0 (k' + 1) = 0 := rfl
      rw [hz, Nat.zero_mul, Nat.add_zero]
      have hterm : ∀ r : Nat, sumNat r (fun j => choose 0 j * choose m (k' + 1 - j)) =
                              choose m (k' + 1) := by
        intro r
        induction r with
        | zero => simp [sumNat, choose]
        | succ r' ihr =>
          change sumNat r' (fun j => choose 0 j * choose m (k' + 1 - j)) +
                 choose 0 (r' + 1) * choose m (k' + 1 - (r' + 1)) = choose m (k' + 1)
          have hz2 : choose 0 (r' + 1) = 0 := rfl
          rw [hz2, Nat.zero_mul, Nat.add_zero]; exact ihr
      rw [hterm k', Nat.zero_add]
  | n + 1, m, 0 => by simp [sumNat, choose]
  | n + 1, m, k + 1 => by
    have hsplit : ∀ r : Nat,
        sumNat r (fun j => choose (n + 1) j * choose m (k + 1 - j)) =
        match r with
        | 0 => choose m (k + 1)
        | r' + 1 => sumNat r' (fun j => choose n j * choose m (k - j)) +
                    sumNat (r' + 1) (fun j => choose n j * choose m (k + 1 - j)) := by
      intro r
      induction r with
      | zero => simp [sumNat, choose]
      | succ r' ihr =>
        cases r' with
        | zero =>
          simp [sumNat, choose, Nat.add_mul]; omega
        | succ r'' =>
          change sumNat (r'' + 1) (fun j => choose (n + 1) j * choose m (k + 1 - j)) +
                 choose (n + 1) (r'' + 2) * choose m (k + 1 - (r'' + 2)) =
                 (sumNat r'' (fun j => choose n j * choose m (k - j)) +
                  choose n (r'' + 1) * choose m (k - (r'' + 1))) +
                 (sumNat (r'' + 1) (fun j => choose n j * choose m (k + 1 - j)) +
                  choose n (r'' + 2) * choose m (k + 1 - (r'' + 2)))
          rw [ihr]
          change (sumNat r'' (fun j => choose n j * choose m (k - j)) +
                  sumNat (r'' + 1) (fun j => choose n j * choose m (k + 1 - j))) +
                 (choose n (r'' + 1) + choose n (r'' + 2)) * choose m (k + 1 - (r'' + 2)) = _
          rw [Nat.add_mul]
          have hsub : k + 1 - (r'' + 2) = k - (r'' + 1) := by omega
          have hrew : choose n (r'' + 1) * choose m (k + 1 - (r'' + 2)) =
                      choose n (r'' + 1) * choose m (k - (r'' + 1)) := by rw [hsub]
          rw [hrew]; omega
    have hs := hsplit (k + 1)
    change sumNat (k + 1) (fun j => choose (n + 1) j * choose m (k + 1 - j)) = _
    rw [hs]
    change sumNat k (fun j => choose n j * choose m (k - j)) +
           sumNat (k + 1) (fun j => choose n j * choose m (k + 1 - j)) =
           choose (n + 1 + m) (k + 1)
    rw [chu_vandermonde n m k, chu_vandermonde n m (k + 1)]
    have heq : n + 1 + m = (n + m) + 1 := by omega
    rw [heq]; rfl

/-- Main binomial term B_k(n, q) = choose(n + q + k - 1, q - 1). -/
def binomMain (n q k : Nat) : Nat :=
  if q = 0 then 0 else choose (n + q + k - 1) (q - 1)

/-- Residue term R_k(n, q) = sum_{j=0}^{q-1} choose(n, j) * choose(q - j + k - 1, q - 1 - j). -/
def resTerm (n q k : Nat) : Nat :=
  if q = 0 then 0
  else sumNat (q - 1) (fun j => choose n j * choose (q - j + k - 1) (q - 1 - j))

/-- Tail term T_k(n, q) = sum_{j=q+k}^n choose(n, j) * choose(j - q, k). -/
def tailTerm (n q k : Nat) : Nat :=
  sumNat n (fun j => if q + k ≤ j then choose n j * choose (j - q) k else 0)

theorem binomMain_eq_sum (n q k : Nat) (hq : 1 ≤ q) :
    binomMain n q k = sumNat (q - 1) (fun j => choose n j * choose (q + k - 1) (q - 1 - j)) := by
  unfold binomMain
  rw [ite_eq_right (by omega)]
  have hsum : n + (q + k - 1) = n + q + k - 1 := by omega
  rw [← hsum]
  exact (chu_vandermonde n (q + k - 1) (q - 1)).symm

/-- Universal inequality: R_k(n, q) <= B_k(n, q) for ALL n, k and ALL q >= 1. -/
theorem resTerm_le_binomMain (n q k : Nat) (hq : 1 ≤ q) :
    resTerm n q k ≤ binomMain n q k := by
  rw [binomMain_eq_sum n q k hq]
  unfold resTerm
  rw [ite_eq_right (by omega)]
  apply sumNat_le_sumNat
  intro j _
  apply Nat.mul_le_mul_left
  apply choose_le_choose_of_le_left
  omega

/-- Decomposed Hilbert/quasi-depth coefficient for E_n:
    beta_{n+k}^{2n-q}(T/I(E_n)) = (B_k(n,q) - R_k(n,q)) - (-1)^k * T_k(n,q). -/
def betaEnDecomp (n q k : Nat) : Int :=
  let diff : Int := (binomMain n q k : Int) - (resTerm n q k : Int)
  if k % 2 = 0 then diff - (tailTerm n q k : Int)
  else diff + (tailTerm n q k : Int)

/-- Universal Odd-k Nonnegativity Theorem:
    For ALL n, ALL q >= 1, and ALL odd k, beta_{n+k}^{2n-q}(T/I(E_n)) >= 0. -/
theorem odd_k_nonneg (n q k : Nat) (hq : 1 ≤ q) (hodd : k % 2 = 1) :
    0 ≤ betaEnDecomp n q k := by
  unfold betaEnDecomp
  rw [ite_eq_right (by omega)]
  have hle : resTerm n q k ≤ binomMain n q k := resTerm_le_binomMain n q k hq
  omega

/-- Direct degree-2 negative term S_2(n, q) = [t^2] (2 - t)^n / (1 - t)^q. -/
def S2_direct (n q : Nat) : Int :=
  (2 ^ n : Int) * (choose (q + 1) 2 : Int)
  - (n : Int) * (2 ^ (n - 1) : Int) * (q : Int)
  + (choose n 2 : Int) * (2 ^ (n - 2) : Int)

/-- Closed form S_2(n, q) = 2^{n-3} * ((n - 2q)^2 + 4q - n). -/
def S2_closed (n q : Nat) : Int :=
  (2 ^ (n - 3) : Int) * (((n : Int) - 2 * q) ^ 2 + 4 * q - n)

theorem two_mul_choose_two : ∀ m : Nat, 2 * choose m 2 = m * (m - 1)
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have ih := two_mul_choose_two (m + 1)
    change 2 * (choose (m + 1) 1 + choose (m + 1) 2) = (m + 2) * (m + 1)
    rw [Nat.mul_add, choose_one (m + 1), ih]
    simp only [Nat.add_sub_cancel]
    have h : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
      rw [Nat.add_mul, Nat.mul_comm m (m + 1), Nat.add_comm]
    rw [h]; omega

theorem S2_closed_form (n q : Nat) (hn : 3 ≤ n) :
    S2_direct n q = S2_closed n q := by
  unfold S2_direct S2_closed
  have h1 : (2 : Int) ^ (n - 2) = 2 * (2 : Int) ^ (n - 3) := by
    have he : n - 2 = (n - 3) + 1 := by omega
    rw [he, Int.pow_succ, Int.mul_comm]
  have h2 : (2 : Int) ^ (n - 1) = 4 * (2 : Int) ^ (n - 3) := by
    have he : n - 1 = (n - 2) + 1 := by omega
    rw [he, Int.pow_succ, h1, Int.mul_comm (2 * _) 2, ← Int.mul_assoc]
    rfl
  have h3 : (2 : Int) ^ n = 8 * (2 : Int) ^ (n - 3) := by
    have he : n = (n - 1) + 1 := by omega
    have hr : (2 : Int) ^ n = (2 : Int) ^ (n - 1) * 2 := by
      conv => lhs; rw [he]
      exact Int.pow_succ 2 (n - 1)
    rw [hr, h2, Int.mul_comm (4 * _) 2, ← Int.mul_assoc]
    rfl
  rw [h3, h2, h1]
  have hc1 : (2 : Int) * (choose (q + 1) 2 : Int) = (q : Int) * (q + 1) := by
    have h := two_mul_choose_two (q + 1)
    have h' : ((2 * choose (q + 1) 2 : Nat) : Int) = (((q + 1) * q : Nat) : Int) := by
      rw [h]; simp
    push_cast at h'
    rw [Int.mul_comm (q : Int) ((q : Int) + 1)]
    exact h'
  have hc2 : (2 : Int) * (choose n 2 : Int) = (n : Int) * ((n : Int) - 1) := by
    have h := two_mul_choose_two n
    have h' : ((2 * choose n 2 : Nat) : Int) = ((n * (n - 1) : Nat) : Int) := by rw [h]
    have hsub : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    rw [Int.natCast_mul, Int.natCast_mul, hsub] at h'
    exact h'
  let P : Int := (2 : Int) ^ (n - 3)
  change 8 * P * (choose (q + 1) 2 : Int) - (n : Int) * (4 * P) * (q : Int) +
         (choose n 2 : Int) * (2 * P) =
         P * (((n : Int) - 2 * q) ^ 2 + 4 * q - n)
  have hlhs :
      8 * P * (choose (q + 1) 2 : Int) - (n : Int) * (4 * P) * (q : Int) +
      (choose n 2 : Int) * (2 * P) =
      P * (4 * (2 * (choose (q + 1) 2 : Int)) - 4 * (n : Int) * (q : Int) +
           2 * (choose n 2 : Int)) := by
    rw [Int.mul_add, Int.mul_sub]
    have t1 : P * (4 * (2 * (choose (q + 1) 2 : Int))) = 8 * P * (choose (q + 1) 2 : Int) := by
      have : (4 : Int) * (2 * (choose (q + 1) 2 : Int)) = 8 * (choose (q + 1) 2 : Int) := by
        rw [← Int.mul_assoc]; rfl
      rw [this, ← Int.mul_assoc, Int.mul_comm P 8]
    have t2 : P * (4 * (n : Int) * (q : Int)) = (n : Int) * (4 * P) * (q : Int) := by
      calc P * (4 * (n : Int) * (q : Int))
          = (P * 4) * (n : Int) * (q : Int) := by rw [← Int.mul_assoc, ← Int.mul_assoc]
        _ = (4 * P) * (n : Int) * (q : Int) := by rw [Int.mul_comm P 4]
        _ = (n : Int) * (4 * P) * (q : Int) := by rw [Int.mul_comm (4 * P) (n : Int)]
    have t3 : P * (2 * (choose n 2 : Int)) = (choose n 2 : Int) * (2 * P) := by
      rw [Int.mul_comm P (2 * (choose n 2 : Int)), Int.mul_assoc 2 (choose n 2 : Int) P,
          Int.mul_comm (choose n 2 : Int) P, ← Int.mul_assoc 2 P (choose n 2 : Int),
          Int.mul_comm (2 * P) (choose n 2 : Int)]
    rw [t1, t2, t3]
  rw [hlhs, hc1, hc2]
  congr 1
  have sq : ((n : Int) - 2 * q) ^ 2 = (n : Int) * n - 4 * (n * q) + 4 * (q * q) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : (n : Int) * (2 * q) = 2 * (n * q) := by ac_rfl
    have a2 : 2 * (q : Int) * n = 2 * (n * q) := by ac_rfl
    have a3 : 2 * (q : Int) * (2 * q) = 4 * (q * q) := by
      rw [show 2 * (q : Int) * (2 * q) = (2 * 2) * (q * q) by ac_rfl]
      rfl
    rw [a1, a2, a3]; omega
  have e1 : 4 * ((q : Int) * (q + 1)) = 4 * (q * q) + 4 * q := by
    rw [Int.mul_add, Int.mul_one, Int.mul_add]
  have e2 : (n : Int) * ((n : Int) - 1) = (n : Int) * n - n := by
    rw [Int.mul_sub, Int.mul_one]
  rw [sq, e1, e2, Int.mul_assoc 4 (n : Int) (q : Int)]
  omega

/-- Fast exact beta_{n+2}^{2n-q}(T/I(E_n)) using chooseFast and S2_closed. -/
def beta2En (n q : Nat) : Int :=
  (chooseFast (n + q + 1) (q - 1) : Int) - S2_closed n q

/-- Exact identity relating choose(n+q+6, q+1) and choose(n+q-1, q-1) for step n -> n+5, q -> q+2. -/
theorem step5_exact_id (n q : Nat) (hq : 1 ≤ q) :
    q * (q + 1) * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * choose (n + q + 6) (q + 1) =
    (n + q) * (n + q + 1) * (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) * (n + q + 6) *
    choose (n + q - 1) (q - 1) := by
  have u1 : q * (q + 1) * choose (n + q + 1) (q + 1) =
            (n + q) * (n + q + 1) * choose (n + q - 1) (q - 1) := by
    have e1 := mul_choose_succ_pascal (n + q) q
    have e2 := mul_choose_succ_pascal (n + q - 1) (q - 1)
    rw [Nat.sub_add_cancel hq, Nat.sub_add_cancel (by omega : 1 ≤ n + q)] at e2
    calc q * (q + 1) * choose (n + q + 1) (q + 1)
        = q * ((q + 1) * choose (n + q + 1) (q + 1)) := Nat.mul_assoc _ _ _
      _ = q * ((n + q + 1) * choose (n + q) q) := by rw [e1]
      _ = (n + q + 1) * (q * choose (n + q) q) := Nat.mul_left_comm _ _ _
      _ = (n + q + 1) * ((n + q) * choose (n + q - 1) (q - 1)) := by rw [e2]
      _ = (n + q) * (n + q + 1) * choose (n + q - 1) (q - 1) := by
            rw [Nat.mul_left_comm (n + q + 1) (n + q), ← Nat.mul_assoc]
  have up : ∀ j : Nat, (n + j + 1) * choose (n + q + j + 2) (q + 1) =
                       (n + q + j + 2) * choose (n + q + j + 1) (q + 1) := fun j => by
    have h := sub_mul_choose (n + q + j + 2) (q + 1) (by omega)
    have e1 : n + q + j + 2 - (q + 1) = n + j + 1 := by omega
    have e2 : n + q + j + 2 - 1 = n + q + j + 1 := by omega
    rw [e1, e2] at h; exact h
  have u2 : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * choose (n + q + 6) (q + 1) =
            (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) * (n + q + 6) *
            choose (n + q + 1) (q + 1) := by
    have h0 := up 0; have h1 := up 1; have h2 := up 2; have h3 := up 3; have h4 := up 4
    calc (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * choose (n + q + 6) (q + 1)
        = (n + 1) * (n + 2) * (n + 3) * (n + 4) * ((n + 5) * choose (n + q + 6) (q + 1)) := by
            rw [Nat.mul_assoc]
      _ = (n + 1) * (n + 2) * (n + 3) * (n + 4) * ((n + q + 6) * choose (n + q + 5) (q + 1)) := by
            rw [h4]
      _ = (n + q + 6) * ((n + 1) * (n + 2) * (n + 3) * ((n + 4) * choose (n + q + 5) (q + 1))) := by
            rw [Nat.mul_left_comm _ (n + q + 6), Nat.mul_assoc]
      _ = (n + q + 6) * ((n + 1) * (n + 2) * (n + 3) * ((n + q + 5) * choose (n + q + 4) (q + 1))) := by
            rw [h3]
      _ = (n + q + 5) * ((n + q + 6) * ((n + 1) * (n + 2) * ((n + 3) * choose (n + q + 4) (q + 1)))) := by
            rw [Nat.mul_left_comm _ (n + q + 5), Nat.mul_left_comm (n + q + 6), Nat.mul_assoc]
      _ = (n + q + 5) * ((n + q + 6) * ((n + 1) * (n + 2) * ((n + q + 4) * choose (n + q + 3) (q + 1)))) := by
            rw [h2]
      _ = (n + q + 4) * ((n + q + 5) * ((n + q + 6) * ((n + 1) * ((n + 2) * choose (n + q + 3) (q + 1))))) := by
            rw [Nat.mul_left_comm _ (n + q + 4), Nat.mul_left_comm (n + q + 6),
                Nat.mul_left_comm (n + q + 5), Nat.mul_assoc]
      _ = (n + q + 4) * ((n + q + 5) * ((n + q + 6) * ((n + 1) * ((n + q + 3) * choose (n + q + 2) (q + 1))))) := by
            rw [h1]
      _ = (n + q + 3) * ((n + q + 4) * ((n + q + 5) * ((n + q + 6) * ((n + 1) * choose (n + q + 2) (q + 1))))) := by
            rw [Nat.mul_left_comm _ (n + q + 3), Nat.mul_left_comm (n + q + 6),
                Nat.mul_left_comm (n + q + 5), Nat.mul_left_comm (n + q + 4)]
      _ = (n + q + 3) * ((n + q + 4) * ((n + q + 5) * ((n + q + 6) * ((n + q + 2) * choose (n + q + 1) (q + 1))))) := by
            rw [h0]
      _ = (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) * (n + q + 6) * choose (n + q + 1) (q + 1) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm (n + q + 2)]
  calc q * (q + 1) * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * choose (n + q + 6) (q + 1)
      = q * (q + 1) * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * choose (n + q + 6) (q + 1)) := by
          simp only [Nat.mul_assoc]
    _ = q * (q + 1) * ((n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) * (n + q + 6) *
                       choose (n + q + 1) (q + 1)) := by rw [u2]
    _ = (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) * (n + q + 6) *
        (q * (q + 1) * choose (n + q + 1) (q + 1)) := by
          rw [Nat.mul_left_comm (q * (q + 1))]
    _ = (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) * (n + q + 6) *
        ((n + q) * (n + q + 1) * choose (n + q - 1) (q - 1)) := by rw [u1]
    _ = (n + q) * (n + q + 1) * (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) * (n + q + 6) *
        choose (n + q - 1) (q - 1) := by
          simp only [Nat.mul_assoc]
          ac_rfl

/-- Exact step inequality for q = floor(2n/5): for ALL n >= 21,
    32 * choose(n + q - 1, q - 1) <= choose(n + q + 6, q + 1). -/
theorem step_ub_5 (n q : Nat) (hn : 21 ≤ n) (hq_lo : 2 * n ≤ 5 * q + 4) (hq_hi : 5 * q ≤ 2 * n) :
    32 * choose (n + q - 1) (q - 1) ≤ choose (n + q + 6) (q + 1) := by
  have hq : 1 ≤ q := by omega
  have h0 : 5 * (n + 1) ≤ 4 * (n + q) := by omega
  have h1 : 5 * (n + 2) ≤ 4 * (n + q + 1) := by omega
  have h2 : 5 * (n + 3) ≤ 4 * (n + q + 2) := by omega
  have h3 : 5 * (n + 4) ≤ 4 * (n + q + 3) := by omega
  have h4 : 5 * (n + 5) ≤ 4 * (n + q + 4) := by omega
  have h5 : 7 * q ≤ 2 * (n + q + 5) := by omega
  have h6 : 7 * (q + 1) ≤ 2 * (n + q + 6) := by omega
  have hmul :
      (5 * (n + 1)) * (5 * (n + 2)) * (5 * (n + 3)) * (5 * (n + 4)) * (5 * (n + 5)) *
      (7 * q) * (7 * (q + 1)) ≤
      (4 * (n + q)) * (4 * (n + q + 1)) * (4 * (n + q + 2)) * (4 * (n + q + 3)) *
      (4 * (n + q + 4)) * (2 * (n + q + 5)) * (2 * (n + q + 6)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul h0 h1) h2) h3) h4) h5) h6
  let D : Nat := q * (q + 1) * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)
  let N : Nat := (n + q) * (n + q + 1) * (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) * (n + q + 6)
  have hL :
      (5 * (n + 1)) * (5 * (n + 2)) * (5 * (n + 3)) * (5 * (n + 4)) * (5 * (n + 5)) *
      (7 * q) * (7 * (q + 1)) = 153125 * D := by
    have : (5 * (n + 1)) * (5 * (n + 2)) * (5 * (n + 3)) * (5 * (n + 4)) * (5 * (n + 5)) *
           (7 * q) * (7 * (q + 1)) = (5 * 5 * 5 * 5 * 5 * 7 * 7) * D := by
      simp only [D]; ac_rfl
    exact this
  have hR :
      (4 * (n + q)) * (4 * (n + q + 1)) * (4 * (n + q + 2)) * (4 * (n + q + 3)) *
      (4 * (n + q + 4)) * (2 * (n + q + 5)) * (2 * (n + q + 6)) = 4096 * N := by
    have : (4 * (n + q)) * (4 * (n + q + 1)) * (4 * (n + q + 2)) * (4 * (n + q + 3)) *
           (4 * (n + q + 4)) * (2 * (n + q + 5)) * (2 * (n + q + 6)) =
           (4 * 4 * 4 * 4 * 4 * 2 * 2) * N := by
      simp only [N]; ac_rfl
    exact this
  rw [hL, hR] at hmul
  have hDN : 32 * D ≤ N := by omega
  have hid : D * choose (n + q + 6) (q + 1) = N * choose (n + q - 1) (q - 1) :=
    step5_exact_id n q hq
  have hD_pos : 0 < D := by
    simp only [D]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hstep : D * (32 * choose (n + q - 1) (q - 1)) ≤ D * choose (n + q + 6) (q + 1) := by
    rw [hid, ← Nat.mul_assoc, Nat.mul_comm D 32]
    exact Nat.mul_le_mul_right _ hDN
  exact Nat.le_of_mul_le_mul_left hstep hD_pos

/-- Exact identity for step n -> n+7, q -> q+2. -/
theorem step7_exact_id (n q : Nat) (hq : 1 ≤ q) :
    q * (q + 1) * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) *
    choose (n + q + 8) (q + 1) =
    (n + q) * (n + q + 1) * (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) *
    (n + q + 6) * (n + q + 7) * (n + q + 8) *
    choose (n + q - 1) (q - 1) := by
  have up : ∀ j : Nat, (n + j + 1) * choose (n + q + j + 2) (q + 1) =
                       (n + q + j + 2) * choose (n + q + j + 1) (q + 1) := fun j => by
    have h := sub_mul_choose (n + q + j + 2) (q + 1) (by omega)
    have e1 : n + q + j + 2 - (q + 1) = n + j + 1 := by omega
    have e2 : n + q + j + 2 - 1 = n + q + j + 1 := by omega
    rw [e1, e2] at h; exact h
  have h5 := step5_exact_id n q hq
  have h5up := up 5
  have h6up := up 6
  let D5 : Nat := q * (q + 1) * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)
  let N5 : Nat := (n + q) * (n + q + 1) * (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) * (n + q + 6)
  change D5 * (n + 6) * (n + 7) * choose (n + q + 8) (q + 1) =
         N5 * (n + q + 7) * (n + q + 8) * choose (n + q - 1) (q - 1)
  calc D5 * (n + 6) * (n + 7) * choose (n + q + 8) (q + 1)
      = D5 * (n + 6) * ((n + 7) * choose (n + q + 8) (q + 1)) := Nat.mul_assoc _ _ _
    _ = D5 * (n + 6) * ((n + q + 8) * choose (n + q + 7) (q + 1)) := by rw [h6up]
    _ = (n + q + 8) * (D5 * ((n + 6) * choose (n + q + 7) (q + 1))) := by ac_rfl
    _ = (n + q + 8) * (D5 * ((n + q + 7) * choose (n + q + 6) (q + 1))) := by rw [h5up]
    _ = (n + q + 7) * (n + q + 8) * (D5 * choose (n + q + 6) (q + 1)) := by ac_rfl
    _ = (n + q + 7) * (n + q + 8) * (N5 * choose (n + q - 1) (q - 1)) := by rw [h5]
    _ = N5 * (n + q + 7) * (n + q + 8) * choose (n + q - 1) (q - 1) := by ac_rfl

/-- Boolean checker for the finite step_lb_7_poly range 28..177 (avoids decide stack depth). -/
def checkStep7One (n0 : Nat) : Bool :=
  let q0 := (2 * n0) / 7
  decide (
    (n0 + q0) * (n0 + q0 + 1) * (n0 + q0 + 2) * (n0 + q0 + 3) * (n0 + q0 + 4) *
    (n0 + q0 + 5) * (n0 + q0 + 6) * (n0 + q0 + 7) * (n0 + q0 + 8) <
    128 * (q0 * (q0 + 1) * (n0 + 1) * (n0 + 2) * (n0 + 3) * (n0 + 4) * (n0 + 5) * (n0 + 6) * (n0 + 7)))

def checkStep7Range (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => checkStep7One lo && checkStep7Range (lo + 1) k

theorem checkStep7Range_sound (lo k : Nat) (h : checkStep7Range lo k = true) :
    ∀ n, lo ≤ n → n < lo + k → checkStep7One n = true := by
  induction k generalizing lo with
  | zero => intro n h1 h2; omega
  | succ k' ih =>
    unfold checkStep7Range at h
    have hsplit : checkStep7One lo = true ∧ checkStep7Range (lo + 1) k' = true := by
      cases h1 : checkStep7One lo <;> cases h2 : checkStep7Range (lo + 1) k' <;> simp_all
    intro n hn1 hn2
    by_cases heq : n = lo
    · subst heq; exact hsplit.1
    · exact ih (lo + 1) hsplit.2 n (by omega) (by omega)

theorem checkStep7_28_to_177 : checkStep7Range 28 150 = true := by decide

/-- Exact step inequality for q = floor(2n/7) for ALL n >= 28. -/
theorem step_lb_7_poly (n q : Nat) (hn : 28 ≤ n) (hq_lo : 2 * n ≤ 7 * q + 6) (hq_hi : 7 * q ≤ 2 * n) :
    (n + q) * (n + q + 1) * (n + q + 2) * (n + q + 3) * (n + q + 4) * (n + q + 5) *
    (n + q + 6) * (n + q + 7) * (n + q + 8) <
    128 * (q * (q + 1) * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)) := by
  if hsmall : n < 178 then
    have hq_eq : q = (2 * n) / 7 := by omega
    have hok := checkStep7Range_sound 28 150 checkStep7_28_to_177 n hn (by omega)
    unfold checkStep7One at hok
    rw [← hq_eq] at hok
    exact of_decide_eq_true hok
  else
    have h0 : 7 * (n + q) ≤ 9 * (n + 1) := by omega
    have h1 : 7 * (n + q + 1) ≤ 9 * (n + 2) := by omega
    have h2 : 7 * (n + q + 2) ≤ 9 * (n + 3) := by omega
    have h3 : 7 * (n + q + 3) ≤ 9 * (n + 4) := by omega
    have h4 : 7 * (n + q + 4) ≤ 9 * (n + 5) := by omega
    have h5 : 7 * (n + q + 5) ≤ 9 * (n + 6) := by omega
    have h6 : 7 * (n + q + 6) ≤ 9 * (n + 7) := by omega
    have h7 : 10 * (n + q + 7) ≤ 47 * q := by omega
    have h8 : 20 * (n + q + 8) ≤ 93 * (q + 1) := by omega
    have hmul :
        (7 * (n + q)) * (7 * (n + q + 1)) * (7 * (n + q + 2)) * (7 * (n + q + 3)) *
        (7 * (n + q + 4)) * (7 * (n + q + 5)) * (7 * (n + q + 6)) *
        (10 * (n + q + 7)) * (20 * (n + q + 8)) ≤
        (9 * (n + 1)) * (9 * (n + 2)) * (9 * (n + 3)) * (9 * (n + 4)) *
        (9 * (n + 5)) * (9 * (n + 6)) * (9 * (n + 7)) *
        (47 * q) * (93 * (q + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3) h4) h5) h6) h7) h8
    let N : Nat := (n + q) * (n + q + 1) * (n + q + 2) * (n + q + 3) * (n + q + 4) *
                   (n + q + 5) * (n + q + 6) * (n + q + 7) * (n + q + 8)
    let D : Nat := q * (q + 1) * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)
    have hL :
        (7 * (n + q)) * (7 * (n + q + 1)) * (7 * (n + q + 2)) * (7 * (n + q + 3)) *
        (7 * (n + q + 4)) * (7 * (n + q + 5)) * (7 * (n + q + 6)) *
        (10 * (n + q + 7)) * (20 * (n + q + 8)) = 164708600 * N := by
      have c1 : (7 * (n + q)) * (7 * (n + q + 1)) = 49 * ((n + q) * (n + q + 1)) := by
        rw [show (7 * (n + q)) * (7 * (n + q + 1)) = (7 * 7) * ((n + q) * (n + q + 1)) by ac_rfl]
      have c2 : (7 * (n + q + 2)) * (7 * (n + q + 3)) = 49 * ((n + q + 2) * (n + q + 3)) := by
        rw [show (7 * (n + q + 2)) * (7 * (n + q + 3)) = (7 * 7) * ((n + q + 2) * (n + q + 3)) by ac_rfl]
      have c3 : (7 * (n + q + 4)) * (7 * (n + q + 5)) = 49 * ((n + q + 4) * (n + q + 5)) := by
        rw [show (7 * (n + q + 4)) * (7 * (n + q + 5)) = (7 * 7) * ((n + q + 4) * (n + q + 5)) by ac_rfl]
      have c4 : (10 * (n + q + 7)) * (20 * (n + q + 8)) = 200 * ((n + q + 7) * (n + q + 8)) := by
        rw [show (10 * (n + q + 7)) * (20 * (n + q + 8)) = (10 * 20) * ((n + q + 7) * (n + q + 8)) by ac_rfl]
      simp only [N]
      calc (7 * (n + q)) * (7 * (n + q + 1)) * (7 * (n + q + 2)) * (7 * (n + q + 3)) *
           (7 * (n + q + 4)) * (7 * (n + q + 5)) * (7 * (n + q + 6)) *
           (10 * (n + q + 7)) * (20 * (n + q + 8))
          = ((7 * (n + q)) * (7 * (n + q + 1))) *
            ((7 * (n + q + 2)) * (7 * (n + q + 3))) *
            ((7 * (n + q + 4)) * (7 * (n + q + 5))) *
            (7 * (n + q + 6)) *
            ((10 * (n + q + 7)) * (20 * (n + q + 8))) := by simp only [Nat.mul_assoc]
        _ = (49 * ((n + q) * (n + q + 1))) *
            (49 * ((n + q + 2) * (n + q + 3))) *
            (49 * ((n + q + 4) * (n + q + 5))) *
            (7 * (n + q + 6)) *
            (200 * ((n + q + 7) * (n + q + 8))) := by rw [c1, c2, c3, c4]
        _ = (49 * 49 * 49 * 7 * 200) *
            ((n + q) * (n + q + 1) * (n + q + 2) * (n + q + 3) * (n + q + 4) *
             (n + q + 5) * (n + q + 6) * (n + q + 7) * (n + q + 8)) := by ac_rfl
    have hR :
        (9 * (n + 1)) * (9 * (n + 2)) * (9 * (n + 3)) * (9 * (n + 4)) *
        (9 * (n + 5)) * (9 * (n + 6)) * (9 * (n + 7)) *
        (47 * q) * (93 * (q + 1)) = 20906357499 * D := by
      have c1 : (9 * (n + 1)) * (9 * (n + 2)) = 81 * ((n + 1) * (n + 2)) := by
        rw [show (9 * (n + 1)) * (9 * (n + 2)) = (9 * 9) * ((n + 1) * (n + 2)) by ac_rfl]
      have c2 : (9 * (n + 3)) * (9 * (n + 4)) = 81 * ((n + 3) * (n + 4)) := by
        rw [show (9 * (n + 3)) * (9 * (n + 4)) = (9 * 9) * ((n + 3) * (n + 4)) by ac_rfl]
      have c3 : (9 * (n + 5)) * (9 * (n + 6)) = 81 * ((n + 5) * (n + 6)) := by
        rw [show (9 * (n + 5)) * (9 * (n + 6)) = (9 * 9) * ((n + 5) * (n + 6)) by ac_rfl]
      have c4 : (47 * q) * (93 * (q + 1)) = 4371 * (q * (q + 1)) := by
        rw [show (47 * q) * (93 * (q + 1)) = (47 * 93) * (q * (q + 1)) by ac_rfl]
      simp only [D]
      calc (9 * (n + 1)) * (9 * (n + 2)) * (9 * (n + 3)) * (9 * (n + 4)) *
           (9 * (n + 5)) * (9 * (n + 6)) * (9 * (n + 7)) *
           (47 * q) * (93 * (q + 1))
          = ((9 * (n + 1)) * (9 * (n + 2))) *
            ((9 * (n + 3)) * (9 * (n + 4))) *
            ((9 * (n + 5)) * (9 * (n + 6))) *
            (9 * (n + 7)) *
            ((47 * q) * (93 * (q + 1))) := by simp only [Nat.mul_assoc]
        _ = (81 * ((n + 1) * (n + 2))) *
            (81 * ((n + 3) * (n + 4))) *
            (81 * ((n + 5) * (n + 6))) *
            (9 * (n + 7)) *
            (4371 * (q * (q + 1))) := by rw [c1, c2, c3, c4]
        _ = (81 * 81 * 81 * 9 * 4371) *
            (q * (q + 1) * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)) := by
            ac_rfl
    rw [hL, hR] at hmul
    have hD_pos : 0 < D := by
      simp only [D]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega))
        (by omega)) (by omega)) (by omega)) (by omega)
    omega

theorem step_lb_7 (n q : Nat) (hn : 28 ≤ n) (hq_lo : 2 * n ≤ 7 * q + 6) (hq_hi : 7 * q ≤ 2 * n) :
    choose (n + q + 8) (q + 1) < 128 * choose (n + q - 1) (q - 1) := by
  have hq : 1 ≤ q := by omega
  let D : Nat := q * (q + 1) * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)
  let N : Nat := (n + q) * (n + q + 1) * (n + q + 2) * (n + q + 3) * (n + q + 4) *
                 (n + q + 5) * (n + q + 6) * (n + q + 7) * (n + q + 8)
  have hid : D * choose (n + q + 8) (q + 1) = N * choose (n + q - 1) (q - 1) :=
    step7_exact_id n q hq
  have hpoly : N < 128 * D := step_lb_7_poly n q hn hq_lo hq_hi
  have hc_pos : 0 < choose (n + q - 1) (q - 1) := by
    have aux : ∀ a b : Nat, b ≤ a → 0 < fallProd a b := by
      intro a b
      induction b generalizing a with
      | zero => intro _; simp [fallProd]
      | succ b' ihb =>
        intro h
        unfold fallProd
        rw [ite_eq_right (by omega)]
        exact Nat.mul_pos (by omega) (ihb (a - 1) (by omega))
    have hfp := aux (n + q - 1) (q - 1) (by omega)
    rw [fallProd_eq_choose_mul_fact] at hfp
    cases hc : choose (n + q - 1) (q - 1) with
    | zero => rw [hc, Nat.zero_mul] at hfp; exact absurd hfp (Nat.lt_irrefl 0)
    | succ _ => exact Nat.succ_pos _
  have hlt : D * choose (n + q + 8) (q + 1) < D * (128 * choose (n + q - 1) (q - 1)) := by
    rw [hid, ← Nat.mul_assoc, Nat.mul_comm D 128]
    exact Nat.mul_lt_mul_of_pos_right hpoly hc_pos
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem ub_choose_ge_pow2_base :
    ∀ n ∈ ([28, 29, 30, 31, 32] : List Nat),
      2 ^ n ≤ chooseFast (n + (2 * n) / 5 - 1) ((2 * n) / 5 - 1) := by
  decide

theorem ub_choose_ge_pow2 : ∀ n : Nat, 28 ≤ n →
    2 ^ n ≤ choose (n + (2 * n) / 5 - 1) ((2 * n) / 5 - 1)
  | n, hn => by
    if hlt : n < 33 then
      have hmem : n ∈ ([28, 29, 30, 31, 32] : List Nat) := by
        simp; omega
      have hb := ub_choose_ge_pow2_base n hmem
      rwa [chooseFast_eq_choose] at hb
    else
      have ih := ub_choose_ge_pow2 (n - 5) (by omega)
      let m := n - 5
      let q := (2 * m) / 5
      have hm_eq : n = m + 5 := by omega
      have hq_eq : (2 * n) / 5 = q + 2 := by omega
      have hstep : 32 * choose (m + q - 1) (q - 1) ≤ choose (m + q + 6) (q + 1) :=
        step_ub_5 m q (by omega) (by omega) (by omega)
      have h1 : 2 ^ n = 32 * 2 ^ m := by
        rw [hm_eq, Nat.pow_add]
        have : (2 : Nat) ^ 5 = 32 := by decide
        rw [this, Nat.mul_comm]
      have h2 : n + (2 * n) / 5 - 1 = m + q + 6 := by omega
      have h3 : (2 * n) / 5 - 1 = q + 1 := by omega
      rw [h1, h2, h3]
      exact Nat.le_trans (Nat.mul_le_mul_left 32 ih) hstep
termination_by n => n

theorem lb_choose_lt_pow2_base :
    ∀ n ∈ ([28, 29, 30, 31, 32, 33, 34] : List Nat),
      chooseFast (n + (2 * n) / 7 - 1) ((2 * n) / 7 - 1) < 2 ^ n := by
  decide

theorem lb_choose_lt_pow2 : ∀ n : Nat, 28 ≤ n →
    choose (n + (2 * n) / 7 - 1) ((2 * n) / 7 - 1) < 2 ^ n
  | n, hn => by
    if hlt : n < 35 then
      have hmem : n ∈ ([28, 29, 30, 31, 32, 33, 34] : List Nat) := by
        simp; omega
      have hb := lb_choose_lt_pow2_base n hmem
      rwa [chooseFast_eq_choose] at hb
    else
      have ih := lb_choose_lt_pow2 (n - 7) (by omega)
      let m := n - 7
      let q := (2 * m) / 7
      have hm_eq : n = m + 7 := by omega
      have hq_eq : (2 * n) / 7 = q + 2 := by omega
      have hstep : choose (m + q + 8) (q + 1) < 128 * choose (m + q - 1) (q - 1) :=
        step_lb_7 m q (by omega) (by omega) (by omega)
      have h1 : 2 ^ n = 128 * 2 ^ m := by
        rw [hm_eq, Nat.pow_add]
        have : (2 : Nat) ^ 7 = 128 := by decide
        rw [this, Nat.mul_comm]
      have h2 : n + (2 * n) / 7 - 1 = m + q + 8 := by omega
      have h3 : (2 * n) / 7 - 1 = q + 1 := by omega
      rw [h1, h2, h3]
      exact Nat.lt_trans hstep (Nat.mul_lt_mul_of_pos_left ih (by decide))
termination_by n => n

/-- Exact monotonicity of q -> choose(n + q - 1, q - 1) for q >= 1. -/
theorem choose_mono_q (n q : Nat) (hq : 1 ≤ q) :
    choose (n + q - 1) (q - 1) ≤ choose (n + q) q := by
  have heq := mul_choose_succ_pascal (n + q - 1) (q - 1)
  rw [Nat.sub_add_cancel hq, Nat.sub_add_cancel (by omega : 1 ≤ n + q)] at heq
  have hle : q * choose (n + q - 1) (q - 1) ≤ q * choose (n + q) q := by
    rw [heq]; exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left hle (by omega)

theorem choose_mono_q_le (n q1 q2 : Nat) (hq1 : 1 ≤ q1) (hle : q1 ≤ q2) :
    choose (n + q1 - 1) (q1 - 1) ≤ choose (n + q2 - 1) (q2 - 1) := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    have hstep := choose_mono_q n m (Nat.le_trans hq1 hm)
    have e1 : n + m.succ - 1 = n + m := by omega
    have e2 : m.succ - 1 = m := by omega
    rw [e1, e2]
    exact Nat.le_trans ih hstep

/-- Exact smallest q >= 2 with chooseFast(n + q - 1, q - 1) >= g (i.e. q = 2n - gamma(G)). -/
def findQ (n g q fuel : Nat) : Nat :=
  match fuel with
  | 0 => q
  | f + 1 => if g ≤ chooseFast (n + q - 1) (q - 1) then q else findQ n g (q + 1) f

def qGam (n g : Nat) : Nat :=
  findQ n g 2 (n + 2)

def qGamEn (n : Nat) : Nat :=
  qGam n (2 ^ n)

theorem findQ_spec (n g q fuel : Nat) (hq : 1 ≤ q)
    (hbound : g ≤ choose (n + (q + fuel) - 1) (q + fuel - 1)) :
    let r := findQ n g q fuel
    q ≤ r ∧ r ≤ q + fuel ∧ g ≤ choose (n + r - 1) (r - 1) ∧
    (∀ q', q ≤ q' → q' < r → choose (n + q' - 1) (q' - 1) < g) := by
  induction fuel generalizing q with
  | zero =>
    simp only [findQ, Nat.add_zero] at *
    exact ⟨Nat.le_refl q, Nat.le_refl q, hbound, fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩
  | succ f ih =>
    unfold findQ
    by_cases hhit : g ≤ chooseFast (n + q - 1) (q - 1)
    · rw [ite_eq_left hhit]
      rw [chooseFast_eq_choose] at hhit
      exact ⟨Nat.le_refl q, by omega, hhit, fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩
    · rw [ite_eq_right hhit]
      rw [chooseFast_eq_choose] at hhit
      have hbound' : g ≤ choose (n + (q + 1 + f) - 1) (q + 1 + f - 1) := by
        have e : q + 1 + f = q + (f + 1) := by omega
        rw [e]; exact hbound
      have ⟨r1, r2, r3, r4⟩ := ih (q + 1) (by omega) hbound'
      refine ⟨by omega, by omega, r3, ?_⟩
      intro q' hq1 hq2
      if heq : q' = q then
        subst heq; exact Nat.lt_of_not_le hhit
      else
        exact r4 q' (by omega) hq2

theorem qGamEn_spec (n : Nat) (hn : 28 ≤ n) :
    let q := qGamEn n
    2 ≤ q ∧ 7 * q + 7 ≥ 2 * n ∧ 5 * q ≤ 2 * n ∧
    2 ^ n ≤ choose (n + q - 1) (q - 1) ∧
    choose (n + q - 2) (q - 2) < 2 ^ n := by
  have hub := ub_choose_ge_pow2 n hn
  have hlb := lb_choose_lt_pow2 n hn
  have hub_le : (2 * n) / 5 ≤ 2 + (n + 2) := by omega
  have htop : 2 ^ n ≤ choose (n + (2 + (n + 2)) - 1) (2 + (n + 2) - 1) :=
    Nat.le_trans hub (choose_mono_q_le n ((2 * n) / 5) (2 + (n + 2)) (by omega) hub_le)
  have ⟨hge2, _, hge, hmin⟩ := findQ_spec n (2 ^ n) 2 (n + 2) (by decide) htop
  change 2 ≤ qGamEn n ∧ 7 * qGamEn n + 7 ≥ 2 * n ∧ 5 * qGamEn n ≤ 2 * n ∧
         2 ^ n ≤ choose (n + qGamEn n - 1) (qGamEn n - 1) ∧
         choose (n + qGamEn n - 2) (qGamEn n - 2) < 2 ^ n
  have hqdef : qGamEn n = findQ n (2 ^ n) 2 (n + 2) := rfl
  rw [← hqdef] at hge2 hge hmin
  have hqub : 5 * qGamEn n ≤ 2 * n := by
    have hnot : ¬ ((2 * n) / 5 < qGamEn n) := by
      intro hlt
      have hbad := hmin ((2 * n) / 5) (by omega) hlt
      exact Nat.not_lt_of_le hub hbad
    omega
  have hqlb : 2 * n ≤ 7 * qGamEn n + 7 := by
    have hnot : ¬ (qGamEn n ≤ (2 * n) / 7) := by
      intro hle
      have hbad := Nat.le_trans hge (choose_mono_q_le n (qGamEn n) ((2 * n) / 7) (by omega) hle)
      exact Nat.not_lt_of_le hbad hlb
    omega
  have hprev : choose (n + qGamEn n - 2) (qGamEn n - 2) < 2 ^ n := by
    have hq3 : 3 ≤ qGamEn n := by omega
    have h := hmin (qGamEn n - 1) (by omega) (by omega)
    have e1 : n + (qGamEn n - 1) - 1 = n + qGamEn n - 2 := by omega
    have e2 : qGamEn n - 1 - 1 = qGamEn n - 2 := by omega
    rwa [e1, e2] at h
  exact ⟨hge2, hqlb, hqub, hge, hprev⟩

/-- All-n >= 56 algebraic inequality:
    If 7*q + 7 >= 2*n, 5*q <= 2*n, and choose(n+q-2, q-2) < 2^n,
    then choose(n+q+1, q-1) < S2_closed n q. -/
theorem B2_lt_S2_of_bounds (n q : Nat)
    (hn : 56 ≤ n)
    (hqlb : 2 * n ≤ 7 * q + 7)
    (hqub : 5 * q ≤ 2 * n)
    (hprev : choose (n + q - 2) (q - 2) < 2 ^ n) :
    (choose (n + q + 1) (q - 1) : Int) < S2_closed n q := by
  have hq2 : 2 ≤ q := by omega
  have rel1 : (q - 1) * choose (n + q - 1) (q - 1) = (n + q - 1) * choose (n + q - 2) (q - 2) := by
    have h := mul_choose_succ_pascal (n + q - 2) (q - 2)
    have e1 : q - 2 + 1 = q - 1 := by omega
    have e2 : n + q - 2 + 1 = n + q - 1 := by omega
    rw [e1, e2] at h; exact h
  have rel2 : (n + 1) * choose (n + q) (q - 1) = (n + q) * choose (n + q - 1) (q - 1) := by
    have h := sub_mul_choose (n + q) (q - 1) (by omega)
    have e1 : n + q - (q - 1) = n + 1 := by omega
    rw [e1] at h; exact h
  have rel3 : (n + 2) * choose (n + q + 1) (q - 1) = (n + q + 1) * choose (n + q) (q - 1) := by
    have h := sub_mul_choose (n + q + 1) (q - 1) (by omega)
    have e1 : n + q + 1 - (q - 1) = n + 2 := by omega
    have e2 : n + q + 1 - 1 = n + q := by omega
    rw [e1, e2] at h; exact h
  have hrel :
      (q - 1) * (n + 1) * (n + 2) * choose (n + q + 1) (q - 1) =
      (n + q + 1) * (n + q) * (n + q - 1) * choose (n + q - 2) (q - 2) := by
    calc (q - 1) * (n + 1) * (n + 2) * choose (n + q + 1) (q - 1)
        = (q - 1) * (n + 1) * ((n + 2) * choose (n + q + 1) (q - 1)) := Nat.mul_assoc _ _ _
      _ = (q - 1) * (n + 1) * ((n + q + 1) * choose (n + q) (q - 1)) := by rw [rel3]
      _ = (n + q + 1) * ((q - 1) * ((n + 1) * choose (n + q) (q - 1))) := by ac_rfl
      _ = (n + q + 1) * ((q - 1) * ((n + q) * choose (n + q - 1) (q - 1))) := by rw [rel2]
      _ = (n + q + 1) * (n + q) * ((q - 1) * choose (n + q - 1) (q - 1)) := by ac_rfl
      _ = (n + q + 1) * (n + q) * ((n + q - 1) * choose (n + q - 2) (q - 2)) := by rw [rel1]
      _ = (n + q + 1) * (n + q) * (n + q - 1) * choose (n + q - 2) (q - 2) := by ac_rfl
  have h1 : 5 * (n + q + 1) ≤ 7 * (n + 2) := by omega
  have h2 : 5 * (n + q) ≤ 7 * (n + 1) := by omega
  have h3 : n + q - 1 ≤ 5 * (q - 1) := by omega
  have hprod :
      25 * ((n + q + 1) * (n + q) * (n + q - 1)) ≤
      245 * ((q - 1) * (n + 1) * (n + 2)) := by
    have p123 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hL : (5 * (n + q + 1)) * (5 * (n + q)) * (n + q - 1) =
              25 * ((n + q + 1) * (n + q) * (n + q - 1)) := by
      have : (5 * (n + q + 1)) * (5 * (n + q)) * (n + q - 1) =
             (5 * 5) * ((n + q + 1) * (n + q) * (n + q - 1)) := by ac_rfl
      rw [this]
    have hR : (7 * (n + 2)) * (7 * (n + 1)) * (5 * (q - 1)) =
              245 * ((q - 1) * (n + 1) * (n + 2)) := by
      have : (7 * (n + 2)) * (7 * (n + 1)) * (5 * (q - 1)) =
             (7 * 7 * 5) * ((q - 1) * (n + 1) * (n + 2)) := by ac_rfl
      rw [this]
    rw [hL, hR] at p123
    exact p123
  have h10 : (n + q + 1) * (n + q) * (n + q - 1) ≤ 10 * ((q - 1) * (n + 1) * (n + 2)) := by omega
  have hB2_lt : choose (n + q + 1) (q - 1) < 10 * 2 ^ n := by
    have hlt1 : (q - 1) * (n + 1) * (n + 2) * choose (n + q + 1) (q - 1) <
                (q - 1) * (n + 1) * (n + 2) * (10 * 2 ^ n) := by
      rw [hrel]
      have s1 : (n + q + 1) * (n + q) * (n + q - 1) * choose (n + q - 2) (q - 2) <
                (n + q + 1) * (n + q) * (n + q - 1) * 2 ^ n :=
        Nat.mul_lt_mul_of_pos_left hprev (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      have s2 : (n + q + 1) * (n + q) * (n + q - 1) * 2 ^ n ≤
                10 * ((q - 1) * (n + 1) * (n + 2)) * 2 ^ n :=
        Nat.mul_le_mul_right _ h10
      have s3 : 10 * ((q - 1) * (n + 1) * (n + 2)) * 2 ^ n =
                (q - 1) * (n + 1) * (n + 2) * (10 * 2 ^ n) := by ac_rfl
      exact Nat.lt_of_lt_of_le s1 (s3 ▸ s2)
    exact Nat.lt_of_mul_lt_mul_left hlt1
  have hS2_lb : (10 * 2 ^ n : Int) ≤ S2_closed n q := by
    unfold S2_closed
    have hpow : (2 : Int) ^ n = 8 * (2 : Int) ^ (n - 3) := by
      have he : n = (n - 3) + 3 := by omega
      have hr : (2 : Int) ^ n = (2 : Int) ^ (n - 3) * (2 : Int) ^ 3 := by
        conv => lhs; rw [he]
        exact Int.pow_add 2 (n - 3) 3
      rw [hr]
      have : (2 : Int) ^ 3 = 8 := by decide
      rw [this, Int.mul_comm]
    rw [hpow]
    have hlin : (80 : Int) ≤ ((n : Int) - 2 * q) ^ 2 + 4 * q - n := by
      have hdiff_lb : (n : Int) ≤ 5 * ((n : Int) - 2 * q) := by omega
      have hsq_lb : (n : Int) * n ≤ 25 * ((n : Int) - 2 * q) ^ 2 := by
        have hmul := Int.mul_le_mul hdiff_lb hdiff_lb (by omega) (by omega)
        have e : 5 * ((n : Int) - 2 * q) * (5 * ((n : Int) - 2 * q)) =
                 25 * ((n : Int) - 2 * q) ^ 2 := by
          rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
          rw [Int.mul_assoc 5, Int.mul_left_comm ((n : Int) - 2 * q) 5, ← Int.mul_assoc 5 5]
          rfl
        rw [e] at hmul; exact hmul
      have h56 : (3136 : Int) ≤ (n : Int) * n :=
        Int.mul_le_mul (by omega : (56 : Int) ≤ n) (by omega : (56 : Int) ≤ n) (by omega) (by omega)
      omega
    have hpos : (0 : Int) ≤ (2 : Int) ^ (n - 3) := Int.pow_nonneg (by omega)
    calc (10 : Int) * (8 * (2 : Int) ^ (n - 3))
        = (2 : Int) ^ (n - 3) * 80 := by
            rw [← Int.mul_assoc]
            have : (10 : Int) * 8 = 80 := rfl
            rw [this, Int.mul_comm]
      _ ≤ (2 : Int) ^ (n - 3) * (((n : Int) - 2 * q) ^ 2 + 4 * q - n) :=
          Int.mul_le_mul_of_nonneg_left hlin hpos
  have hB2_int : (choose (n + q + 1) (q - 1) : Int) < (10 * 2 ^ n : Int) := by
    have : ((choose (n + q + 1) (q - 1) : Nat) : Int) < ((10 * 2 ^ n : Nat) : Int) :=
      Int.ofNat_lt.mpr hB2_lt
    push_cast at this
    exact this
  exact Int.lt_of_lt_of_le hB2_int hS2_lb

/-- Theorem (All n >= 56): beta_{n+2}^{gamma(E_n)}(T/I(E_n)) < 0 for EVERY n >= 56. -/
theorem En_fails_all_ge_56 (n : Nat) (hn : 56 ≤ n) :
    beta2En n (qGamEn n) < 0 := by
  have ⟨_, hqlb, hqub, _, hprev⟩ := qGamEn_spec n (by omega)
  unfold beta2En
  rw [chooseFast_eq_choose]
  have h := B2_lt_S2_of_bounds n (qGamEn n) hn hqlb hqub hprev
  omega

/-- Finite verification: beta_{n+2}^{gamma(E_n)}(T/I(E_n)) < 0 for n = 19, 22, and ALL 25 <= n <= 55. -/
theorem En_fails_19_22_and_25_to_55 :
    ∀ n ∈ ([19, 22] ++ (List.range 31).map (· + 25)),
      beta2En n (qGamEn n) < 0 := by
  decide

/-- FULL ALL-n >= 25 DISPROOF of Cimpoeas (2015/2016) Conjecture 2.7 for E_n. -/
theorem En_fails_all_ge_25 (n : Nat) (hn : 25 ≤ n) :
    beta2En n (qGamEn n) < 0 := by
  if hlt : n < 56 then
    have hmem : n ∈ ([19, 22] ++ (List.range 31).map (· + 25)) := by
      apply List.mem_append_right
      rw [List.mem_map]
      exact ⟨n - 25, by rw [List.mem_range]; omega, by omega⟩
    exact En_fails_19_22_and_25_to_55 n hmem
  else
    exact En_fails_all_ge_56 n (by omega)

/-- Exact generalized binomial coefficient C(a, k) = a(a-1)...(a-k+1) / k! over Int. -/
def fallProdInt : Int → Nat → Int
  | _, 0 => 1
  | a, k + 1 => a * fallProdInt (a - 1) k

def gbinom (a : Int) (k : Nat) : Int :=
  fallProdInt a k / (fact k : Int)

/-- Exact beta_{n+k}^{2n-q}(T/I(G)) for any graph with independence polynomial coeffs poly = [i_0, ..., i_n]. -/
def betaGraph (n q : Nat) (poly : List Nat) (k : Nat) : Int :=
  let rec sumPoly (j : Nat) (ps : List Nat) : Int :=
    match ps with
    | [] => 0
    | ij :: rest => gbinom ((q : Int) - j + k - 1) k * (ij : Int) + sumPoly (j + 1) rest
  (chooseFast (n + q + k - 1) (q - 1) : Int) - sumPoly 0 poly

/-- Check beta_{n+k}^{2n-q}(T/I(G)) >= 0 for ALL 0 <= k <= n - q. -/
def allBetaNonneg (n q : Nat) (poly : List Nat) : Bool :=
  (List.range (n - q + 1)).all (fun k => decide (0 ≤ betaGraph n q poly k))

def polyEn (n : Nat) : List Nat :=
  (List.range (n + 1)).map (fun j => chooseFast n j)

/-- Exact independence polynomial of single-edge graph K_2 + E_{n-2}: (1 + 2x)(1 + x)^{n-2}. -/
def polyK2En (n : Nat) : List Nat :=
  (List.range (n + 1)).map (fun j =>
    (if j ≤ n - 2 then chooseFast (n - 2) j else 0) +
    (if 1 ≤ j ∧ j - 1 ≤ n - 2 then 2 * chooseFast (n - 2) (j - 1) else 0))

/-- Exact recurrence check for E_n:
    s_0 = 2^n, 2(k+1) s_{k+1} = (2q - n + 3k) s_k + (n - q - k + 1) s_{k-1},
    beta_{n+k}^{2n-q} = chooseFast(n + q + k - 1, q - 1) - s_k. -/
def allBetaNonnegEn (n q : Nat) : Bool :=
  let rec go (k : Nat) (sp sc bc : Int) (rem : Nat) : Bool :=
    if bc < sc then false
    else match rem with
      | 0 => true
      | r + 1 =>
        let sn : Int := ((2 * (q : Int) - n + 3 * k) * sc + ((n : Int) - q - k + 1) * sp) / (2 * ((k : Int) + 1))
        let bn : Int := (bc * ((n : Int) + q + k)) / ((n : Int) + k + 1)
        go (k + 1) sc sn bn r
  go 0 0 ((2 ^ n : Int)) (chooseFast (n + q - 1) (q - 1) : Int) (n - q)

/-- Extract s_2 from the recurrence directly, matching beta2En. -/
theorem allBetaNonnegEn_false_of_beta2_neg (n q : Nat) (hn : 3 ≤ n) (hq : 1 ≤ q) (hd : 2 ≤ n - q)
    (hneg : beta2En n q < 0) : allBetaNonnegEn n q = false := by
  unfold allBetaNonnegEn
  -- Step 0 -> 1 -> 2 inside go!
  have hb0_ge : allBetaNonnegEn.go n q 0 0 (2 ^ n : Int) (chooseFast (n + q - 1) (q - 1) : Int) (n - q) = false := by
    unfold allBetaNonnegEn.go
    by_cases h0 : (chooseFast (n + q - 1) (q - 1) : Int) < (2 ^ n : Int)
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0]
      have hr1 : ∃ r1, n - q = r1 + 1 := ⟨n - q - 1, by omega⟩
      obtain ⟨r1, hr1⟩ := hr1
      rw [hr1]
      dsimp only
      let s1 : Int := ((2 * (q : Int) - n + 3 * (0 : Nat)) * (2 ^ n : Int) + ((n : Int) - q - (0 : Nat) + 1) * 0) / (2 * (((0 : Nat) : Int) + 1))
      let b1 : Int := ((chooseFast (n + q - 1) (q - 1) : Int) * ((n : Int) + q + (0 : Nat))) / ((n : Int) + (0 : Nat) + 1)
      have hb1_eq : b1 = (choose (n + q) (q - 1) : Int) := by
        simp only [b1, Int.natCast_zero, Int.add_zero, chooseFast_eq_choose]
        have hrel := sub_mul_choose (n + q) (q - 1) (by omega)
        have e1 : n + q - (q - 1) = n + 1 := by omega
        rw [e1] at hrel
        have hrel' : (choose (n + q - 1) (q - 1) : Int) * ((n : Int) + q) =
                     (choose (n + q) (q - 1) : Int) * ((n : Int) + 1) := by
          have : ((choose (n + q - 1) (q - 1) * (n + q) : Nat) : Int) =
                 ((choose (n + q) (q - 1) * (n + 1) : Nat) : Int) := by
            rw [Nat.mul_comm _ (n + q), Nat.mul_comm _ (n + 1), hrel]
          push_cast at this; exact this
        rw [hrel']
        exact Int.mul_ediv_cancel _ (by omega)
      have hs1_eq : s1 = (2 ^ (n - 1) : Int) * (2 * (q : Int) - n) := by
        simp only [s1, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.sub_zero, Int.zero_add, Int.mul_one]
        have hpow : (2 : Int) ^ n = 2 * (2 : Int) ^ (n - 1) := by
          have he : n = (n - 1) + 1 := by omega
          conv => lhs; rw [he]
          rw [Int.pow_succ, Int.mul_comm]
        rw [hpow]
        have hrew : (2 * (q : Int) - n) * (2 * (2 : Int) ^ (n - 1)) =
                    (2 ^ (n - 1) * (2 * (q : Int) - n)) * 2 := by ac_rfl
        rw [hrew]
        exact Int.mul_ediv_cancel _ (by decide)
      unfold allBetaNonnegEn.go
      by_cases h1 : b1 < s1
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        have hr2 : ∃ r2, r1 = r2 + 1 := ⟨r1 - 1, by omega⟩
        obtain ⟨r2, hr2⟩ := hr2
        rw [hr2]
        dsimp only
        let s2 : Int := ((2 * (q : Int) - n + 3 * (1 : Nat)) * s1 + ((n : Int) - q - (1 : Nat) + 1) * (2 ^ n : Int)) / (2 * (((1 : Nat) : Int) + 1))
        let b2 : Int := (b1 * ((n : Int) + q + (1 : Nat))) / ((n : Int) + (1 : Nat) + 1)
        have hb2_eq : b2 = (chooseFast (n + q + 1) (q - 1) : Int) := by
          simp only [b2, hb1_eq, chooseFast_eq_choose, Int.natCast_one]
          have hrel := sub_mul_choose (n + q + 1) (q - 1) (by omega)
          have e1 : n + q + 1 - (q - 1) = n + 2 := by omega
          have e2 : n + q + 1 - 1 = n + q := by omega
          rw [e1, e2] at hrel
          have hrel' : (choose (n + q) (q - 1) : Int) * ((n : Int) + q + 1) =
                       (choose (n + q + 1) (q - 1) : Int) * ((n : Int) + 2) := by
            have : ((choose (n + q) (q - 1) * (n + q + 1) : Nat) : Int) =
                   ((choose (n + q + 1) (q - 1) * (n + 2) : Nat) : Int) := by
              rw [Nat.mul_comm _ (n + q + 1), Nat.mul_comm _ (n + 2), hrel]
            push_cast at this; exact this
          rw [show (n : Int) + q + 1 = (n : Int) + q + 1 from rfl,
              show (n : Int) + 1 + 1 = (n : Int) + 2 by omega, hrel']
          exact Int.mul_ediv_cancel _ (by omega)
        have hs2_eq : s2 = S2_closed n q := by
          unfold S2_closed
          simp only [s2, hs1_eq, Int.natCast_one]
          have hp1 : (2 : Int) ^ (n - 1) = 4 * (2 : Int) ^ (n - 3) := by
            have he1 : n - 1 = (n - 2) + 1 := by omega
            have he2 : n - 2 = (n - 3) + 1 := by omega
            rw [he1, Int.pow_succ, he2, Int.pow_succ]
            rw [Int.mul_assoc, Int.mul_comm]; rfl
          have hp0 : (2 : Int) ^ n = 8 * (2 : Int) ^ (n - 3) := by
            have he : n = (n - 1) + 1 := by omega
            rw [he, Int.pow_succ, hp1, Int.mul_comm (4 * _) 2, ← Int.mul_assoc]; rfl
          rw [hp1, hp0]
          let P : Int := (2 : Int) ^ (n - 3)
          change ((2 * (q : Int) - n + 3 * 1) * (4 * P * (2 * q - n)) +
                  ((n : Int) - q - 1 + 1) * (8 * P)) / (2 * (1 + 1)) =
                 P * (((n : Int) - 2 * q) ^ 2 + 4 * q - n)
          have hnum : (2 * (q : Int) - n + 3 * 1) * (4 * P * (2 * q - n)) +
                      ((n : Int) - q - 1 + 1) * (8 * P) =
                      (P * (((n : Int) - 2 * q) ^ 2 + 4 * q - n)) * 4 := by
            have t1 : (2 * (q : Int) - n + 3 * 1) * (4 * P * (2 * q - n)) =
                      P * (4 * ((2 * (q : Int) - n + 3) * (2 * q - n))) := by
              have : (2 * (q : Int) - n + 3 * 1) = 2 * q - n + 3 := by omega
              rw [this]
              calc (2 * (q : Int) - n + 3) * (4 * P * (2 * q - n))
                  = P * ((2 * q - n + 3) * (4 * (2 * q - n))) := by
                      rw [Int.mul_comm 4 P, Int.mul_assoc P 4, Int.mul_left_comm]
                _ = P * (4 * ((2 * q - n + 3) * (2 * q - n))) := by
                      rw [Int.mul_left_comm (2 * q - n + 3) 4]
            have t2 : ((n : Int) - q - 1 + 1) * (8 * P) = P * (4 * (2 * ((n : Int) - q))) := by
              have : (n : Int) - q - 1 + 1 = n - q := by omega
              rw [this, Int.mul_comm 8 P, Int.mul_left_comm (n - q) P, ← Int.mul_assoc 4 2,
                  Int.mul_comm ((n : Int) - q) 8]
              rfl
            rw [t1, t2, ← Int.mul_add, ← Int.mul_add 4,
                Int.mul_comm 4, ← Int.mul_assoc P]
            congr 1; congr 1
            have sq1 : (2 * (q : Int) - n + 3) * (2 * q - n) =
                       ((n : Int) - 2 * q) ^ 2 + 6 * q - 3 * n := by
              have hneg_sq : (2 * (q : Int) - n) * (2 * q - n) = ((n : Int) - 2 * q) ^ 2 := by
                rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
                have hsign : (2 * (q : Int) - n) = -((n : Int) - 2 * q) := by omega
                rw [hsign, Int.neg_mul_neg]
              rw [Int.add_mul, hneg_sq]
              omega
            rw [sq1]; omega
          rw [hnum]
          exact Int.mul_ediv_cancel _ (by decide)
        unfold allBetaNonnegEn.go
        have hlt2 : b2 < s2 := by
          rw [hb2_eq, hs2_eq]
          unfold beta2En at hneg
          omega
        rw [ite_eq_left hlt2]
  exact hb0_ge

/-- Single-edge counterexample K_2 + E_{15} (n = 17, 1 edge, 34 variables):
    g = 98304, gamma = 27 (q = 7), beta_{19}^{27} = -27700 < 0, and qdepth = hdepth = 26 (q = 8). -/
theorem single_edge_n17_g : (polyK2En 17).foldl (· + ·) 0 = 98304 := by decide
theorem single_edge_n17_gamma : qGam 17 98304 = 7 := by decide
theorem single_edge_n17_binom_brackets :
    chooseFast 23 6 = 100947 ∧ chooseFast 22 5 = 26334 ∧ 26334 < 98304 ∧ 98304 ≤ 100947 := by decide
theorem single_edge_n17_beta19 : betaGraph 17 7 (polyK2En 17) 2 = -27700 := by decide
theorem single_edge_n17_hdepth_26 : allBetaNonneg 17 8 (polyK2En 17) = true := by decide

/-- Edgeless counterexample E_{19} (n = 19, 0 edges, 38 variables):
    g = 524288, gamma = 30 (q = 8), beta_{21}^{30} = -257752 < 0, and qdepth = hdepth = 29 (q = 9). -/
theorem edgeless_n19_g : (polyEn 19).foldl (· + ·) 0 = 524288 := by decide
theorem edgeless_n19_gamma : qGamEn 19 = 8 := by decide
theorem edgeless_n19_binom_brackets :
    chooseFast 26 7 = 657800 ∧ chooseFast 25 6 = 177100 ∧ 177100 < 524288 ∧ 524288 ≤ 657800 := by decide
theorem edgeless_n19_beta21 : beta2En 19 8 = -257752 := by decide
theorem edgeless_n19_hdepth_29 : allBetaNonnegEn 19 9 = true := by decide

/-- All 22 positive cases n in {1..18, 20, 21, 23, 24} satisfy allBetaNonnegEn n (qGamEn n) = true. -/
theorem En_holds_22_cases :
    ∀ n ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24] : List Nat),
      allBetaNonnegEn n (qGamEn n) = true := by
  decide

/-- COMPLETE ALL-n >= 1 CLASSIFICATION OF E_n:
    For EVERY n >= 1, hdepth(T/I(E_n)) < gamma(E_n) (i.e. allBetaNonnegEn n (qGamEn n) = false)
    if and only if n = 19, n = 22, or n >= 25! -/
theorem En_complete_classification (n : Nat) (hn : 1 ≤ n) :
    allBetaNonnegEn n (qGamEn n) = false ↔ n = 19 ∨ n = 22 ∨ 25 ≤ n := by
  have hd_ge_2 : 25 ≤ n → 2 ≤ n - qGamEn n := fun h25 => by
    if h28 : 28 ≤ n then
      have ⟨_, _, hqub, _, _⟩ := qGamEn_spec n h28
      omega
    else
      have hfin : ∀ m ∈ ([25, 26, 27] : List Nat), 2 ≤ m - qGamEn m := by decide
      exact hfin n (by simp; omega)
  constructor
  · intro hf
    by_cases hneg : n = 19 ∨ n = 22 ∨ 25 ≤ n
    · exact hneg
    · have hpos : n ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have ht := En_holds_22_cases n hpos
      rw [ht] at hf
      exact absurd hf (by decide)
  · intro hneg
    rcases hneg with rfl | rfl | h25
    · exact allBetaNonnegEn_false_of_beta2_neg 19 (qGamEn 19) (by omega) (by decide) (by decide)
        (En_fails_19_22_and_25_to_55 19 (by decide))
    · exact allBetaNonnegEn_false_of_beta2_neg 22 (qGamEn 22) (by omega) (by decide) (by decide)
        (En_fails_19_22_and_25_to_55 22 (by decide))
    · have hq1 : 1 ≤ qGamEn n := by
        if h28 : 28 ≤ n then
          have ⟨h2, _, _, _, _⟩ := qGamEn_spec n h28; omega
        else
          have hfin : ∀ m ∈ ([25, 26, 27] : List Nat), 1 ≤ qGamEn m := by decide
          exact hfin n (by simp; omega)
      exact allBetaNonnegEn_false_of_beta2_neg n (qGamEn n) (by omega) hq1 (hd_ge_2 h25)
        (En_fails_all_ge_25 n h25)

end CimpoeasIndepSdepth
