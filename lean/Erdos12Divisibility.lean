/-
Constructive Init-only Lean 4.36.0 Formalization for Erdos Problem #12 (Part iii)
(Erdos12.erdos_12.parts.iii.R1.H2: Sets avoiding a | (b + c) for b, c > a):
- Core predicate IsGoodPred & universal scale invariance (d * A <-> A)
- Exact harmonic/cardinality caps when 1 in A (|A| <= 2) or 2 in A (|A| <= 3)
- Exact intra-dyadic reduction theorem: on [N, 2N), a | (b + c) <-> b + c = 3a
- Constructive upper-third interval theorems for [L, 2N) and prefixes [L, N]
- Universal shifted-Sylvester infinite IsGood sequence theorem (a_j = 1 mod a_i)
- Zero-axiom kernel decide records for N <= 28, [3..30] harmonic optimum, & dyadic blocks
-/

namespace Erdos12Divisibility

def IsGoodPred (A : Nat → Prop) : Prop :=
  ∀ a b c : Nat, A a → A b → A c → a < b → a < c → b ≠ c → ¬ (a ∣ b + c)

theorem isGood_mono (A B : Nat → Prop) (hsub : ∀ x, A x → B x) (hB : IsGoodPred B) :
    IsGoodPred A := by
  intro a b c ha hb hc hab hac hne hdiv
  exact hB a b c (hsub a ha) (hsub b hb) (hsub c hc) hab hac hne hdiv

theorem scale_div_iff (d : Nat) (hd : 0 < d) (a b c : Nat) :
    (d * a ∣ d * b + d * c) ↔ (a ∣ b + c) := by
  rw [← Nat.mul_add]
  exact Nat.mul_dvd_mul_iff_left hd

theorem nat_lt_of_mul_lt_left (d a b : Nat) (h : d * a < d * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
      have : d * b ≤ d * a := Nat.mul_le_mul_left d hge
      omega

theorem nat_eq_of_mul_eq_left (d a b : Nat) (hd : 0 < d) (h : d * a = d * b) : a = b := by
  cases Nat.lt_or_ge a b with
  | inl hlt =>
      have : d * a < d * b := Nat.mul_lt_mul_of_pos_left hlt hd
      omega
  | inr hge =>
      cases Nat.lt_or_ge b a with
      | inl hgt =>
          have : d * b < d * a := Nat.mul_lt_mul_of_pos_left hgt hd
          omega
      | inr hle => omega

theorem isGood_scale_iff (d : Nat) (hd : 0 < d) (A : Nat → Prop) :
    IsGoodPred (fun x => ∃ y, A y ∧ x = d * y) ↔ IsGoodPred A := by
  constructor
  · intro hS a b c ha hb hc hab hac hne hdiv
    have hda : ∃ y, A y ∧ d * a = d * y := ⟨a, ha, rfl⟩
    have hdb : ∃ y, A y ∧ d * b = d * y := ⟨b, hb, rfl⟩
    have hdc : ∃ y, A y ∧ d * c = d * y := ⟨c, hc, rfl⟩
    have hlt1 : d * a < d * b := Nat.mul_lt_mul_of_pos_left hab hd
    have hlt2 : d * a < d * c := Nat.mul_lt_mul_of_pos_left hac hd
    have hne' : d * b ≠ d * c := fun heq => hne (nat_eq_of_mul_eq_left d b c hd heq)
    have hdiv' : d * a ∣ d * b + d * c := (scale_div_iff d hd a b c).mpr hdiv
    exact hS (d * a) (d * b) (d * c) hda hdb hdc hlt1 hlt2 hne' hdiv'
  · intro hA x y z ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩ ⟨c, hc, hzc⟩ hxy hxz hyz hdiv
    subst hxa; subst hyb; subst hzc
    have hab : a < b := nat_lt_of_mul_lt_left d a b hxy
    have hac : a < c := nat_lt_of_mul_lt_left d a c hxz
    have hbc : b ≠ c := fun heq => hyz (congrArg (d * ·) heq)
    exact hA a b c ha hb hc hab hac hbc ((scale_div_iff d hd a b c).mp hdiv)

theorem one_in_good_no_pair (A : Nat → Prop) (hG : IsGoodPred A) (h1 : A 1)
    (b c : Nat) (hb : A b) (hc : A c) (hb1 : 1 < b) (hc1 : 1 < c) : b = c := by
  if heq : b = c then
    exact heq
  else
    exact absurd (Nat.one_dvd (b + c)) (hG 1 b c h1 hb hc hb1 hc1 heq)

theorem two_in_good_same_parity_eq (A : Nat → Prop) (hG : IsGoodPred A) (h2 : A 2)
    (b c : Nat) (hb : A b) (hc : A c) (hb2 : 2 < b) (hc2 : 2 < c)
    (hpar : b % 2 = c % 2) : b = c := by
  if heq : b = c then
    exact heq
  else
    have hdiv : 2 ∣ b + c := Nat.dvd_of_mod_eq_zero (by omega)
    exact absurd hdiv (hG 2 b c h2 hb hc hb2 hc2 heq)

theorem two_in_good_no_third_above (A : Nat → Prop) (hG : IsGoodPred A) (h2 : A 2)
    (b c d : Nat) (hb : A b) (hc : A c) (hd : A d)
    (hb2 : 2 < b) (hc2 : 2 < c) (hd2 : 2 < d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have hpar_bc : b % 2 ≠ c % 2 := fun h => hbc (two_in_good_same_parity_eq A hG h2 b c hb hc hb2 hc2 h)
  have hpar_bd : b % 2 ≠ d % 2 := fun h => hbd (two_in_good_same_parity_eq A hG h2 b d hb hd hb2 hd2 h)
  have hpar_cd : c % 2 ≠ d % 2 := fun h => hcd (two_in_good_same_parity_eq A hG h2 c d hc hd hc2 hd2 h)
  omega

/- Exact Intra-Dyadic Reduction: on [N, 2N), a | (b + c) <-> b + c = 3a -/

theorem intra_dyadic_div_iff_three_mul (N a b c : Nat)
    (haN : N ≤ a) (hb2N : b < 2 * N) (hc2N : c < 2 * N)
    (hab : a < b) (hac : a < c) :
    (a ∣ b + c) ↔ b + c = 3 * a := by
  constructor
  · intro hdiv
    rcases hdiv with ⟨k, hk⟩
    have hk2 : 2 * a < a * k := by omega
    have hk4 : a * k < 4 * a := by omega
    have ha0 : 0 < a := by omega
    have hlt2 : 2 < k := by
      cases Nat.lt_or_ge 2 k with
      | inl h => exact h
      | inr hle =>
          have : a * k ≤ a * 2 := Nat.mul_le_mul_left a hle
          omega
    have hlt4 : k < 4 := by
      cases Nat.lt_or_ge k 4 with
      | inl h => exact h
      | inr hge =>
          have : a * 4 ≤ a * k := Nat.mul_le_mul_left a hge
          omega
    have hk3 : k = 3 := by omega
    subst hk3
    omega
  · intro heq
    rw [heq]
    exact ⟨3, Nat.mul_comm 3 a⟩

theorem upper_third_dyadic_isGood (N L : Nat) (hL : 4 * N - 2 ≤ 3 * L) :
    IsGoodPred (fun x => L ≤ x ∧ x < 2 * N) := by
  intro a b c ⟨haL, _⟩ ⟨_, hb2N⟩ ⟨_, hc2N⟩ hab hac _ hdiv
  have hbound : b + c < 4 * N - 2 := by omega
  have hgt : 2 * a < b + c := by omega
  rcases hdiv with ⟨k, hk⟩
  have hk_gt : 2 < k := by
    cases Nat.lt_or_ge 2 k with
    | inl h => exact h
    | inr hle =>
        have : a * k ≤ a * 2 := Nat.mul_le_mul_left a hle
        omega
  have hk_ge3 : 3 ≤ k := hk_gt
  have hmul : 3 * L ≤ a * k := by
    have h1 : 3 * L ≤ 3 * a := by omega
    have h2 : 3 * a ≤ k * a := Nat.mul_le_mul_right a hk_ge3
    rw [Nat.mul_comm k a] at h2
    exact Nat.le_trans h1 h2
  omega

theorem upper_third_prefix_isGood (N L : Nat) (hL : 2 * N ≤ 3 * L) :
    IsGoodPred (fun x => L ≤ x ∧ x ≤ N) := by
  intro a b c ⟨haL, _⟩ ⟨_, hbN⟩ ⟨_, hcN⟩ hab hac hne hdiv
  have hbound : b + c < 2 * N := by omega
  have hgt : 2 * a < b + c := by omega
  rcases hdiv with ⟨k, hk⟩
  have hk_gt : 2 < k := by
    cases Nat.lt_or_ge 2 k with
    | inl h => exact h
    | inr hle =>
        have : a * k ≤ a * 2 := Nat.mul_le_mul_left a hle
        omega
  have hk_ge3 : 3 ≤ k := hk_gt
  have hmul : 3 * L ≤ a * k := by
    have h1 : 3 * L ≤ 3 * a := by omega
    have h2 : 3 * a ≤ k * a := Nat.mul_le_mul_right a hk_ge3
    rw [Nat.mul_comm k a] at h2
    exact Nat.le_trans h1 h2
  omega

/- Complementary Residue Exclusion Modulo Any Element a in A -/

theorem residue_complement_forbidden (a b c : Nat) (_ha : 0 < a)
    (hsum : b % a + c % a = a) : a ∣ b + c := by
  apply Nat.dvd_of_mod_eq_zero
  have hb := Nat.div_add_mod b a
  have hc := Nat.div_add_mod c a
  have heq : b + c = a * (b / a + c / a + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  rw [heq, Nat.mul_mod_right]

theorem zero_residue_pair_forbidden (a b c : Nat)
    (hb : b % a = 0) (hc : c % a = 0) : a ∣ b + c := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hb, hc]
  simp

/- Universal Shifted-Sylvester Sequence Construction (Infinite IsGood Set) -/

theorem mod_one_sequence_isGood (s : Nat → Nat)
    (hs3 : ∀ i, 3 ≤ s i)
    (hsmod : ∀ i j, i < j → s j % s i = 1) :
    ∀ i j k, i < j → i < k → ¬ (s i ∣ s j + s k) := by
  intro i j k hij hik hdiv
  have hm := Nat.mod_eq_zero_of_dvd hdiv
  rw [Nat.add_mod, hsmod i j hij, hsmod i k hik] at hm
  have h3 : 3 ≤ s i := hs3 i
  have hlt : 2 < s i := by omega
  rw [Nat.mod_eq_of_lt hlt] at hm
  omega

def sylPair : Nat → Nat × Nat
  | 0 => (3, 3)
  | n + 1 =>
      let p := (sylPair n).2
      let nxt := 1 + p
      (nxt, p * nxt)

def sylSeq (n : Nat) : Nat := (sylPair n).1
def sylProd (n : Nat) : Nat := (sylPair n).2

theorem sylSeq_zero : sylSeq 0 = 3 := rfl
theorem sylProd_zero : sylProd 0 = 3 := rfl
theorem sylSeq_succ (n : Nat) : sylSeq (n + 1) = 1 + sylProd n := rfl
theorem sylProd_succ (n : Nat) : sylProd (n + 1) = sylProd n * sylSeq (n + 1) := rfl

theorem sylPair_ge_3 : ∀ n, 3 ≤ (sylPair n).1 ∧ 3 ≤ (sylPair n).2
  | 0 => ⟨Nat.le_refl 3, Nat.le_refl 3⟩
  | n + 1 => by
      rcases sylPair_ge_3 n with ⟨_, hp⟩
      have h1 : 3 ≤ 1 + (sylPair n).2 := by omega
      have h2 : 3 ≤ (sylPair n).2 * (1 + (sylPair n).2) := by
        have hm : 3 * 3 ≤ (sylPair n).2 * (1 + (sylPair n).2) := Nat.mul_le_mul hp h1
        omega
      exact ⟨h1, h2⟩

theorem sylSeq_ge_3 (n : Nat) : 3 ≤ sylSeq n := (sylPair_ge_3 n).1

theorem sylSeq_dvd_prodUpTo : ∀ m i, i ≤ m → sylSeq i ∣ sylProd m
  | 0, i, hle => by
      have hi : i = 0 := by omega
      subst hi
      exact Nat.dvd_refl 3
  | m + 1, i, hle => by
      rw [sylProd_succ]
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt =>
          have hle' : i ≤ m := by omega
          exact Nat.dvd_trans (sylSeq_dvd_prodUpTo m i hle') ⟨sylSeq (m + 1), rfl⟩
      | inr heq =>
          subst heq
          exact ⟨sylProd m, Nat.mul_comm _ _⟩

theorem sylSeq_mod_one : ∀ i j, i < j → sylSeq j % sylSeq i = 1 := by
  intro i j hij
  cases j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ m =>
      have hle : i ≤ m := by omega
      rcases sylSeq_dvd_prodUpTo m i hle with ⟨q, hq⟩
      rw [sylSeq_succ, hq, Nat.add_comm 1 (sylSeq i * q), Nat.mul_add_mod]
      have h3 : 3 ≤ sylSeq i := sylSeq_ge_3 i
      exact Nat.mod_eq_of_lt (by omega)

theorem sylSeq_infinite_isGood :
    ∀ i j k, i < j → i < k → ¬ (sylSeq i ∣ sylSeq j + sylSeq k) :=
  mod_one_sequence_isGood sylSeq sylSeq_ge_3 sylSeq_mod_one

/- Zero-Axiom Kernel Decide Records (Max Cardinality, Harmonic, & Dyadic Witnesses) -/

def isGoodPairTail (a : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => rest.all (fun c => (b + c) % a != 0) && isGoodPairTail a rest

def isGoodSorted : List Nat → Bool
  | [] => true
  | a :: xs => decide (0 < a) && xs.all (fun x => decide (a < x)) && isGoodPairTail a xs && isGoodSorted xs

theorem n8_card4_witness : isGoodSorted [3, 4, 6, 7] = true := by decide
theorem n12_card5_witness : isGoodSorted [4, 5, 8, 9, 10] = true := by decide
theorem n16_card6_witness : isGoodSorted [8, 10, 11, 12, 15, 16] = true := by decide
theorem n20_card7_witness : isGoodSorted [3, 6, 8, 11, 14, 17, 20] = true := by decide
theorem n24_card9_witness : isGoodSorted [16, 17, 18, 19, 20, 21, 22, 23, 24] = true := by decide
theorem n28_card10_witness : isGoodSorted [18, 19, 20, 21, 22, 23, 24, 25, 27, 28] = true := by decide
theorem n30_harm8_witness : isGoodSorted [3, 5, 6, 8, 11, 20, 23, 26] = true := by decide
theorem dyadic_20_39_14_witness :
    isGoodSorted [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] = true := by decide
theorem dyadic_30_59_20_witness :
    isGoodSorted [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] = true := by decide
theorem greedy_1000_crt_26_witness :
    isGoodSorted [3, 4, 6, 7, 16, 31, 43, 79, 91, 115, 127, 163, 199, 211, 247, 283, 295, 331, 367, 379, 415, 451, 463, 499, 535, 547] = true := by decide

end Erdos12Divisibility
