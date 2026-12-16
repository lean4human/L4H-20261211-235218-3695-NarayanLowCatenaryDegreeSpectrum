import Mathlib

open Finset

namespace CatenaryFiber

abbrev Counts (k : ℕ) := Fin (k + 1) → ℕ

def generator (a h d k : ℕ) (i : Fin (k + 1)) : ℕ :=
  if i = 0 then a else a * h + i.val * d

def weighted {k : ℕ} (w : Counts k) (z : Counts k) : ℕ :=
  ∑ i, z i * w i

def size {k : ℕ} (z : Counts k) : ℕ := ∑ i, z i

def positiveCount {k : ℕ} (z : Counts k) : ℕ :=
  weighted (fun i => if i = 0 then 0 else 1) z

def indexSum {k : ℕ} (z : Counts k) : ℕ := weighted Fin.val z

def weight {k : ℕ} (a h d : ℕ) (z : Counts k) : ℕ := weighted (generator a h d k) z

def distance {k : ℕ} (z w : Counts k) : ℕ :=
  max (∑ i, (z i - min (z i) (w i))) (∑ i, (w i - min (z i) (w i)))

abbrev Fiber (a h d k n : ℕ) := {z : Counts k // weight a h d z = n}

abbrev Connects (a h d k n B : ℕ) : Prop :=
  ∀ z w : Fiber a h d k n, Relation.ReflTransGen
    (fun u v : Fiber a h d k n => distance u.val v.val ≤ B) z w

theorem weighted_add {k : ℕ} (c u v : Counts k) :
    weighted c (u + v) = weighted c u + weighted c v := by
  simp [weighted, Pi.add_apply, add_mul, sum_add_distrib]

theorem size_eq {k : ℕ} (z : Counts k) : size z = z 0 + positiveCount z := by
  classical
  have h0 : (∑ i : Fin (k + 1), if i = 0 then z i else 0) = z 0 := by simp
  rw [size, positiveCount, weighted, ← h0, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0 <;> simp [hi]

theorem weight_eq {k a h d : ℕ} (z : Counts k) :
    weight a h d z = a * (z 0 + h * positiveCount z) + d * indexSum z := by
  classical
  unfold weight generator positiveCount indexSum weighted
  have h0 : (∑ i : Fin (k + 1), if i = 0 then z i else 0) = z 0 := by simp
  rw [← h0]
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · subst i
    simp [mul_comm]
  · simp only [ite_eq_right hi, mul_one]
    ring

theorem count_le_index {k : ℕ} (z : Counts k) : positiveCount z ≤ indexSum z := by
  unfold positiveCount indexSum weighted
  apply sum_le_sum
  intro i _
  apply Nat.mul_le_mul_left
  by_cases hi : i = 0
  · simp [hi]
  · simp only [ite_eq_right hi]
    have hv : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
    omega

theorem index_le_count {k : ℕ} (z : Counts k) : indexSum z ≤ k * positiveCount z := by
  unfold indexSum positiveCount weighted
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i = 0
  · subst i
    simp
  · simp only [ite_eq_right hi, mul_one]
    have hi' := i.isLt
    exact le_trans (Nat.mul_le_mul_left _ (show i.val ≤ k by omega)) (by rw [mul_comm])

theorem same_residue {k a h d n : ℕ} (coprime : a.Coprime d)
    (z w : Fiber a h d k n) : indexSum z.val ≡ indexSum w.val [MOD a] := by
  apply Nat.ModEq.cancel_left_of_coprime coprime
  have hw : weight a h d z.val = weight a h d w.val := z.property.trans w.property.symm
  rw [weight_eq, weight_eq] at hw
  have hm := congrArg (· % a) hw
  simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right] using hm

def single {k : ℕ} (i : Fin (k + 1)) (value : ℕ) : Counts k :=
  fun j => if j = i then value else 0

theorem weighted_single {k : ℕ} (c : Counts k) (i : Fin (k + 1)) (v : ℕ) :
    weighted c (single i v) = v * c i := by
  simp [weighted, single, ite_mul]

theorem min_fiber_point {a h d k n : ℕ} (hk : 0 < k)
    (ref : Fiber a h d k n) :
    ∃ z : Fiber a h d k n,
      indexSum z.val = indexSum ref.val % a ∧
      k * positiveCount z.val < indexSum z.val + k := by
  let s := indexSum ref.val % a
  let q := s / k
  let r := s % k
  let kr : Fin (k + 1) := ⟨r, by have := Nat.mod_lt s hk; omega⟩
  let kk : Fin (k + 1) := ⟨k, by omega⟩
  let t : Counts k := single kk q + single kr (if r = 0 then 0 else 1)
  have hkne : kk ≠ 0 := fun e => (Nat.ne_of_gt hk) (congrArg Fin.val e)
  have div := Nat.mod_add_div s k
  change r + k * q = s at div
  have hr : r < k := Nat.mod_lt s hk
  have ht0 : t 0 = 0 := by
    by_cases hz : r = 0
    · simp [t, single, hz, Ne.symm hkne]
    · have hne : kr ≠ 0 := fun e => hz (congrArg Fin.val e)
      simp [t, single, hz, Ne.symm hkne, Ne.symm hne]
  have htN : positiveCount t = q + (if r = 0 then 0 else 1) := by
    by_cases hz : r = 0
    · simp [t, positiveCount, weighted_add, weighted_single, hkne, hz]
    · have hne : kr ≠ 0 := fun e => hz (congrArg Fin.val e)
      simp [t, positiveCount, weighted_add, weighted_single, hkne, hz, hne]
  have htS : indexSum t = s := by
    by_cases hz : r = 0
    · simp [t, indexSum, weighted_add, weighted_single, kk, hz]
      nlinarith
    · simp [t, indexSum, weighted_add, weighted_single, kk, kr, hz]
      nlinarith
  have htSmall : k * positiveCount t < s + k := by
    rw [htN, mul_add]
    split <;> simp_all
    omega
  have s_le : s ≤ indexSum ref.val := Nat.mod_le _ _
  have ht_le : positiveCount t ≤ positiveCount ref.val := by
    by_contra! hbad
    have hm := Nat.mul_le_mul_left k (show positiveCount ref.val + 1 ≤ positiveCount t by omega)
    rw [mul_add, mul_one] at hm
    have hi := index_le_count ref.val
    omega
  let extra := ref.val 0 + h * (positiveCount ref.val - positiveCount t) +
    d * (indexSum ref.val / a)
  let z : Counts k := single 0 extra + t
  have hz0 : z 0 = extra := by simp [z, single, ht0]
  have hzN : positiveCount z = positiveCount t := by simp [z, positiveCount, weighted_add, weighted_single]
  have hzS : indexSum z = s := by
    simpa [z, indexSum, weighted_add, weighted_single] using htS
  have ref_div := Nat.mod_add_div (indexSum ref.val) a
  change s + a * (indexSum ref.val / a) = indexSum ref.val at ref_div
  have hned := Nat.sub_add_cancel ht_le
  have hz : weight a h d z = n := by
    rw [← ref.property, weight_eq, weight_eq, hz0, hzN, hzS, ← ref_div]
    dsimp [extra]
    nlinarith [congrArg (fun t => a * h * t) hned]
  exact ⟨⟨z,hz⟩, hzS, by rw [hzN, hzS]; exact htSmall⟩

theorem minimum_class_step {a h d k n : ℕ} (ha : 0 < a) (hd : 0 < d) (hk : k ≤ a)
    (coprime : a.Coprime d) {z w : Fiber a h d k n}
    (minIndex : indexSum z.val < a)
    (minCount : k * positiveCount z.val < indexSum z.val + k)
    (edge : distance z.val w.val ≤ h) :
    indexSum w.val = indexSum z.val ∧ positiveCount w.val = positiveCount z.val := by
  have mod := same_residue coprime w z
  change indexSum w.val % a = indexSum z.val % a at mod
  rw [Nat.mod_eq_of_lt minIndex] at mod
  have congruence : indexSum z.val + a * (indexSum w.val / a) = indexSum w.val := by
    simpa only [mod] using Nat.mod_add_div (indexSum w.val) a
  have hS : indexSum z.val ≤ indexSum w.val := by omega
  have hN : positiveCount z.val ≤ positiveCount w.val := by
    by_contra! hbad
    have h := Nat.mul_le_mul_left k (show positiveCount w.val + 1 ≤ positiveCount z.val by omega)
    rw [mul_add, mul_one] at h
    have hi := index_le_count w.val
    omega
  have hNEq : positiveCount w.val = positiveCount z.val := by
    by_contra hne
    let common : Counts k := fun i => min (z.val i) (w.val i)
    let u : Counts k := fun i => z.val i - common i
    let v : Counts k := fun i => w.val i - common i
    have zu : z.val = common + u := by
      funext i
      exact (Nat.add_sub_of_le (min_le_left (z.val i) (w.val i))).symm
    have wv : w.val = common + v := by
      funext i
      exact (Nat.add_sub_of_le (min_le_right (z.val i) (w.val i))).symm
    have hsize : size u ≤ h := le_trans (le_max_left _ _) edge
    rw [size_eq] at hsize
    simp only [zu, wv, positiveCount, weighted_add] at hN hne
    change positiveCount common + positiveCount u ≤ positiveCount common + positiveCount v at hN
    change ¬ (positiveCount common + positiveCount v = positiveCount common + positiveCount u) at hne
    simp only [zu, wv, indexSum, weighted_add] at hS
    change indexSum common + indexSum u ≤ indexSum common + indexSum v at hS
    have hsResidual : indexSum u ≤ indexSum v := Nat.le_of_add_le_add_left hS
    have strictN : positiveCount u + 1 ≤ positiveCount v := by omega
    have hn := Nat.mul_le_mul_left h strictN
    rw [mul_add, mul_one] at hn
    have wt : weight a h d z.val = weight a h d w.val := z.property.trans w.property.symm
    simp only [zu, wv, weight, weighted_add] at wt
    change weight a h d common + weight a h d u = weight a h d common + weight a h d v at wt
    have residual : weight a h d u = weight a h d v := Nat.add_left_cancel wt
    rw [weight_eq, weight_eq] at residual
    have hsMul := Nat.mul_le_mul_left d hsResidual
    have hzero : v 0 + h ≤ u 0 := by
      by_contra! hu
      have hl : u 0 + h * positiveCount u < v 0 + h * positiveCount v := by omega
      have hm := Nat.mul_lt_mul_of_pos_left hl ha
      omega
    have empty : positiveCount u = 0 := by omega
    have indexEmpty : indexSum u = 0 := by
      simpa [empty] using index_le_count u
    have nonzero : 0 < indexSum v := by
      have := count_le_index v
      omega
    have hw : 0 < d * indexSum v := Nat.mul_pos hd nonzero
    simp only [empty, indexEmpty, mul_zero, add_zero] at residual
    have huv : u 0 ≤ v 0 + h * positiveCount v := by
      simp only [empty, zero_add] at strictN
      have hh := Nat.mul_le_mul_left h strictN
      simp only [mul_one] at hh
      omega
    have huva := Nat.mul_le_mul_left a huv
    omega
  refine ⟨?_, hNEq⟩
  have bound := index_le_count w.val
  rw [hNEq] at bound
  by_contra hne
  have hq : 1 ≤ indexSum w.val / a := by
    by_contra! hb
    have hz : indexSum w.val / a = 0 := Nat.lt_one_iff.mp hb
    exact hne (by simpa [hz] using congruence.symm)
  have hq' := Nat.mul_le_mul_left a hq
  rw [mul_one] at hq'
  omega

theorem minimum_class_path {a h d k n : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hk : k ≤ a) (coprime : a.Coprime d)
    {z w : Fiber a h d k n}
    (minIndex : indexSum z.val < a)
    (minCount : k * positiveCount z.val < indexSum z.val + k)
    (path : Relation.ReflTransGen (fun u v : Fiber a h d k n => distance u.val v.val ≤ h) z w) :
    indexSum w.val = indexSum z.val ∧ positiveCount w.val = positiveCount z.val := by
  induction path with
  | refl => exact ⟨rfl, rfl⟩
  | @tail u v path edge ih =>
    obtain ⟨s, t⟩ := ih
    obtain ⟨s', t'⟩ := minimum_class_step ha hd hk coprime
      (minIndex := s ▸ minIndex) (minCount := by simpa only [s, t] using minCount) edge
    exact ⟨s'.trans s, t'.trans t⟩

end CatenaryFiber
