import Target
import CatenaryBalance

open Finset CatenaryFiber

private theorem sparse {k : ℕ} (u : Counts k) (small : size u ≤ 1) :
    u = 0 ∨ ∃ i, u = single i 1 := by
  by_cases hz : size u = 0
  · left
    funext i
    have hle : u i ≤ size u := single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ _)
    change u i = 0
    omega
  right
  have hsum : (∑ i, u i) ≠ 0 := hz
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hsum
  have splitSum := sum_erase_add univ u (mem_univ i)
  have sizeEq : size u = 1 := by omega
  change (∑ j ∈ univ.erase i, u j) + u i = size u at splitSum
  have hiOne : u i = 1 := by omega
  have restZero : (∑ j ∈ univ.erase i, u j) = 0 := by omega
  refine ⟨i, funext fun j => ?_⟩
  by_cases hji : j = i
  · subst j
    simpa [single] using hiOne
  · have hle := single_le_sum (f := u) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hji, mem_univ _⟩)
    rw [restZero] at hle
    simpa [single, hji] using hle

private theorem small_step_eq {a h d k n : ℕ} (ha : 0 < a) (hh : 1 < h) (hd : 0 < d)
    {z w : Fiber a h d k n} (edge : distance z.val w.val ≤ 1) :
    z = w := by
  let common : Counts k := fun i => min (z.val i) (w.val i)
  let u : Counts k := fun i => z.val i - common i
  let v : Counts k := fun i => w.val i - common i
  have zu : z.val = common + u := by
    funext i
    exact (Nat.add_sub_of_le (min_le_left (z.val i) (w.val i))).symm
  have wv : w.val = common + v := by
    funext i
    exact (Nat.add_sub_of_le (min_le_right (z.val i) (w.val i))).symm
  have usize : size u ≤ 1 := (le_max_left _ _).trans edge
  have vsize : size v ≤ 1 := (le_max_right _ _).trans edge
  have total : weight a h d z.val = weight a h d w.val := z.property.trans w.property.symm
  simp only [weight, zu, wv, weighted_add] at total
  have res := Nat.add_left_cancel total
  apply Subtype.ext
  rw [zu, wv]
  congr 1
  have genpos (i : Fin (k + 1)) : 0 < generator a h d k i := by
    by_cases hi : i = 0
    · simpa [generator, hi] using ha
    · simp [generator, hi, Nat.mul_pos ha (by omega : 0 < h)]
  have inj : Function.Injective (generator a h d k) := by
    have gt0 (i : Fin (k + 1)) (hi : i ≠ 0) : a < generator a h d k i := by
      unfold generator
      rw [ite_eq_right hi]
      have := Nat.mul_lt_mul_of_pos_left hh ha
      simp only [mul_one] at this
      omega
    intro i j heq
    by_cases hi : i = 0
    · subst i
      by_contra hj
      have hgt := gt0 j (Ne.symm hj)
      simp [generator, Ne.symm hj] at heq hgt
      omega
    by_cases hj : j = 0
    · subst j
      have hgt := gt0 i hi
      simp [generator, hi] at heq hgt
      omega
    · simp only [generator, ite_eq_right hi, ite_eq_right hj] at heq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq))
  rcases sparse u usize with hu | ⟨i, hu⟩ <;>
    rcases sparse v vsize with hv | ⟨j, hv⟩
  · rw [hu, hv]
  · simp [hu, hv, weighted, single, ite_mul] at res
    exact (Nat.ne_of_gt (genpos j) res.symm).elim
  · simp [hu, hv, weighted, single, ite_mul] at res
    exact (Nat.ne_of_gt (genpos i) res).elim
  · rw [hu, hv]
    simp only [hu, hv, weighted_single, one_mul] at res
    rw [inj res]

private theorem small_path_eq {a h d k n : ℕ} (ha : 0 < a) (hh : 1 < h) (hd : 0 < d)
    {z w : Fiber a h d k n}
    (p : Relation.ReflTransGen (fun u v : Fiber a h d k n => distance u.val v.val ≤ 1) z w) :
    z = w := by
  induction p with
  | refl => rfl
  | tail earlier step ih => exact ih.trans (small_step_eq ha hh hd step)

theorem wishpool_solution : wishpool_target_prop := by
  intro a h d k hd cop hh hk hka
  change ∀ degree : ℕ, ((∃ n, Nonempty (Fiber a h d k n) ∧
    IsLeast {B | Connects a h d k n B} degree) ∧ 0 ≤ degree ∧ degree ≤ h + 1) →
      degree = 0 ∨ degree = 2 ∨ degree = h + 1
  intro degree memDegree
  rcases memDegree with ⟨⟨n, ⟨reference⟩, least⟩, _, bound⟩
  have ha : 0 < a := by omega
  by_cases top : degree = h + 1
  · exact Or.inr (Or.inr top)
  have degreeConnects : Connects a h d k n degree := least.1
  have boundH : degree ≤ h := by omega
  have hConnects : Connects a h d k n h := by
    intro z w
    induction degreeConnects z w with
    | refl => exact .refl
    | tail earlier step ih => exact ih.tail (le_trans step boundH)
  obtain ⟨z, indexMod, minCount⟩ := min_fiber_point (show 0 < k by omega) reference
  have minIndex : indexSum z.val < a := by
    rw [indexMod]
    exact Nat.mod_lt _ ha
  have same (u : Fiber a h d k n) :=
    minimum_class_path ha hd (show k ≤ a by omega) cop minIndex minCount (hConnects z u)
  have twoConnects : Connects a h d k n 2 := by
    intro u v
    exact CatenaryBalance.same_class_connects ha u v ((same u).2.trans (same v).2.symm)
      ((same u).1.trans (same v).1.symm)
  have dle2 : degree ≤ 2 := least.2 twoConnects
  by_cases one : degree = 1
  · rw [one] at degreeConnects
    have zeroConnects : Connects a h d k n 0 := by
      intro u v
      have eq := small_path_eq ha hh hd (degreeConnects u v)
      subst v
      exact .refl
    exact Or.inl (Nat.eq_zero_of_le_zero (least.2 zeroConnects))
  omega
