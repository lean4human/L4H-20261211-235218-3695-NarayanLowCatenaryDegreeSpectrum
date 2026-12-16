import CatenaryFiber

open Finset CatenaryFiber

namespace CatenaryBalance

private theorem size_add {k : ℕ} (u v : Counts k) :
    size (u + v) = size u + size v := by
  simp [size, Pi.add_apply, sum_add_distrib]

private theorem size_single {k : ℕ} (i : Fin (k + 1)) :
    size (single i 1) = 1 := by simp [size, single]

private theorem distance_add_le {k : ℕ} (c u v : Counts k) :
    distance (c + u) (c + v) ≤ max (size u) (size v) := by
  apply max_le
  · refine (sum_le_sum (fun i _ => ?_)).trans (le_max_left _ _)
    simp only [Pi.add_apply]
    have hm : c i ≤ min (c i + u i) (c i + v i) := le_min (Nat.le_add_right ..) (Nat.le_add_right ..)
    omega
  · refine (sum_le_sum (fun i _ => ?_)).trans (le_max_right _ _)
    simp only [Pi.add_apply]
    have hm : c i ≤ min (c i + u i) (c i + v i) := le_min (Nat.le_add_right ..) (Nat.le_add_right ..)
    omega

private def Balanced {k : ℕ} (z : Counts k) : Prop :=
  ∀ i j : Fin (k + 1), i ≠ 0 → j ≠ 0 → 0 < z i → 0 < z j → j.val ≤ i.val + 1

private def energy {k : ℕ} (z : Counts k) : ℕ :=
  weighted (fun i => i.val ^ 2) z

private theorem balance_step {a h d k n : ℕ}
    (z : Fiber a h d k n) (unbalanced : ¬Balanced z.val) :
    ∃ w : Fiber a h d k n, distance z.val w.val ≤ 2 ∧ energy w.val < energy z.val ∧
      positiveCount w.val = positiveCount z.val ∧ indexSum w.val = indexSum z.val := by
  unfold Balanced at unbalanced
  push Not at unbalanced
  obtain ⟨i, j, hi, hj, hzi, hzj, gap⟩ := unbalanced
  let r : Fin (k + 1) := ⟨i.val + 1, by have := j.isLt; omega⟩
  let s : Fin (k + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
  have rne : r ≠ 0 := fun e => by have hh := congrArg Fin.val e; change i.val + 1 = 0 at hh; omega
  have sne : s ≠ 0 := fun e => by have hh := congrArg Fin.val e; change j.val - 1 = 0 at hh; omega
  have ij : i ≠ j := fun e => by subst j; omega
  let shell := single i 1 + single j 1
  let moved := single r 1 + single s 1
  let core : Counts k := fun t => z.val t - shell t
  have zEq : z.val = core + shell := by
    funext t
    change z.val t = z.val t - shell t + shell t
    have ht : shell t ≤ z.val t := by
      by_cases ti : t = i
      · subst t
        simpa [shell, single, ij] using (Nat.succ_le_of_lt hzi)
      by_cases tj : t = j
      · subst t
        simpa [shell, single, Ne.symm ij] using (Nat.succ_le_of_lt hzj)
      simp [shell, single, ti, tj]
    omega
  let w : Counts k := core + moved
  have hs0 : shell 0 = 0 := by simp [shell, single, Ne.symm hi, Ne.symm hj]
  have hm0 : moved 0 = 0 := by simp [moved, single, Ne.symm rne, Ne.symm sne]
  have h0 : w 0 = z.val 0 := by rw [zEq]; simp [w, hs0, hm0]
  have hcount : positiveCount w = positiveCount z.val := by
    rw [zEq]
    simp [w, shell, moved, positiveCount, weighted_add, weighted_single, hi, hj, rne, sne]
  have hind : indexSum w = indexSum z.val := by
    rw [zEq]
    simp [w, shell, moved, indexSum, weighted_add, weighted_single, r, s, add_assoc]
    omega
  have hw : weight a h d w = n := by
    rw [weight_eq, h0, hcount, hind, ← weight_eq]
    exact z.property
  refine ⟨⟨w,hw⟩, ?_, ?_, hcount, hind⟩
  · change distance z.val w ≤ 2
    rw [zEq]
    have dist := distance_add_le core shell moved
    simpa [w, shell, moved, size_add, size_single] using dist
  · change energy w < energy z.val
    rw [zEq]
    simp [energy, w, shell, moved, weighted_add, weighted_single, r, s]
    have hj' : 1 ≤ j.val := by omega
    have hsum : j.val - 1 + 1 = j.val := Nat.sub_add_cancel hj'
    have gap' : i.val + 1 ≤ j.val - 1 := by omega
    nlinarith [congrArg (fun x : ℕ => x ^ 2) hsum]

private theorem balanced_support {k : ℕ} (z : Counts k) (balanced : Balanced z)
    (nonempty : positiveCount z ≠ 0) :
    ∃ p : Fin (k + 1), p ≠ 0 ∧ 0 < z p ∧
      ∀ i : Fin (k + 1), i ≠ 0 → 0 < z i → p.val ≤ i.val ∧ i.val ≤ p.val + 1 := by
  classical
  let used := univ.filter (fun i : Fin (k + 1) => i ≠ 0 ∧ 0 < z i)
  unfold positiveCount weighted at nonempty
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero nonempty
  have hjne : j ≠ 0 := by
    rintro rfl
    simp at hj
  have hjpos : 0 < z j := by
    simp [hjne] at hj
    omega
  have someUsed : used.Nonempty := ⟨j, by simp [used, hjne, hjpos]⟩
  let p := used.min' someUsed
  have hp : p ≠ 0 ∧ 0 < z p := (mem_filter.mp (min'_mem used someUsed)).2
  refine ⟨p, hp.1, hp.2, fun i hi hzi => ⟨?_, balanced p i hp.1 hi hp.2 hzi⟩⟩
  exact min'_le used i (by simp [used, hi, hzi])

private theorem balanced_bounds {k : ℕ} (z : Counts k)
    {p : Fin (k + 1)} (hp : p ≠ 0) (hzp : 0 < z p)
    (support : ∀ i : Fin (k + 1), i ≠ 0 → 0 < z i → p.val ≤ i.val ∧ i.val ≤ p.val + 1) :
    p.val * positiveCount z ≤ indexSum z ∧ indexSum z < (p.val + 1) * positiveCount z := by
  have lo : p.val * positiveCount z ≤ indexSum z := by
    unfold positiveCount indexSum weighted
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : i = 0
    · subst i
      simp
    by_cases hzi : 0 < z i
    · simpa [hi, mul_comm] using Nat.mul_le_mul_left (z i) (support i hi hzi).1
    · have h0 : z i = 0 := by omega
      simp [h0]
  refine ⟨lo, ?_⟩
  unfold positiveCount indexSum weighted
  rw [mul_sum]
  apply sum_lt_sum
  · intro i _
    by_cases hi : i = 0
    · subst i
      simp
    by_cases hzi : 0 < z i
    · simpa [hi, mul_comm] using Nat.mul_le_mul_left (z i) (support i hi hzi).2
    · have h0 : z i = 0 := by omega
      simp [h0]
  · refine ⟨p, mem_univ _, ?_⟩
    simpa [hp, mul_comm] using Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self p.val) hzp

private theorem count_at_successor {k : ℕ} (z : Counts k)
    {p : Fin (k + 1)}
    (support : ∀ i : Fin (k + 1), i ≠ 0 → 0 < z i → p.val ≤ i.val ∧ i.val ≤ p.val + 1) :
    indexSum z = p.val * positiveCount z + (∑ i : Fin (k + 1), if i.val = p.val + 1 then z i else 0) := by
  unfold positiveCount indexSum weighted
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · subst i
    simp
  by_cases hzi : 0 < z i
  · obtain ⟨lo, up⟩ := support i hi hzi
    have hv : i.val = p.val ∨ i.val = p.val + 1 := by omega
    rcases hv with he | he
    · simp [hi, he, mul_comm]
    · simp only [ite_eq_right hi, mul_one, he, ite_true]
      ring
  · have hz : z i = 0 := by omega
    simp [hz]

private theorem balanced_unique {a h d k n : ℕ} (ha : 0 < a)
    (z w : Fiber a h d k n) (bz : Balanced z.val) (bw : Balanced w.val)
    (sameCount : positiveCount z.val = positiveCount w.val)
    (sameIndex : indexSum z.val = indexSum w.val) :
    z = w := by
  have totals : weight a h d z.val = weight a h d w.val := z.property.trans w.property.symm
  rw [weight_eq, weight_eq, sameCount, sameIndex] at totals
  have zeroEq : z.val 0 = w.val 0 := by
    have hv := Nat.add_right_cancel totals
    have hab := Nat.eq_of_mul_eq_mul_left ha hv
    omega
  apply Subtype.ext
  funext i
  by_cases hi : i = 0
  · simpa [hi] using zeroEq
  by_cases empty : positiveCount z.val = 0
  · have emptyW := sameCount.symm.trans empty
    have prodZ : z.val i * (if i = 0 then 0 else 1) ≤ positiveCount z.val :=
      by
        unfold positiveCount weighted
        exact single_le_sum (f := fun j => z.val j * (if j = 0 then 0 else 1))
          (fun _ _ => Nat.zero_le _) (mem_univ i)
    have prodW : w.val i * (if i = 0 then 0 else 1) ≤ positiveCount w.val :=
      by
        unfold positiveCount weighted
        exact single_le_sum (f := fun j => w.val j * (if j = 0 then 0 else 1))
          (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp only [ite_eq_right hi, mul_one, empty, emptyW, Nat.le_zero] at prodZ prodW
    exact prodZ.trans prodW.symm
  have nonemptyW : positiveCount w.val ≠ 0 := fun he => empty (sameCount.trans he)
  obtain ⟨p, hp, hzp, sz⟩ := balanced_support z.val bz empty
  obtain ⟨q, hq, hwq, sw⟩ := balanced_support w.val bw nonemptyW
  obtain ⟨zl, zu⟩ := balanced_bounds z.val hp hzp sz
  obtain ⟨wl, wu⟩ := balanced_bounds w.val hq hwq sw
  have pq : p = q := by
    apply Fin.ext
    apply le_antisymm
    · by_contra! hlt
      have hmm := Nat.mul_le_mul_right (positiveCount z.val) (show q.val + 1 ≤ p.val from hlt)
      rw [← sameCount, ← sameIndex] at wu
      omega
    · by_contra! hlt
      have hmm := Nat.mul_le_mul_right (positiveCount w.val) (show p.val + 1 ≤ q.val from hlt)
      rw [sameCount, sameIndex] at zu
      omega
  subst q
  have eqAtAllOthers : ∀ j : Fin (k + 1), j ≠ p → z.val j = w.val j := by
    intro j hjp
    by_cases hj0 : j = 0
    · simpa [hj0] using zeroEq
    by_cases successor : j.val = p.val + 1
    · have collapse (u : Counts k) :
          (∑ l : Fin (k + 1), if l.val = p.val + 1 then u l else 0) = u j := by
        have iffEq (l : Fin (k + 1)) : l.val = p.val + 1 ↔ l = j := by
          rw [← successor, Fin.val_inj]
        simp [iffEq]
      have zz := count_at_successor z.val sz
      have ww := count_at_successor w.val sw
      rw [collapse] at zz ww
      rw [sameCount, sameIndex] at zz
      omega
    · have hz : z.val j = 0 := by
        by_contra! hpos
        obtain ⟨lo, up⟩ := sz j hj0 (Nat.pos_of_ne_zero hpos)
        exact hjp (Fin.ext (by omega))
      have hw : w.val j = 0 := by
        by_contra! hpos
        obtain ⟨lo, up⟩ := sw j hj0 (Nat.pos_of_ne_zero hpos)
        exact hjp (Fin.ext (by omega))
      exact hz.trans hw.symm
  by_cases hip : i = p
  · subst i
    have erasure : (∑ j ∈ univ.erase p, z.val j) = ∑ j ∈ univ.erase p, w.val j := by
      exact sum_congr rfl (fun j hj => eqAtAllOthers j (ne_of_mem_erase hj))
    have totalSize : size z.val = size w.val := by rw [size_eq, size_eq, zeroEq, sameCount]
    unfold size at totalSize
    have ez := sum_erase_add univ z.val (mem_univ p)
    have ew := sum_erase_add univ w.val (mem_univ p)
    omega
  · exact eqAtAllOthers i hip

private theorem can_balance {a h d k n : ℕ} (z : Fiber a h d k n) :
    ∃ w : Fiber a h d k n, Balanced w.val ∧
      Relation.ReflTransGen (fun u v : Fiber a h d k n => distance u.val v.val ≤ 2) z w ∧
      positiveCount w.val = positiveCount z.val ∧ indexSum w.val = indexSum z.val := by
  have main (m : ℕ) : ∀ z : Fiber a h d k n, energy z.val = m →
      ∃ w : Fiber a h d k n, Balanced w.val ∧
        Relation.ReflTransGen (fun u v : Fiber a h d k n => distance u.val v.val ≤ 2) z w ∧
        positiveCount w.val = positiveCount z.val ∧ indexSum w.val = indexSum z.val := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro z em
      by_cases hz : Balanced z.val
      · exact ⟨z, hz, .refl, rfl, rfl⟩
      obtain ⟨w, step, smaller, wc, wi⟩ := balance_step z hz
      rw [em] at smaller
      obtain ⟨v, bv, chain, vc, vi⟩ := ih (energy w.val) smaller w rfl
      exact ⟨v, bv, chain.head step, vc.trans wc, vi.trans wi⟩
  exact main (energy z.val) z rfl

private theorem reverse_path {a h d k n : ℕ} {z w : Fiber a h d k n}
    (p : Relation.ReflTransGen (fun u v : Fiber a h d k n => distance u.val v.val ≤ 2) z w) :
    Relation.ReflTransGen (fun u v : Fiber a h d k n => distance u.val v.val ≤ 2) w z := by
  induction p with
  | refl => exact .refl
  | @tail u v earlier step ih =>
    have rev : distance v.val u.val ≤ 2 := by
      simpa only [distance, max_comm, min_comm] using step
    exact ih.head rev

theorem same_class_connects {a h d k n : ℕ} (ha : 0 < a)
    (z w : Fiber a h d k n)
    (sameCount : positiveCount z.val = positiveCount w.val)
    (sameIndex : indexSum z.val = indexSum w.val) :
    Relation.ReflTransGen (fun u v : Fiber a h d k n => distance u.val v.val ≤ 2) z w := by
  obtain ⟨u, bu, zu, uc, ui⟩ := can_balance z
  obtain ⟨v, bv, wv, vc, vi⟩ := can_balance w
  have uv := balanced_unique ha u v bu bv (uc.trans (sameCount.trans vc.symm))
    (ui.trans (sameIndex.trans vi.symm))
  subst v
  exact zu.trans (reverse_path wv)

end CatenaryBalance
