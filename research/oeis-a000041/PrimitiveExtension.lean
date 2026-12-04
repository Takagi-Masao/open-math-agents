import Std

namespace PartitionSearch

/-- Indices are positive, matching the summands in Sun's conjecture. -/
def Primitive (w : Nat → Nat) (k : Nat) : Prop :=
  ∀ i, 0 < i → i < k → ¬ w i ∣ w k

/-- A primitive witness outside a list of excluded indices can be appended to
any previous antichain. The list of previous indices is in reverse order. -/
theorem extend_of_primitive_candidates
    (w : Nat → Nat) (pos : ∀ i, 0 < w i)
    (inc : ∀ i j, 0 < i → i < j → w i < w j)
    (start stop : Nat) (previous candidates excluded : List Nat)
    (old : ∀ i ∈ previous, 0 < i ∧ i ≤ start)
    (anti : previous.Pairwise (fun i j => ¬ w i ∣ w j ∧ ¬ w j ∣ w i))
    (valid : ∀ k ∈ candidates, start < k ∧ k ≤ stop ∧ Primitive w k)
    (distinct : candidates.Nodup) (room : excluded.length < candidates.length) :
    ∃ k, start < k ∧ k ≤ stop ∧ k ∉ excluded ∧
      (k :: previous).Pairwise (fun i j => ¬ w i ∣ w j ∧ ¬ w j ∣ w i) := by
  classical
  have existsFree : ∃ k ∈ candidates, k ∉ excluded := by
    apply Classical.byContradiction
    intro noFree
    have sub : candidates ⊆ excluded := by
      intro k hk
      exact Classical.byContradiction fun h => noFree ⟨k, hk, h⟩
    exact (Nat.not_le_of_lt room) (distinct.length_le_of_subset sub)
  obtain ⟨k, hk, free⟩ := existsFree
  obtain ⟨afterStart, beforeStop, prim⟩ := valid k hk
  refine ⟨k, afterStart, beforeStop, free, List.pairwise_cons.mpr ⟨?_, anti⟩⟩
  intro i hi
  obtain ⟨ipos, ile⟩ := old i hi
  have ilt := Nat.lt_of_le_of_lt ile afterStart
  refine ⟨?_, prim i ipos ilt⟩
  intro divides
  exact (Nat.not_le_of_lt (inc i k ipos ilt)) (Nat.le_of_dvd (pos i) divides)


/-- A prime factor of multiplicity one excludes every exponent above one. -/
theorem not_power_of_single_factor {n q : Nat}
    (divides : q ∣ n) (once : ¬ q*q ∣ n) (nonunit : 1 < q)
    (primeMul : ∀ a b : Nat, q ∣ a*b → q ∣ a ∨ q ∣ b) :
    ∀ x e : Nat, 1 < e → n ≠ x^e := by
  intro x e he eqn
  have root : ∀ t : Nat, q ∣ x^t → q ∣ x := by
    intro t
    induction t with
    | zero =>
      intro h
      have h1 : q ∣ 1 := by simpa using h
      have := Nat.le_of_dvd (by decide : 0 < 1) h1
      omega
    | succ t ih =>
      rw [Nat.pow_succ]
      intro h
      exact (primeMul _ _ h).elim ih id
  have hx := root e (eqn ▸ divides)
  have hxx : q*q ∣ x*x := Nat.mul_dvd_mul hx hx
  have ht : e = 2 + (e-2) := by omega
  apply once
  rw [eqn, ht, Nat.pow_add, Nat.pow_two]
  exact Nat.dvd_mul_right_of_dvd hxx _

/-- An exclusive divisor for each entry rules out divisibility at distinct indices. -/
theorem antichain_of_exclusive_factors (a q : Nat → Nat)
    (own : ∀ i, q i ∣ a i) (exclusive : ∀ i j, i ≠ j → ¬ q i ∣ a j) :
    ∀ i j, i ≠ j → ¬ a i ∣ a j := by
  intro i j hij divides
  exact exclusive i j hij (Nat.dvd_trans (own i) divides)

/-- A sum obtained by using each position in a finite list at most once. -/
def HasSubsetSum (weights : List Nat) (s : Nat) : Prop :=
  ∃ chosen : List Nat, chosen.Sublist weights ∧ chosen.sum = s

/-- Two translated integer intervals touch when the new weight is at most
the number of integers in the old interval. -/
theorem extend_subset_sum_interval {weights : List Nat} {lo hi w : Nat}
    (cover : ∀ s, lo ≤ s → s ≤ hi → HasSubsetSum weights s)
    (overlap : lo + w ≤ hi + 1) :
    ∀ s, lo ≤ s → s ≤ hi + w → HasSubsetSum (w :: weights) s := by
  intro s hs htop
  by_cases old : s ≤ hi
  · obtain ⟨chosen, sub, hsum⟩ := cover s hs old
    exact ⟨chosen, sub.cons w, hsum⟩
  · obtain ⟨chosen, sub, hsum⟩ := cover (s - w) (by omega) (by omega)
    exact ⟨w :: chosen, sub.cons_cons w, by simp only [List.sum_cons, hsum]; omega⟩

/-- If an exchange is larger than the preceding total, the full preceding
list represents that total exactly and covers the intervening gap from below. -/
theorem extend_subset_sum_approximation {weights : List Nat} {w tolerance : Nat}
    (cover : ∀ x, x ≤ weights.sum →
      ∃ s, HasSubsetSum weights s ∧ s ≤ x ∧ x ≤ s + tolerance)
    (step : w ≤ weights.sum + tolerance + 1) :
    ∀ x, x ≤ weights.sum + w →
      ∃ s, HasSubsetSum (w :: weights) s ∧ s ≤ x ∧ x ≤ s + tolerance := by
  intro x htop
  by_cases old : x ≤ weights.sum
  · obtain ⟨s, ⟨chosen, sub, hsum⟩, hlo, hhi⟩ := cover x old
    exact ⟨s, ⟨chosen, sub.cons w, hsum⟩, hlo, hhi⟩
  by_cases useNew : w ≤ x
  · obtain ⟨s, ⟨chosen, sub, hsum⟩, hlo, hhi⟩ := cover (x - w) (by omega)
    exact ⟨w + s, ⟨w :: chosen, sub.cons_cons w, by simp [hsum]⟩, by omega, by omega⟩
  · exact ⟨weights.sum, ⟨weights, (List.Sublist.refl weights).cons w, rfl⟩, by omega, by omega⟩


/-- Every deletion of at most `d` entries preserves the central sum interval. -/
def RobustCentral (weights : List Nat) (lo d : Nat) : Prop :=
  ∀ (kept : List Nat), kept.Sublist weights → weights.length ≤ kept.length + d →
    ∀ t, lo ≤ t → t + lo ≤ kept.sum → HasSubsetSum kept t

theorem robust_prepend {weights : List Nat} {lo d w : Nat}
    (old : RobustCentral weights lo d)
    (room : ∀ (kept : List Nat), kept.Sublist weights → weights.length ≤ kept.length + d →
      2 * lo + w ≤ kept.sum + 1) :
    RobustCentral (w :: weights) lo d := by
  intro kept sub len
  simp only [List.length_cons] at len
  rcases List.sublist_cons_iff.mp sub with drop | ⟨tail, rfl, keep⟩
  · exact old kept drop (by omega)
  · simp only [List.length_cons] at len
    have count : weights.length ≤ tail.length + d := by omega
    have space := room tail keep count
    intro t ht htop
    simp only [List.sum_cons] at htop
    by_cases previous : t + lo ≤ tail.sum
    · obtain ⟨xs, hxs, hsum⟩ := old tail keep count t ht previous
      exact ⟨xs, hxs.cons w, hsum⟩
    · obtain ⟨xs, hxs, hsum⟩ := old tail keep count (t - w) (by omega) (by omega)
      exact ⟨w :: xs, hxs.cons_cons w, by simp only [List.sum_cons, hsum]; omega⟩

/-- A correction interval survives adjoining an outside antichain whenever
the incompatible entries can be covered by the available erasures. -/
theorem translate_after_erasures {weights kept outside : List Nat} {d lo t : Nat}
    (anti : weights.Pairwise (fun a b => ¬ a ∣ b ∧ ¬ b ∣ a))
    (ext : outside.Pairwise (fun a b => ¬ a ∣ b ∧ ¬ b ∣ a))
    (sub : kept.Sublist weights) (loss : weights.length ≤ kept.length + d)
    (compatible : ∀ a ∈ outside, ∀ b ∈ kept, ¬ a ∣ b ∧ ¬ b ∣ a)
    (cover : RobustCentral weights lo d) (hl : lo ≤ t) (hr : t + lo ≤ kept.sum) :
    ∃ xs, xs.Sublist kept ∧ (outside ++ xs).Pairwise (fun a b => ¬ a ∣ b ∧ ¬ b ∣ a)
      ∧ (outside ++ xs).sum = outside.sum + t := by
  obtain ⟨xs, hx, ht⟩ := cover kept sub loss t hl hr
  refine ⟨xs, hx, List.pairwise_append.mpr ⟨ext, List.Pairwise.sublist (hx.trans sub) anti, ?_⟩, ?_⟩
  · exact fun a ha b hb => compatible a ha b (hx.subset hb)
  · rw [List.sum_append, ht]

/-- The indices from the square class 132335 stay in Ramanujan's common
modulo-5 and modulo-7 progression. -/
theorem orbit_index_mod_35 {n m : Nat} (orbit : 24 * n = 132335 * m + 1) :
    n % 35 = 19 := by
  have cancel : 19 * (24 * n) % 35 = n % 35 := by
    rw [← Nat.mul_assoc, Nat.mul_mod (19 * 24), show 19 * 24 % 35 = 1 by decide,
      Nat.one_mul, Nat.mod_mod]
  rw [← cancel, orbit, Nat.mul_add, ← Nat.mul_assoc, Nat.add_mod,
    Nat.mul_mod (19 * 132335), show 19 * 132335 % 35 = 0 by decide]
  simp

/-- A prescribed zero/one residue selects exactly the lower divisors. -/
theorem divides_iff_selected {v upper : Nat} (pick : Prop) [Decidable pick]
    (residue : upper % v = if pick then 0 else 1) : v ∣ upper ↔ pick := by
  by_cases h : pick
  · simp [h] at residue
    exact ⟨fun _ => h, fun _ => Nat.dvd_of_mod_eq_zero residue⟩
  · simp [h] at residue
    constructor
    · intro divides
      have zero := Nat.mod_eq_zero_of_dvd divides
      omega
    · exact fun h' => (h h').elim

/-- All weights in a band of ratio at most R are incomparable once the
integer quotients from 2 through R have been excluded. -/
theorem band_incomparable {a b R : Nat} (ha : 0 < a) (order : a < b)
    (band : b ≤ a * R)
    (avoid : ∀ q, 2 ≤ q → q ≤ R → b ≠ a * q) : ¬ a ∣ b ∧ ¬ b ∣ a := by
  constructor
  · rintro ⟨q, he⟩
    have bound : q ≤ R := by
      apply Nat.le_of_mul_le_mul_left _ ha
      simpa [← he] using band
    have large : 2 ≤ q := by
      cases q with
      | zero => simp at he; omega
      | succ q =>
        cases q with
        | zero => simp at he; omega
        | succ => omega
    exact avoid q large bound he
  · exact fun h => (Nat.not_le_of_gt order) (Nat.le_of_dvd ha h)

/-- A factor of the modulus above two protects its multiple from a larger
shifted partition value when the unshifted value is zero modulo the modulus. -/
theorem shift_two_incomparable {factor M lower p : Nat} (large : 2 < factor)
    (factorLower : factor ∣ lower) (modulus : factor ∣ M) (zero : M ∣ p)
    (positive : 0 < lower) (order : lower < p + 2) :
    ¬ lower ∣ p + 2 ∧ ¬ p + 2 ∣ lower := by
  constructor
  · intro h
    have divides := (Nat.dvd_add_iff_right (Nat.dvd_trans modulus zero)).mpr
      (Nat.dvd_trans factorLower h)
    exact (Nat.not_le_of_gt large) (Nat.le_of_dvd (by decide : 0 < 2) divides)
  · exact fun h => (Nat.not_le_of_gt order) (Nat.le_of_dvd positive h)

/-- The residues of powers of three exclude two modulo thirteen. -/
theorem three_pow_mod_thirteen (k : Nat) :
    3^k % 13 = 1 ∨ 3^k % 13 = 3 ∨ 3^k % 13 = 9 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- In a covered interval, choose the start residue and retain a block of
length equal to the interval length minus d plus one. -/
theorem covered_start_in_residue {lo hi d r : Nat} (hd : 0 < d)
    (room : lo + d ≤ hi + 1) (P : Nat → Prop)
    (covered : ∀ t, lo ≤ t → t ≤ hi → P t) :
    ∃ start, lo ≤ start ∧ start ≤ hi ∧ start < lo + d ∧ start % d = r % d ∧
      ∀ j, j + lo + d ≤ hi + 1 → P (start + j) := by
  have ha := Nat.mod_lt lo hd
  have hb := Nat.mod_lt r hd
  suffices h : ∃ e, e < d ∧ (lo + e) % d = r % d by
    obtain ⟨e, he, hres⟩ := h
    exact ⟨lo + e, by omega, by omega, by omega, hres,
      fun j hj => covered _ (by omega) (by omega)⟩
  by_cases h : lo % d ≤ r % d
  · let e := r % d - lo % d
    have he : lo % d + e = r % d := by dsimp [e]; omega
    refine ⟨e, by omega, ?_⟩
    rw [← Nat.mod_add_mod lo d e, he, Nat.mod_eq_of_lt hb]
  · let e := d + r % d - lo % d
    have he : lo % d + e = r % d + d := by dsimp [e]; omega
    refine ⟨e, by omega, ?_⟩
    rw [← Nat.mod_add_mod lo d e, he, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- Either of two subsets of the same block can translate a covered interval.
Only one of these alternatives is used in each representation. -/
theorem exchange_subset_sum_interval {pool block : List Nat} {lo hi a b : Nat}
    (cover : ∀ n, lo ≤ n → n ≤ hi → HasSubsetSum pool n)
    (ha : HasSubsetSum block a) (hb : HasSubsetSum block b)
    (touch : lo + b ≤ hi + a + 1) :
    ∀ n, lo + a ≤ n → n ≤ hi + b → HasSubsetSum (pool ++ block) n := by
  have translate (s : Nat) (hs : HasSubsetSum block s) (n : Nat)
      (low : lo + s ≤ n) (high : n ≤ hi + s) : HasSubsetSum (pool ++ block) n := by
    obtain ⟨xs, hxs, sx⟩ := cover (n - s) (by omega) (by omega)
    obtain ⟨ys, hys, sy⟩ := hs
    refine ⟨xs ++ ys, hxs.append hys, ?_⟩
    rw [List.sum_append, sx, sy]
    omega
  intro n hn htop
  by_cases left : n ≤ hi + a
  · exact translate a ha n hn left
  · exact translate b hb n (by omega) htop

end PartitionSearch
