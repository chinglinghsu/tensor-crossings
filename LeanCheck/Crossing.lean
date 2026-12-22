import Init
/- Conditional certificates for Crossing v0.7. No external libraries. -/
namespace Crossing
open Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

-- s = sqrt n, q = sqrt epsilon, e = epsilon.
-- Window inequalities encode b = floor (q*n/10) when b is integral.
theorem choose (n s q e b : F) (hs : 16 ≤ s) (hn : s*s = n)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (he : q*q = e)
    (large : 100 ≤ e*s) (lo : 10*b ≤ q*n) (hi : q*n < 10*b+10) :
    1 ≤ b ∧ 10*b ≤ n ∧ q*n ≤ 20*b ∧ 100*s ≤ e*n ∧ 100*(b*b) ≤ e*n*n := by
  have sp : 0 ≤ s := by grind
  have np : 0 ≤ n := by have := mul_nonneg sp sp; grind
  have t := mul_le_mul_of_nonneg_right large sp
  rw [Semiring.mul_assoc e s s, hn] at t
  have a := mul_le_mul_of_nonneg_right hq1 hq
  have u := mul_le_mul_of_nonneg_right hq1 np
  have v := mul_le_mul_of_nonneg_right (show e ≤ q by grind) np
  have low : 20 ≤ q*n := by grind
  have bp : 1 ≤ b := by grind
  have w := mul_le_mul_of_nonneg_right lo (show 0 ≤ 10*b by grind)
  have z := mul_le_mul_of_nonneg_left lo (mul_nonneg hq np)
  have id : q*n*(q*n) = e*n*n := by rw [← he]; grind
  rw [id] at z
  grind

-- r = log2 R, k = log2 K, c = sqrt 2. Denominators are cleared.
theorem fixed (n s q e b c r k : F) (hs : 16 ≤ s) (hn : s*s = n)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (he : q*q = e)
    (large : 100 ≤ e*s) (lo : 10*b ≤ q*n) (hi : q*n < 10*b+10)
    (width : r*n ≤ c*n*n + 50*(s*n + b*b))
    (cost : k*b ≤ 50*n*n) :
    r ≤ (c+e)*n ∧ k*q ≤ 1000*n := by
  obtain ⟨bp, _, h, j, l⟩ := choose n s q e b hs hn hq hq1 he large lo hi
  have np : 0 < n := by have := mul_pos (show 0 < s by grind) (show 0 < s by grind); grind
  have nn : 0 ≤ n := by grind
  constructor
  · apply (mul_le_mul_iff_of_pos_right np).mp
    have := mul_le_mul_of_nonneg_right j nn
    grind
  · apply (mul_le_mul_iff_of_pos_right (show 0 < b by grind)).mp
    have := mul_le_mul_of_nonneg_right cost hq
    have := mul_le_mul_of_nonneg_left h nn
    grind

-- Section 4 after the analytic estimates. x=b^2/n, y=b/n,
-- w=b*E/n, u=log2 D_b(2H), p=log2(8H^3), c=sqrt 2.
theorem widthBudget (s x y w u p n c r : F)
    (hn : 0 ≤ n) (hs : 16 ≤ s) (hx : 0 ≤ x) (hy : 10*y ≤ 1)
    (err : 40*w ≤ 15*x + 156*s + 40*y)
    (entropy : 100*u ≤ 100*c*n + 1633*(s+x) + 485*w)
    (overhead : p ≤ 4*s) (rank : r ≤ p+u) :
    u ≤ c*n + 37*(s+x) ∧ r*n ≤ c*n*n + 50*(s*n + x*n) := by
  have a : u ≤ c*n + 37*(s+x) := by grind
  have t : r ≤ c*n + 50*(s+x) := by grind
  -- n is nonnegative in this application
  exact ⟨a, by have := mul_le_mul_of_nonneg_right t hn; grind⟩

-- h = H*b/n^2, 0.585 bounds (ln 2)^2/A from above.
theorem cutoff (h z : F) (main : 1000*z ≤ 585)
    (rest : 256000*h ≤ 256000*z + 960 + 62400 + 100) : h ≤ 1 := by grind

theorem costBudget (H b n k : F) (hb : 0 ≤ b) (height : H*b ≤ n*n)
    (hk : k ≤ 45*H) : k*b ≤ 50*n*n := by
  have t := mul_le_mul_of_nonneg_right hk hb
  have sq : 0 ≤ n*n := by
    cases (show 0 ≤ n ∨ n ≤ 0 from Std.le_total) with
    | inl h => exact mul_nonneg h h
    | inr h => exact mul_nonneg_of_nonpos_of_nonpos h h
  grind

-- A ceiling window for b near n^(3/4), m=n^(3/4), a=n^(1/4).
theorem near (n s m a b c r k : F)
    (am : a*m = n) (ms : m*m = s*n) (ha : 20 ≤ a) (cube : m = a*a*a)
    (lo : m ≤ b) (hi : b ≤ m+1)
    (width : r*n ≤ c*n*n + 50*(s*n+b*b)) (cost : k*b ≤ 50*n*n) :
    1 ≤ b ∧ 10*b ≤ n ∧ r ≤ c*n + 101*s ∧ k ≤ 50*n*a := by
  have aa := mul_le_mul_of_nonneg_right ha (show 0 ≤ a by grind)
  have aa20 : 400 ≤ a*a := by grind
  have aaa := mul_le_mul_of_nonneg_right aa20 (show 0 ≤ a by grind)
  have hm : 8000 ≤ m := by grind
  have mp : 0 < m := by grind
  have np : 0 < n := by have := mul_pos (show 0 < a by grind) mp; grind
  have ub : b ≤ 2*m := by grind
  have h := mul_le_mul_of_nonneg_right ha (show 0 ≤ m by grind)
  have p := mul_le_mul_of_nonneg_left hi (show 0 ≤ b by grind)
  have q := mul_le_mul_of_nonneg_right hi (show 0 ≤ m+1 by grind)
  have z := mul_le_mul_of_nonneg_right hm (show 0 ≤ m by grind)
  have d : 50*(b*b) ≤ 51*(s*n) := by rw [← ms]; grind
  refine ⟨by grind, by grind, ?_, ?_⟩
  · apply (mul_le_mul_iff_of_pos_right np).mp
    grind
  · apply (mul_le_mul_iff_of_pos_right (show 0 < b by grind)).mp
    have t := mul_le_mul_of_nonneg_left lo (show 0 ≤ 50*n*a by
      exact mul_nonneg (by grind) (by grind))
    rw [Semiring.mul_assoc (50*n) a m, am] at t
    grind

section Finite
variable {I J A B X Y T : Type}

-- Explicit sum of integer outer products, a witness over any extension field.
def RankCert (M : X → Y → Int) (N : Nat) : Prop :=
  ∃ l : List ((X → Int) × (Y → Int)), l.length ≤ N ∧
    ∀ x y, M x y = (l.map fun t => t.1 x * t.2 y).sum

def cross (xs : List X) (ys : List Y) := xs.flatMap fun x => ys.map fun y => (x,y)
theorem crossSize (xs : List X) (ys : List Y) :
    (cross xs ys).length = xs.length * ys.length := by
  unfold cross
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
      ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

def slots (H D : Nat) :=
  cross (List.range (2*H)) (cross (List.range (2*H))
    (cross (List.range (2*H)) (List.range D)))

theorem slotCount (H D : Nat) : (slots H D).length = 8*H^3*D := by
  simp only [slots, crossSize, List.length_range]
  grind

def combine (l : List I) (g f : I → Int) := (l.map fun i => g i * f i).sum

theorem pull (l : List I) (g f h : I → Int) (v : Int) :
    combine l g (fun i => f i * v + h i) = combine l g f * v + combine l g h := by
  unfold combine
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

-- Arbitrary left transformation (including inversion) and row/column selection.
theorem normalize (l : List I) (g : X → I → Int) (sel : X → A) (col : Y → B)
    (ts : List T) (u : T → I → A → Int) (v : T → B → Int)
    (M : I → A → B → Int)
    (expansion : ∀ i a j, M i a j = (ts.map fun t => u t i a * v t j).sum) :
    RankCert (fun x y => combine l (g x) (fun i => M i (sel x) (col y))) ts.length := by
  refine ⟨ts.map (fun t => ((fun x => combine l (g x) (fun i => u t i (sel x))),
    (fun y => v t (col y)))), by simp, ?_⟩
  intro x y
  simp only [expansion, List.map_map, Function.comp_def]
  clear expansion
  induction ts with
  | nil => simp [combine]; induction l <;> simp_all
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, pull, ih]

theorem rankBound (H D : Nat) (l : List I) (g : X → I → Int)
    (sel : X → A) (col : Y → B)
    (u : Nat × Nat × Nat × Nat → I → A → Int)
    (v : Nat × Nat × Nat × Nat → B → Int)
    (M : I → A → B → Int)
    (expansion : ∀ i a j, M i a j = ((slots H D).map fun t => u t i a * v t j).sum) :
    RankCert (fun x y => combine l (g x) (fun i => M i (sel x) (col y))) (8*H^3*D) := by
  rw [← slotCount]
  exact normalize l g sel col (slots H D) u v M expansion

def mass (l : List I) (g : I → Int) := (l.map fun i => (g i).natAbs).sum

theorem weighted (l : List I) (g f : I → Int) (M : Nat)
    (hf : ∀ i, (f i).natAbs ≤ M) : (combine l g f).natAbs ≤ mass l g * M := by
  unfold combine mass
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hf i)) ih

theorem rawEntry (H D : Nat) (l : List I) (g a b : I → Int)
    (ha : ∀ i, (a i).natAbs ≤ 2^(15*H)) (hb : ∀ i, (b i).natAbs ≤ 2^(15*H))
    (hg : mass l g ≤ 2^(2*H)*D) :
    (combine l g (fun i => a i * b i)).natAbs ≤ 2^(32*H)*D := by
  have h : ∀ i, (a i * b i).natAbs ≤ 2^(15*H)*2^(15*H) := fun i => by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ha i) (hb i)
  apply Nat.le_trans (weighted l g _ _ h)
  apply Nat.le_trans (Nat.mul_le_mul_right _ hg)
  rw [Nat.mul_right_comm, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.le_of_eq (by rw [show 2*H+(15*H+15*H)=32*H by omega])

theorem finalEntry (H D E : Nat) (l : List I) (g f : I → Int)
    (hf : ∀ i, (f i).natAbs ≤ 2^(32*H)*D) (hg : mass l g ≤ E*2^(2*H)) :
    (combine l g f).natAbs ≤ 2^(34*H)*E*D := by
  apply Nat.le_trans (weighted l g f _ hf)
  apply Nat.le_trans (Nat.mul_le_mul_right _ hg)
  rw [show 34*H = 2*H+32*H by omega, Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

def frobSq (l : List X) (f : X → Int) := (l.map fun x => (f x).natAbs ^ 2).sum

theorem frobBound (d M : Nat) (l : List X) (f : X → Int)
    (card : l.length = d^4) (hf : ∀ x, (f x).natAbs ≤ M) :
    frobSq l f ≤ (d^2*M)^2 := by
  have h : frobSq l f ≤ l.length * M^2 := by
    clear card
    unfold frobSq
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [Nat.add_comm (l.length * M^2)]
      exact Nat.add_le_add (Nat.pow_le_pow_left (hf x) 2) ih
  rw [card] at h
  rw [Nat.mul_pow, ← Nat.pow_mul]
  exact h

-- Final division by d and square-root step expressed in the ordered field.
theorem normCost (d M u v K : F) (hd : 0 < d) (hm : 0 ≤ M)
    (hu : u*u ≤ (d*d*M)*(d*d*M)) (hv : v*v ≤ (d*d*M)*(d*d*M))
    (defK : K*d = u+v) : K ≤ 2*d*M := by
  have hd' : 0 ≤ d := by grind
  have p := mul_nonneg (mul_nonneg hd' hd') hm
  have aux : ∀ x : F, x*x ≤ (d*d*M)*(d*d*M) → x ≤ d*d*M := by
    intro x h
    by_cases a : x ≤ d*d*M
    · exact a
    have xp : 0 < x := by grind
    have b := (mul_lt_mul_iff_of_pos_right xp).mpr (show d*d*M < x by grind)
    have t := mul_le_mul_of_nonneg_left (show d*d*M ≤ x by grind) p
    grind
  have a := aux u hu
  have b := aux v hv
  apply (mul_le_mul_iff_of_pos_right hd).mp
  grind
end Finite

-- One certificate applies separately to each cut, with the roles of the
-- external states exchanged. D = D_b(2H), E = D_b(H).
theorem finiteBranch {I A B X Y : Type}
    (H D E d : Nat) (l : List I) (g : X → I → Int) (sel : X → A) (col : Y → B)
    (u : Nat × Nat × Nat × Nat → I → A → Int)
    (v : Nat × Nat × Nat × Nat → B → Int)
    (M : I → A → B → Int) (entries : List (X × Y))
    (card : entries.length = d^4)
    (expansion : ∀ i a j, M i a j = ((slots H D).map fun t => u t i a * v t j).sum)
    (raw : ∀ i a j, (M i a j).natAbs ≤ 2^(32*H)*D)
    (inverse : ∀ x, mass l (g x) ≤ E*2^(2*H)) :
    let N := fun x y => combine l (g x) (fun i => M i (sel x) (col y))
    RankCert N (8*H^3*D) ∧
    frobSq entries (fun xy => N xy.1 xy.2) ≤ (d^2*(2^(34*H)*E*D))^2 := by
  exact ⟨rankBound H D l g sel col u v M expansion,
    frobBound d _ entries _ card (fun xy =>
      finalEntry H D E l (g xy.1) _ (fun i => raw i (sel xy.1) (col xy.2)) (inverse xy.1))⟩

-- Composition, after analytic inputs have been supplied.
theorem uniform (s x y w u p n c r H b k : F)
    (hn : 0 ≤ n) (hs : 16 ≤ s) (hx : 0 ≤ x) (defx : x*n = b*b)
    (hy : 10*y ≤ 1) (err : 40*w ≤ 15*x + 156*s + 40*y)
    (entropy : 100*u ≤ 100*c*n + 1633*(s+x) + 485*w)
    (overhead : p ≤ 4*s) (rank : r ≤ p+u)
    (hb : 0 ≤ b) (height : H*b ≤ n*n) (hk : k ≤ 45*H) :
    r*n ≤ c*n*n + 50*(s*n+b*b) ∧ k*b ≤ 50*n*n := by
  have t := (widthBudget s x y w u p n c r hn hs hx hy err entropy overhead rank).2
  rw [defx] at t
  exact ⟨t, costBudget H b n k hb height hk⟩

-- Safety margins using ln 2 in [0.6931,0.6932], A in [0.8224,0.8225]
-- and sqrt 2 <= 1.4143. These intervals themselves are analytic inputs.
theorem margins :
    8*14143*100 ≤ 1633*6931 ∧
    2*14143*8225*100 ≤ 485*6931^2 ∧
    2*8225*100 ≤ 238*6931 ∧
    24*6932*100^2 ≤ 451^2*8224 ∧
    24*6932^3*10^2 ≤ 39^2*8224^3 ∧
    6932^2*1000 ≤ 585*8224*10000 ∧
    4*10000+3*8225 ≤ 10*6931 := by decide

-- Chebyshev-window loss. z=b*lambda, v=lambda*Delta, t0=ln d.
theorem stateBudget (s x z v loss t0 L : F) (hs : 16 ≤ s) (hx : 0 ≤ x)
    (hz : 100*z ≤ 238*x) (hv : 100*v ≤ 451*s)
    (hl : 16*loss ≤ 7*z + 16*v + 16)
    (estimate : t0 + 8*(s+x) ≤ L + loss) :
    loss ≤ 6*(s+x) ∧ t0+2*s ≤ L := by grind

-- The first two threshold conditions, in denominator-free form.
theorem threshold (s n e : F) (ns : 0 ≤ s) (ne : 0 ≤ e) (sq : s*s=n)
    (hn : 256 ≤ n) (he : 10000 ≤ e*e*n) : 16 ≤ s ∧ 100 ≤ e*s := by
  have aux : ∀ x z : F, 0 ≤ x → 0 < z → z*z ≤ x*x → z ≤ x := by
    intro x z hx hz h
    by_cases a : z ≤ x
    · exact a
    have lt : x < z := by grind
    have t := (mul_lt_mul_iff_of_pos_right hz).mpr lt
    have r := mul_le_mul_of_nonneg_left (show x ≤ z by grind) hx
    grind
  constructor
  · exact aux s 16 ns (by grind) (by grind)
  · apply aux (e*s) 100 (mul_nonneg ne ns) (by grind)
    rw [show e*s*(e*s) = e*e*n by rw [← sq]; grind]
    grind

theorem fieldBound (H count weight value : Nat)
    (hc : count ≤ 2^(8*H)*2^(2*H)) (hw : weight ≤ 2^(5*H))
    (hv : value ≤ count*weight) : value ≤ 2^(15*H) := by
  apply Nat.le_trans hv
  apply Nat.le_trans (Nat.mul_le_mul hc hw)
  rw [← Nat.pow_add, ← Nat.pow_add, show 8*H+2*H+5*H=15*H by omega]
  exact Nat.le_refl _

end Crossing

#print axioms Crossing.choose
#print axioms Crossing.fixed
#print axioms Crossing.widthBudget
#print axioms Crossing.cutoff
#print axioms Crossing.costBudget
#print axioms Crossing.near
#print axioms Crossing.crossSize
#print axioms Crossing.slotCount
#print axioms Crossing.pull
#print axioms Crossing.normalize
#print axioms Crossing.rankBound
#print axioms Crossing.weighted
#print axioms Crossing.rawEntry
#print axioms Crossing.finalEntry
#print axioms Crossing.frobBound
#print axioms Crossing.normCost
#print axioms Crossing.finiteBranch
#print axioms Crossing.uniform
#print axioms Crossing.margins
#print axioms Crossing.stateBudget
#print axioms Crossing.threshold
#print axioms Crossing.fieldBound
