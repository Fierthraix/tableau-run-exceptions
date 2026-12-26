/-!
# Rectangular tableaux with a prescribed number of exceptional runs

A row word records the row of each successive label. A run is maximal.
For any positive d, a run is exceptional if its length is not divisible by d.
The main theorem bounded_exception_formula computes the count at arbitrary
k, n and b using a finite sum of products of alternating multinomials.

The initial definitions use arbitrary integer shapes. The theorem specializes
to weak chamber walks from the origin to a rectangle. The encoding preserves
the entire row word. Only the fixed-parameter consequences about generating
functions use external mathematics, as explained in Proof.md.

The library uses only Lean's implicit Init.
-/
set_option maxHeartbeats 1500000

/-! ## Reflection by adjacent coordinate exchanges -/

namespace RunShift

abbrev Shape (k : Nat) := Fin k → Int

variable {k : Nat}

def step (x : Shape k) (i : Fin k) : Shape k :=
  fun j => if j=i then x j + 1 else x j

def Strict (x : Shape k) : Prop := ∀ i j : Fin k, i < j → x j < x i

def Walk : Shape k → List (Fin k) → Shape k → Prop
  | x, [], y => Strict x ∧ x=y
  | x, i::w, y => Strict x ∧ Walk (step x i) w y

/-- Exchange the coordinates i and j. -/
def exchange (i j r : Fin k) := if r = i then j else if r = j then i else r

theorem involutive (i j r : Fin k) : exchange i j (exchange i j r) = r := by
  unfold exchange
  split <;> split <;> simp_all <;> grind

theorem step_exchange (x : Shape k) (i j r : Fin k) :
    step (x ∘ exchange i j) (exchange i j r) = (step x r) ∘ exchange i j := by
  funext b
  have iff' : exchange i j b = r ↔ b = exchange i j r := by
    constructor
    · intro h
      rw [← h,involutive]
    · intro h
      rw [h,involutive]
  simp [step,iff']

inductive Adj {A : Type} : List A → List A → Prop where
  | front (x y : A) (l : List A) : Adj (x::y::l) (y::x::l)
  | later (x : A) {l m : List A} (h : Adj l m) : Adj (x::l) (x::m)

theorem adjacent {A : Type} (f : Fin k → A) (i j : Fin k) (hn : j.val = i.val+1) :
    Adj (List.ofFn f) (List.ofFn (f ∘ exchange i j)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      cases k with
      | zero => omega
      | succ k =>
        have hj : j = (0 : Fin (k+1)).succ := Fin.ext hn
        subst j
        rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ]
        simp only [Function.comp_apply,exchange,ite_true,Fin.succ_ne_zero,
          Fin.succ_inj,ite_false]
        exact Adj.front _ _ _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd hn (Nat.zero_ne_add_one _)
      | succ j =>
        rw [List.ofFn_succ,List.ofFn_succ]
        have h0 : exchange i.succ j.succ 0 = 0 := by
          simp [exchange,Ne.symm (Fin.succ_ne_zero i),Ne.symm (Fin.succ_ne_zero j)]
        rw [Function.comp_apply,h0]
        apply Adj.later
        have h1 : (fun r : Fin k => (f ∘ exchange i.succ j.succ) r.succ) =
            (fun r : Fin k => f r.succ) ∘ exchange i j := by
          funext r
          by_cases h : r=i <;> by_cases g : r=j <;> simp [exchange,h,g] <;> split <;> rfl
        rw [h1]
        exact ih _ i j (Nat.succ.inj hn)

theorem adj_perm {A : Type} {l m : List A} (h : Adj l m) : l.Perm m := by
  induction h with
  | front x y l => exact List.Perm.swap y x l
  | later x _ ih => exact List.Perm.cons x ih

def total : List Int → Int
  | [] => 0
  | a::s => a + total s

theorem adj_total {l m : List Int} (h : Adj l m) : total l = total m := by
  induction h with
  | front x y l => simp [total];omega
  | later x _ ih => simp [total,ih]

def sumFin (f : Fin k → Int) := total (List.ofFn f)

theorem exchange_sum (f : Fin k → Int) (i j : Fin k) (hn : j.val = i.val+1) :
    sumFin f = sumFin (f ∘ exchange i j) := adj_total (adjacent f i j hn)

theorem neg_sum (f : Fin k → Int) : sumFin (fun i => -f i) = -sumFin f := by
  unfold sumFin
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,total,total,ih (fun r => f r.succ)]
    omega

theorem zero_sum (k : Nat) : sumFin (fun _ : Fin k => 0) = 0 := by
  unfold sumFin
  induction k with
  | zero => simp [total]
  | succ k ih => rw [List.ofFn_succ,total,ih,Int.zero_add]

/-- Comparison sign, zero for equal entries. -/
def sgn (a b : Int) : Int := if a > b then 1 else if a < b then -1 else 0

def against (x : Int) : List Int → Int
  | [] => 1
  | b::l => sgn x b * against x l

/-- Product of comparison signs of all pairs in their listed order. -/
def orientation : List Int → Int
  | [] => 1
  | x::l => against x l * orientation l

theorem sgn_flip (x y : Int) : sgn y x = -sgn x y := by
  unfold sgn
  split <;> split <;> omega

theorem adj_against (a : Int) {l m : List Int} (h : Adj l m) :
    against a m = against a l := by
  induction h with
  | front x y l => simp [against];grind
  | later x _ ih => simp [against,ih]

theorem adj_orientation {l m : List Int} (h : Adj l m) :
    orientation m = -orientation l := by
  induction h with
  | front x y l =>
    simp only [orientation,against,sgn_flip x y]
    grind
  | later x h ih => rw [orientation,orientation,adj_against x h,ih,Int.mul_neg]

theorem sorted_against {x : Int} {l : List Int} (h : ∀ y ∈ l, x > y) :
    against x l = 1 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨h1,h2⟩ := List.forall_mem_cons.mp h
    simp [against,sgn,h1,ih h2]

theorem sorted_orientation {l : List Int} (h : List.Pairwise (· > ·) l) :
    orientation l = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    simp [orientation,sorted_against h1,ih h2]

theorem sorted_unique {l m : List Int} (p : l.Perm m)
    (h : List.Pairwise (· > ·) l) (g : List.Pairwise (· > ·) m) : l = m := by
  induction l generalizing m with
  | nil =>
    have h0 := p.length_eq
    simp at h0
    exact (List.eq_nil_of_length_eq_zero h0.symm).symm
  | cons x l ih =>
    cases m with
    | nil => have := p.length_eq; simp at this
    | cons y m =>
      obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
      obtain ⟨g1,g2⟩ := List.pairwise_cons.mp g
      have he : x=y := by
        have hxy : x ∈ y::m := p.mem_iff.mp (by simp)
        have hyx : y ∈ x::l := p.mem_iff.mpr (by simp)
        by_cases e : x=y
        · exact e
        · have := h1 y ((List.mem_cons.mp hyx).resolve_left (Ne.symm e))
          have := g1 x ((List.mem_cons.mp hxy).resolve_left e)
          omega
      subst y
      rw [ih (List.Perm.cons_inv p) h2 g2]

theorem strict_list {x : Shape k} (h : Strict x) : List.Pairwise (· > ·) (List.ofFn x) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact h _ _ hlt

theorem ofFn_ext {x y : Shape k} (h : List.ofFn x = List.ofFn y) : x = y := by
  funext i
  have hx : i.val < (List.ofFn x).length := by simp
  have hy : i.val < (List.ofFn y).length := by simp
  have e : (List.ofFn x)[i.val] = (List.ofFn y)[i.val] := by simp only [h]
  rw [List.getElem_ofFn,List.getElem_ofFn] at e
  exact e

open Classical

/-- Signed indicator of the permutations of the target. -/
noncomputable def weight (x y : Shape k) : Int :=
  if (List.ofFn x).Perm (List.ofFn y) then orientation (List.ofFn x) else 0

theorem weight_flip (x y : Shape k) (i j : Fin k) (hn : j.val = i.val+1) :
    weight (x ∘ exchange i j) y = -weight x y := by
  have h := adjacent x i j hn
  have p := adj_perm h
  have he : (List.ofFn (x ∘ exchange i j)).Perm (List.ofFn y) ↔
      (List.ofFn x).Perm (List.ofFn y) := ⟨p.trans,p.symm.trans⟩
  unfold weight
  simp only [he,adj_orientation h]
  split <;> simp

theorem weight_strict {x y : Shape k} (hx : Strict x) (hy : Strict y) :
    weight x y = if x=y then 1 else 0 := by
  have he : (List.ofFn x).Perm (List.ofFn y) ↔ x=y := by
    constructor
    · intro hp
      exact ofFn_ext (sorted_unique hp (strict_list hx) (strict_list hy))
    · intro h
      subst y
      exact List.Perm.refl _
  simp [weight,he,sorted_orientation (strict_list hx)]

/-- Sum a function over all words of length n in the k-letter alphabet. -/
def wordSum {k : Nat} : Nat → (List (Fin k) → Int) → Int
  | 0, f => f []
  | n+1, f => sumFin (fun i => wordSum n (fun w => f (i::w)))

theorem wordSum_zero (k n : Nat) :
    wordSum n (fun _ : List (Fin k) => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordSum,ih,zero_sum]

/-- Endpoint, whether or not chamber walls were crossed. -/
def finish : Shape k → List (Fin k) → Shape k
  | x,[] => x
  | x,i::w => finish (step x i) w

noncomputable def signed (x y : Shape k) (n : Nat) :=
  wordSum n (fun w => weight (finish x w) y)

theorem signed_succ (x y : Shape k) (n : Nat) :
    signed x y (n+1) = sumFin (fun i => signed (step x i) y n) := by
  simp only [signed,wordSum,finish]

theorem signed_flip (x y : Shape k) (n : Nat) (i j : Fin k) (hn : j.val = i.val+1) :
    signed (x ∘ exchange i j) y n = -signed x y n := by
  induction n generalizing x with
  | zero => exact weight_flip x y i j hn
  | succ n ih =>
    rw [signed_succ,signed_succ,exchange_sum _ i j hn,← neg_sum]
    apply congrArg sumFin
    funext r
    simp only [Function.comp_apply,step_exchange,ih]

theorem wall_zero (x y : Shape k) (n : Nat) (i j : Fin k)
    (hn : j.val = i.val+1) (he : x i = x j) : signed x y n = 0 := by
  have eq : x ∘ exchange i j = x := by
    funext r
    simp only [Function.comp_apply,exchange]
    split
    · next hr => subst r;exact he.symm
    · split
      · next hr => subst r;exact he
      · rfl
  have h := signed_flip x y n i j hn
  rw [eq] at h
  omega

/-- One step out of the strict chamber lands on a wall. -/
theorem exits {x : Shape k} (hx : Strict x) (r : Fin k) (h : ¬ Strict (step x r)) :
    ∃ i j : Fin k, j.val = i.val+1 ∧ (step x r) i = (step x r) j := by
  apply Classical.byContradiction
  intro bad
  apply h
  intro i j hij
  have old := hx i j hij
  by_cases hj : j = r
  · subst r
    have hi : i ≠ j := by omega
    by_cases hn : j.val = i.val+1
    · have hne : step x j i ≠ step x j j := fun e => bad ⟨i,j,hn,e⟩
      simp [step,hi] at hne ⊢
      omega
    · let t : Fin k := ⟨i.val+1,by omega⟩
      have hit : i < t := by change i.val < i.val+1;omega
      have htj : t < j := by change i.val+1 < j.val;omega
      have h1 := hx i t hit
      have h2 := hx t j htj
      simp [step,hi]
      omega
  · simp [step,hj]
    split <;> omega

noncomputable def count (x y : Shape k) (n : Nat) :=
  wordSum n (fun w => if Walk x w y then 1 else 0)

theorem count_succ {x : Shape k} (hx : Strict x) (y : Shape k) (n : Nat) :
    count x y (n+1) = sumFin (fun i => count (step x i) y n) := by
  simp only [count,wordSum,Walk,hx,true_and]

theorem count_outside {x : Shape k} (hx : ¬ Strict x) (y : Shape k) (n : Nat) :
    count x y n = 0 := by
  have e : (fun w => if Walk x w y then (1:Int) else 0) = fun _ => 0 := by
    funext w
    cases w <;> simp [Walk,hx]
  rw [count,e,wordSum_zero]

/-- Type A reflection principle for arbitrary k and integer start/end shapes.
The left side counts words staying strict at every prefix. The right side
uses every word and weights its endpoint by the sign of the target
permutation, with weight zero outside the permutation orbit. -/
theorem reflection {x y : Shape k} (hx : Strict x) (hy : Strict y) (n : Nat) :
    count x y n = signed x y n := by
  induction n generalizing x with
  | zero => simp only [count,signed,wordSum,finish,Walk,hx,true_and,weight_strict hx hy]
  | succ n ih =>
    rw [count_succ hx,signed_succ]
    apply congrArg sumFin
    funext r
    by_cases g : Strict (step x r)
    · exact ih g
    · obtain ⟨i,j,hn,he⟩ := exits hx r g
      rw [count_outside g,wall_zero _ _ _ i j hn he]

end RunShift

/-! ## Permuted endpoints and multinomial weights -/

namespace RunShift

variable {k : Nat}

theorem against_unit (a : Int) {l : List Int} (h : a ∉ l) :
    against a l = 1 ∨ against a l = -1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons b l ih =>
    have hne : a ≠ b := fun e => h (List.mem_cons.mpr (Or.inl e))
    have hl : a ∉ l := fun he => h (List.mem_cons.mpr (Or.inr he))
    have hs : sgn a b = 1 ∨ sgn a b = -1 := by
      unfold sgn
      split <;> simp <;> omega
    rcases hs with h1|h1 <;> rcases ih hl with h2|h2 <;>
      simp [against,h1,h2]

theorem orientation_unit {l : List Int} (h : l.Nodup) :
    orientation l = 1 ∨ orientation l = -1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    obtain ⟨hne,hl⟩ := List.nodup_cons.mp h
    rcases against_unit a hne with h1|h1 <;> rcases ih hl with h2|h2 <;>
      simp [orientation,h1,h2]

theorem signed_unit {x y : Shape k} (hy : Strict y)
    (hp : (List.ofFn x).Perm (List.ofFn y)) :
    weight x y = 1 ∨ weight x y = -1 := by
  have hn : (List.ofFn y).Nodup := List.Pairwise.imp (fun h => by omega) (strict_list hy)
  unfold weight
  rw [if_pos hp]
  exact orientation_unit (hp.symm.nodup hn)

theorem finish_count (x : Shape k) (w : List (Fin k)) (i : Fin k) :
    finish x w i = x i + (w.count i : Int) := by
  induction w generalizing x with
  | nil => simp [finish]
  | cons j w ih =>
    by_cases h : i=j
    · subst j;rw [finish,ih, List.count_cons_self]; simp [step];omega
    · rw [finish,ih,List.count_cons_of_ne (Ne.symm h)]
      simp [step,h]

def delta (x z : Shape k) : Shape k := fun i => z i-x i

theorem finish_iff (x z : Shape k) (w : List (Fin k)) :
    finish x w = z ↔ ∀ i, (w.count i : Int) = delta x z i := by
  constructor
  · intro h i
    rw [←h,delta,finish_count]
    omega
  · intro h
    funext i
    rw [finish_count,h,delta]
    omega

theorem sumFin_succ (f : Shape (k+1)) :
    sumFin f = f 0 + sumFin (fun i : Fin k => f i.succ) := by
  rw [sumFin,List.ofFn_succ,total];rfl

theorem sumFin_add (f g : Shape k) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction k with
  | zero => simp [sumFin,total]
  | succ k ih =>
    rw [sumFin_succ,sumFin_succ f,sumFin_succ g,ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem sumFin_mul (f : Shape k) (c : Int) :
    sumFin (fun i => f i*c) = sumFin f*c := by
  induction k with
  | zero => simp [sumFin,total]
  | succ k ih =>
    rw [sumFin_succ,sumFin_succ f,ih (fun i => f i.succ),Int.add_mul]

theorem sumFin_single (j : Fin k) : sumFin (fun i => if i=j then 1 else 0) = 1 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [sumFin_succ]
    cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero,zero_sum]
    | succ j => simp [Ne.symm (Fin.succ_ne_zero j),ih]

theorem sumFin_nonneg (f : Shape k) (hf : ∀ i, 0 ≤ f i) : 0 ≤ sumFin f := by
  induction k with
  | zero => simp [sumFin,total]
  | succ k ih =>
    rw [sumFin_succ]
    exact Int.add_nonneg (hf _) (ih _ (fun i => hf i.succ))

theorem sumFin_zero (f : Shape k) (hf : ∀ i, 0 ≤ f i) (h : sumFin f = 0) :
    ∀ i, f i = 0 := by
  induction k with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    rw [sumFin_succ] at h
    have hh := sumFin_nonneg (fun i : Fin k => f i.succ) (fun i => hf i.succ)
    have ht := hf 0
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ i => exact ih _ (fun r => hf r.succ) (by omega) i

def fac : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Int) * fac n

def factors : List Int → Int
  | [] => 1
  | a::l => fac a.toNat * factors l

def denominator (d : Shape k) := factors (List.ofFn d)

theorem denom_succ (d : Shape (k+1)) :
    denominator d = fac (d 0).toNat * denominator (fun i : Fin k => d i.succ) := by
  rw [denominator,List.ofFn_succ,factors];rfl

theorem denom_zero (k : Nat) : denominator (fun _ : Fin k => 0) = 1 := by
  induction k with
  | zero => simp [denominator,factors]
  | succ k ih => rw [denom_succ,ih];rfl

theorem denom_step (d e : Shape k) (j : Fin k) (hj : 0 < d j)
    (he : ∀ i, d i = e i + if i=j then 1 else 0) :
    denominator d = d j * denominator e := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [denom_succ,denom_succ]
    cases j using Fin.cases with
    | zero =>
      have eq : (fun i : Fin k => d i.succ) = fun i : Fin k => e i.succ := by
        funext i
        simpa [Fin.succ_ne_zero] using he i.succ
      have h0 : d 0 = e 0 + 1 := by simpa using he 0
      rw [eq,show (d 0).toNat=(e 0).toNat+1 by omega,fac,
          show ((e 0).toNat:Int)+1 = d 0 by omega,Int.mul_assoc]
    | succ j =>
      have h0 : d 0 = e 0 := by simpa [Ne.symm (Fin.succ_ne_zero j)] using he 0
      have ht := ih (fun i => d i.succ) (fun i => e i.succ) j hj
        (fun i => by simpa using he i.succ)
      rw [ht,h0,Int.mul_left_comm]

theorem delta_step (x z : Shape k) (j : Fin k) :
    ∀ i, delta x z i = delta (step x j) z i + if i=j then 1 else 0 := by
  intro i
  unfold delta step
  split <;> omega

theorem delta_sum (x z : Shape k) (j : Fin k) :
    sumFin (delta x z) = sumFin (delta (step x j) z) + 1 := by
  have he := funext (delta_step x z j)
  rw [he,sumFin_add,sumFin_single]

open Classical

noncomputable def unrestricted (x z : Shape k) (n : Nat) :=
  wordSum n (fun w => if finish x w = z then 1 else 0)

theorem unrestricted_succ (x z : Shape k) (n : Nat) :
    unrestricted x z (n+1) = sumFin (fun i => unrestricted (step x i) z n) := by
  simp only [unrestricted,wordSum,finish]

theorem unreachable (x z : Shape k) (j : Fin k) (hj : delta x z j < 0) (n : Nat) :
    unrestricted x z n = 0 := by
  have h : (fun w => if finish x w = z then (1:Int) else 0) = fun _ => 0 := by
    funext w
    have hn : finish x w ≠ z := by
      intro e
      have := (finish_iff x z w).mp e j
      omega
    simp [hn]
  rw [unrestricted,h,wordSum_zero]

theorem count_sum (x : Shape k) (w : List (Fin k)) :
    sumFin (delta x (finish x w)) = (w.length : Int) := by
  induction w generalizing x with
  | nil =>
    have e : delta x x = fun _ => 0 := by funext i;simp [delta]
    simp [finish,e,zero_sum]
  | cons i w ih =>
    rw [finish,delta_sum x _ i,ih,List.length_cons,Int.natCast_succ]

theorem wrong_length (x z : Shape k) (n : Nat) (hn : sumFin (delta x z) ≠ (n:Int)) :
    unrestricted x z n = 0 := by
  induction n generalizing x with
  | zero =>
    have h : x ≠ z := by
      intro e;subst z
      exact hn (count_sum x [])
    simp [unrestricted,wordSum,finish,h]
  | succ n ih =>
    rw [unrestricted_succ]
    have e : (fun i => unrestricted (step x i) z n) = fun _ => 0 := by
      funext i
      apply ih
      rw [delta_sum x z i] at hn
      omega
    rw [e,zero_sum]

/-- Division-free multinomial formula for fixed endpoints. -/
theorem multinomial_identity (x z : Shape k) (n : Nat)
    (h : ∀ i, 0 ≤ delta x z i) (hn : sumFin (delta x z) = (n:Int)) :
    unrestricted x z n * denominator (delta x z) = fac n := by
  induction n generalizing x with
  | zero =>
    have hz := sumFin_zero _ h hn
    have he : x = z := by
      funext i
      specialize hz i
      unfold delta at hz
      omega
    rw [funext hz,denom_zero,he]
    simp [unrestricted,wordSum,finish,fac]
  | succ n ih =>
    have local_eq (i : Fin k) :
        unrestricted (step x i) z n * denominator (delta x z) =
        delta x z i * fac n := by
      have hi := h i
      have hd := delta_step x z i
      by_cases hp : 0 < delta x z i
      · have h1 : ∀ j, 0 ≤ delta (step x i) z j := by
          intro j
          have h2 := hd j
          have h3 := h j
          by_cases e : j=i
          · subst j; simp at h2;omega
          · simp [e] at h2;omega
        have h2 := delta_sum x z i
        rw [denom_step _ _ i hp hd,Int.mul_left_comm,ih _ h1 (by omega)]
      · have e : delta x z i = 0 := by omega
        have e' := hd i
        simp only [ite_true] at e'
        rw [unreachable _ _ i (by omega),e,Int.zero_mul,Int.zero_mul]
    rw [unrestricted_succ,← sumFin_mul,funext local_eq,sumFin_mul,hn,fac,Int.natCast_succ]

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => exact Int.zero_lt_one
  | succ n ih => rw [fac]; exact Int.mul_pos (by omega) ih

theorem denom_pos (d : Shape k) : 0 < denominator d := by
  induction k with
  | zero => simp [denominator,factors]
  | succ k ih =>
    rw [denom_succ]
    exact Int.mul_pos (fac_pos _) (ih _)

/-- Zero for impossible differences. Otherwise n! divided by the product of
the factorials of the required multiplicities. -/
noncomputable def multinomial (d : Shape k) (n : Nat) : Int :=
  if (∀ i, 0 ≤ d i) ∧ sumFin d = (n:Int) then fac n / denominator d else 0

theorem unrestricted_formula (x z : Shape k) (n : Nat) :
    unrestricted x z n = multinomial (delta x z) n := by
  unfold multinomial
  split
  · next h =>
    exact (Int.ediv_eq_of_eq_mul_left (Int.ne_of_gt (denom_pos _))
      (multinomial_identity x z n h.1 h.2).symm).symm
  · next h =>
    by_cases he : sumFin (delta x z) = (n:Int)
    · have bad : ∃ i, delta x z i < 0 := by
        apply Classical.byContradiction
        intro g
        exact h ⟨fun i => Int.le_of_not_gt (fun e => g ⟨i,e⟩),he⟩
      obtain ⟨i,hi⟩ := bad
      exact unreachable x z i hi n
    · exact wrong_length x z n he

def prepend (a : Int) (x : Shape k) : Shape (k+1) := Fin.cases a x

def arrange : (k : Nat) → List Int → List (Shape k)
  | 0, l => if l=[] then [fun _ => 0] else []
  | k+1, l => l.flatMap (fun a => (arrange k (l.erase a)).map (prepend a))

theorem in_arrange (x : Shape k) (l : List Int) :
    x ∈ arrange k l ↔ (List.ofFn x).Perm l := by
  induction k generalizing l with
  | zero =>
    have hx : x = fun _ => 0 := by funext i;exact Fin.elim0 i
    rw [hx,arrange,List.ofFn_zero]
    by_cases h : l=[]
    · subst l; simp
    · rw [if_neg h]
      exact ⟨fun he => absurd he List.not_mem_nil,
        fun hp => absurd hp.nil_eq.symm h⟩
  | succ k ih =>
    rw [arrange,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hm⟩
      obtain ⟨b,hb,hx⟩ := List.mem_map.mp hm
      subst x
      rw [List.ofFn_succ,List.cons_perm_iff_perm_erase]
      exact ⟨ha,(ih _ _).mp hb⟩
    · rw [List.ofFn_succ,List.cons_perm_iff_perm_erase]
      rintro ⟨ha,hb⟩
      refine ⟨_,ha,List.mem_map.mpr ⟨_,(ih _ _).mpr hb,?_⟩⟩
      funext i
      cases i using Fin.cases <;> rfl

noncomputable def distinct {A : Type} : List A → List A
  | [] => []
  | a::l => if a ∈ l then distinct l else a :: distinct l

theorem mem_distinct {A : Type} (a : A) (l : List A) :
    a ∈ distinct l ↔ a ∈ l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [distinct]
    split
    · rw [ih,List.mem_cons];grind
    · rw [List.mem_cons,List.mem_cons,ih]

theorem nodup_distinct {A : Type} (l : List A) : (distinct l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    rw [distinct]
    split
    · exact ih
    · rw [List.nodup_cons,mem_distinct];exact ⟨by assumption,ih⟩

noncomputable def orbit (y : Shape k) := distinct (arrange k (List.ofFn y))

theorem mem_orbit (x y : Shape k) : x ∈ orbit y ↔ (List.ofFn x).Perm (List.ofFn y) := by
  rw [orbit,mem_distinct,in_arrange]

theorem word_add (f g : List (Fin k) → Int) (n : Nat) :
    wordSum n (fun w => f w + g w) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum]
    rw [←sumFin_add]
    apply congrArg sumFin
    funext i
    exact ih (fun w => f (i::w)) (fun w => g (i::w))

theorem word_mul (f : List (Fin k) → Int) (a : Int) (n : Nat) :
    wordSum n (fun w => f w * a) = wordSum n f * a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum]
    rw [←sumFin_mul]
    apply congrArg sumFin
    funext i
    exact ih (fun w => f (i::w))

theorem word_total {A : Type} (l : List A) (f : A → List (Fin k) → Int) (n : Nat) :
    wordSum n (fun w => total (l.map (fun z => f z w))) =
      total (l.map (fun z => wordSum n (f z))) := by
  induction l with
  | nil => simp [total,wordSum_zero]
  | cons a l ih =>
    simp only [List.map_cons,total]
    rw [word_add (f a) (fun w => total (l.map (fun z => f z w))),ih]

theorem sum_point {A : Type} (l : List A) (h : l.Nodup) (x : A) (f : A → Int) :
    total (l.map (fun z => (if x=z then (1:Int) else 0)*f z)) =
    if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    obtain ⟨hne,hd⟩ := List.nodup_cons.mp h
    rw [List.map_cons,total,ih hd]
    by_cases e : x=a
    · subst x; simp [hne]
    · simp [e]

theorem expand_weight (x y : Shape k) :
    weight x y =
      total ((orbit y).map (fun z => (if x=z then (1:Int) else 0)*orientation (List.ofFn z))) := by
  rw [sum_point (orbit y) (nodup_distinct (arrange k (List.ofFn y))) x (fun z => orientation (List.ofFn z))]
  simp only [mem_orbit,weight]

/-- Finite alternating multinomial formula, valid also for impossible
endpoints and the empty alphabet. The sum uses one term per target
permutation and does not enumerate words or intermediate shapes. -/
theorem alternating_multinomial {x y : Shape k} (hx : Strict x) (hy : Strict y) (n : Nat) :
    count x y n = total ((orbit y).map (fun z =>
      multinomial (delta x z) n * orientation (List.ofFn z))) := by
  rw [reflection hx hy,signed]
  simp only [expand_weight]
  rw [word_total (orbit y) (fun z w =>
    (if finish x w=z then (1:Int) else 0)*orientation (List.ofFn z))]
  apply congrArg total
  apply congrArg (fun f : Shape k → Int => (orbit y).map f)
  funext z
  rw [word_mul (fun w => if finish x w=z then (1:Int) else 0),←unrestricted_formula]
  rfl

end RunShift

/-! ## Maximal runs and the canonical cut decomposition -/

namespace RunShift

abbrev Run (k : Nat) := Fin k × Nat

variable {k : Nat}

def Clean : List (Run k) → Prop
  | [] => True
  | a::as => 0<a.2 ∧ (∀ b ∈ as.head?, a.1≠b.1) ∧ Clean as

def expand : List (Run k) → List (Fin k)
  | [] => []
  | a::as => List.replicate a.2 a.1 ++ expand as

def bad (d : Nat) (rs : List (Run k)) : Nat :=
  (rs.filter (fun a => a.2 % d != 0)).length

end RunShift
namespace RunShift

abbrev Chunk (k : Nat) := List (Fin k) × List (Run k × List (Fin k))

variable {k : Nat}

def blocks (d : Nat) (w : List (Fin k)) : List (Run k) := w.map fun c => (c,d)

def atoms (d : Nat) (x : Chunk k) : List (Run k) :=
  blocks d x.1 ++ x.2.flatMap (fun p => p.1 :: blocks d p.2)

def Joined (d : Nat) : List (Run k) → Prop
  | [] => True
  | a::as => (∀ b ∈ as.head?, a.1=b.1 → a.2=d ∧ b.2=d) ∧ Joined d as

def Valid (d : Nat) (x : Chunk k) : Prop :=
  (∀ p ∈ x.2, p.1.2 % d ≠ 0) ∧ Joined d (atoms d x)

private def pushLetter (c : Fin k) : List (Run k) → List (Run k)
  | [] => [(c,1)]
  | a::as => if c=a.1 then (c,a.2+1)::as else (c,1)::a::as

def parse : List (Fin k) → List (Run k)
  | [] => []
  | c::cs => pushLetter c (parse cs)

private theorem pushLetter_clean (c : Fin k) (rs : List (Run k)) (h : Clean rs) :
    Clean (pushLetter c rs) := by
  cases rs with
  | nil => simp [pushLetter, Clean]
  | cons a as =>
    rw [pushLetter]
    split
    next e => simp only [Clean] at h; exact ⟨by simp, e.symm ▸ h.2.1, h.2.2⟩
    next e => exact ⟨by simp, by simpa using e, h⟩

theorem parse_clean (w : List (Fin k)) : Clean (parse w) := by
  induction w with
  | nil => trivial
  | cons c cs ih => exact pushLetter_clean c _ ih

private theorem expand_pushLetter (c : Fin k) (rs : List (Run k)) :
    expand (pushLetter c rs) = c::expand rs := by
  cases rs with
  | nil => rfl
  | cons a as =>
    rw [pushLetter]
    split
    next e => simp [expand, e, List.replicate_succ]
    next => rfl

theorem expand_parse (w : List (Fin k)) : expand (parse w) = w := by
  induction w with
  | nil => rfl
  | cons c cs ih => rw [parse, expand_pushLetter, ih]

private theorem parse_prefix (c : Fin k) (n : Nat) (hn : 0<n) (w : List (Fin k)) :
    parse (List.replicate n c ++ w) =
      match parse w with
      | [] => [(c,n)]
      | a::as => if c=a.1 then (c,a.2+n)::as else (c,n)::a::as := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero =>
      rw [List.replicate_succ, List.cons_append, parse, List.replicate_zero, List.nil_append]
      cases parse w <;> rfl
    | succ n ih =>
      rw [List.replicate_succ, List.cons_append, parse, ih]
      cases parse w with
      | nil => simp [pushLetter]
      | cons a as => by_cases h : c=a.1 <;> simp [h, pushLetter, Nat.add_assoc]

theorem parse_expand (rs : List (Run k)) (h : Clean rs) : parse (expand rs) = rs := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    rw [Clean] at h
    rw [expand, parse_prefix _ _ h.1, ih h.2.2]
    cases as with
    | nil => rfl
    | cons b bs => simp [h.2.1 b (by simp)]

theorem unique_clean (w : List (Fin k)) (rs : List (Run k)) :
    Clean rs ∧ expand rs=w ↔ rs=parse w := by
  constructor
  · rintro ⟨h,rfl⟩
    exact (parse_expand rs h).symm
  · rintro rfl
    exact ⟨parse_clean w,expand_parse w⟩

/-- Each atom has either the block length or a nonzero remainder. -/
private def Atomic (d : Nat) (xs : List (Run k)) : Prop :=
  ∀ a ∈ xs, a.2=d ∨ a.2 % d ≠ 0

private def groupStep (d : Nat) (a : Run k) (x : Chunk k) : Chunk k :=
  if a.2=d then (a.1::x.1,x.2) else ([],(a,x.1)::x.2)

private def groupAtoms (d : Nat) : List (Run k) → Chunk k
  | [] => ([],[])
  | a::as => groupStep d a (groupAtoms d as)

private theorem atoms_groupStep (d : Nat) (a : Run k) (x : Chunk k) :
    atoms d (groupStep d a x) = a::atoms d x := by
  unfold groupStep
  split
  next h => simp [atoms, blocks, ← h]
  next => simp [atoms, blocks]

private theorem atoms_group (d : Nat) (xs : List (Run k)) :
    atoms d (groupAtoms d xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [groupAtoms, atoms_groupStep, ih]

private theorem groupBlocks (d : Nat) (cs : List (Fin k)) (ys : List (Run k)) :
    groupAtoms d (blocks d cs ++ ys) = (cs ++ (groupAtoms d ys).1, (groupAtoms d ys).2) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [show blocks d (c::cs) = (c,d)::blocks d cs from rfl,
      List.cons_append, groupAtoms, ih]
    simp [groupStep]

private theorem group_atoms (d : Nat) (x : Chunk k) (hx : ∀ p ∈ x.2, p.1.2 % d ≠ 0) :
    groupAtoms d (atoms d x) = x := by
  obtain ⟨cs,ps⟩ := x
  induction ps generalizing cs with
  | nil =>
    unfold atoms
    rw [groupBlocks]
    simp [groupAtoms]
  | cons p ps ih =>
    have hp : p.1.2 ≠ d := by
      intro e
      exact hx p (by simp) (by rw [e,Nat.mod_self])
    have h := ih p.2 (fun q hq => hx q (by simp [hq]))
    change groupAtoms d (blocks d cs ++ ((p::ps).flatMap _)) = _
    rw [List.flatMap_cons, List.cons_append, groupBlocks, groupAtoms]
    unfold atoms at h
    rw [h]
    simp [groupStep,hp]

private theorem atomic_atoms (d : Nat) (x : Chunk k) (hx : ∀ p ∈ x.2, p.1.2 % d ≠ 0) :
    Atomic d (atoms d x) := by
  intro a ha
  simp only [atoms,blocks,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_cons] at ha
  rcases ha with ⟨c,_,rfl⟩ | ⟨p,hp,rfl | ⟨c,_,rfl⟩⟩
  · exact .inl rfl
  · exact .inr (hx p hp)
  · exact .inl rfl

private theorem group_info (d : Nat) (xs : List (Run k)) (h : Atomic d xs) :
    (∀ p ∈ (groupAtoms d xs).2, p.1.2 % d ≠ 0) ∧
    (groupAtoms d xs).2.length = bad d xs := by
  induction xs with
  | nil => simp [groupAtoms, bad]
  | cons a as ih =>
    obtain ⟨hm,hc⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases h a List.mem_cons_self with he|he
    · simp [groupAtoms, groupStep, he, hc, bad]
      exact fun c n s ha => hm ((c,n),s) ha
    · have hn : a.2 ≠ d := fun h' => he (by rw [h',Nat.mod_self])
      simp [groupAtoms, groupStep, hn, he, hc, bad]
      exact fun c n s ha => hm ((c,n),s) ha

/-- Split each divisible run into identical blocks and leave the others intact. -/
private def slice (d : Nat) : List (Run k) → List (Run k)
  | [] => []
  | a::as => if a.2 % d = 0 then
      List.replicate (a.2/d) (a.1,d) ++ slice d as
    else a::slice d as

private theorem atomic_slice (d : Nat) (rs : List (Run k)) : Atomic d (slice d rs) := by
  induction rs with
  | nil => simp [slice, Atomic]
  | cons a as ih =>
    intro b hb
    rw [slice] at hb
    split at hb
    next =>
      rcases List.mem_append.mp hb with h|h
      · rw [(List.mem_replicate.mp h).2]
        exact .inl rfl
      · exact ih b h
    next h =>
      rcases List.mem_cons.mp hb with rfl|h'
      · exact .inr h
      · exact ih _ h'

private theorem bad_slice (d : Nat) (rs : List (Run k)) : bad d (slice d rs) = bad d rs := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    rw [slice]
    unfold bad at *
    split
    next h => simp [List.filter_append, h, ih]
    next h => simp [h, ih]

private theorem expand_replicate (c : Fin k) (d m : Nat) (xs : List (Run k)) :
    expand (List.replicate m (c,d) ++ xs) = List.replicate (m*d) c ++ expand xs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, expand, ih, Nat.succ_mul, Nat.add_comm,
      ← List.append_assoc]
    congr 1
    clear ih
    change List.replicate d c ++ List.replicate (m*d) c = List.replicate (d+m*d) c
    generalize m*d = l
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_add, List.replicate_succ, List.cons_append, ih, List.replicate_succ]

private theorem expand_slice (d : Nat) (rs : List (Run k)) :
    expand (slice d rs) = expand rs := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    rw [slice]
    split
    next h => rw [expand_replicate, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h), ih, expand]
    next => rw [expand, ih, expand]

private theorem head_slice (d : Nat) (a : Run k) (as : List (Run k)) (ha : 0<a.2) :
    ∃ n, (a.1,n) ∈ (slice d (a::as)).head? ∧ (n=d → a.2 % d = 0) := by
  rw [slice]
  split
  next h =>
    have hp : 0<a.2/d := by
      have he := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
      by_cases hz : a.2/d=0
      · rw [hz,Nat.zero_mul] at he; omega
      exact Nat.pos_of_ne_zero hz
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [hm, List.replicate_succ, List.cons_append]
    exact ⟨d,by simp,fun _ => h⟩
  next => exact ⟨a.2,by simp,fun e => by rw [e,Nat.mod_self]⟩

private theorem joined_replicate (d : Nat) (c : Fin k) (m : Nat) (xs : List (Run k))
    (h : Joined d xs) (hc : ∀ b ∈ xs.head?, c ≠ b.1) :
    Joined d (List.replicate m (c,d) ++ xs) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, Joined]
    refine ⟨?_,ih⟩
    cases m with
    | zero => exact fun b hb e => (hc b hb e).elim
    | succ m => simp [List.replicate_succ]

private theorem joined_slice (d : Nat) (rs : List (Run k)) (h : Clean rs) :
    Joined d (slice d rs) := by
  induction rs with
  | nil => trivial
  | cons a as ih =>
    rw [Clean] at h
    have hc : ∀ b ∈ (slice d as).head?, a.1 ≠ b.1 := by
      intro b hb
      cases as with
      | nil => simp [slice] at hb
      | cons x xs =>
        obtain ⟨m,hm,_⟩ := head_slice d x xs h.2.2.1
        have he := Option.some.inj ((Option.mem_def.mp hb).symm.trans (Option.mem_def.mp hm))
        rw [he]
        exact h.2.1 x (by simp)
    rw [slice]
    split
    next => exact joined_replicate d a.1 _ _ (ih h.2.2) hc
    next => exact ⟨fun b hb e => (hc b hb e).elim,ih h.2.2⟩

private theorem slice_atomic_cons {d : Nat} (hd : 0<d) (a : Run k)
    (ha : a.2=d ∨ a.2 % d ≠ 0) (rs : List (Run k)) :
    slice d (a::rs) = a::slice d rs := by
  rw [slice]
  cases ha with
  | inl e =>
    rw [e,Nat.mod_self,if_pos rfl,Nat.div_self hd,List.replicate_one,List.singleton_append,← e]
  | inr ne => rw [if_neg ne]

private theorem slice_extra_block {d : Nat} (hd : 0<d) (c : Fin k) (n : Nat)
    (hn : n % d = 0) (rs : List (Run k)) :
    slice d ((c,n+d)::rs) = (c,d)::slice d ((c,n)::rs) := by
  have he := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hn)
  have hr : n+d=(n/d+1)*d := by rw [Nat.succ_mul,he]
  rw [hr]
  simp only [slice, Nat.mul_mod_left, if_true, Nat.mul_div_cancel _ hd, hn,
    List.replicate_succ, List.cons_append]

private theorem slice_parse {d : Nat} (hd : 0<d) (xs : List (Run k))
    (ha : Atomic d xs) (hj : Joined d xs) : slice d (parse (expand xs)) = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [Joined] at hj
    have hr := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) hj.2
    have hx := ha a List.mem_cons_self
    have hp : 0<a.2 := by
      rcases hx with e|e
      · rw [e]; exact hd
      · exact Nat.pos_of_ne_zero (fun hz => e (by rw [hz,Nat.zero_mod]))
    have hc := parse_clean (expand as)
    rw [expand,parse_prefix _ _ hp]
    cases hh : parse (expand as) with
    | nil =>
      rw [hh] at hr
      exact (slice_atomic_cons hd a hx []).trans (congrArg (List.cons a) hr)
    | cons b bs =>
      rw [hh] at hr hc
      by_cases he : a.1=b.1
      · obtain ⟨m,hm,hm'⟩ := head_slice d b bs hc.1
        rw [hr] at hm
        obtain ⟨h1,h2⟩ := hj.1 _ hm he
        have h3 := hm' h2
        simp only [if_pos he]
        rw [← hr]
        have ea : a=(b.1,d) := Prod.ext he h1
        rw [ea]
        exact slice_extra_block hd b.1 b.2 h3 bs
      · simp only [if_neg he]
        exact (slice_atomic_cons hd a hx (b::bs)).trans (congrArg (List.cons a) hr)

/-- The first string records all initial full blocks. After each exceptional run,
its paired string records the full blocks up to the next exceptional run or the end. -/
def pack (d : Nat) (rs : List (Run k)) : Chunk k := groupAtoms d (slice d rs)

/-- Recover maximal runs by reading the block expansion. -/
def unpack (d : Nat) (x : Chunk k) : List (Run k) := parse (expand (atoms d x))

theorem pack_valid (d : Nat) (rs : List (Run k)) (h : Clean rs) : Valid d (pack d rs) := by
  unfold pack
  refine ⟨(group_info d _ (atomic_slice d rs)).1,?_⟩
  rw [atoms_group]
  exact joined_slice d rs h

theorem pack_length (d : Nat) (rs : List (Run k)) : (pack d rs).2.length = bad d rs :=
  (group_info d _ (atomic_slice d rs)).2.trans (bad_slice d rs)

theorem expand_pack (d : Nat) (rs : List (Run k)) :
    expand (atoms d (pack d rs)) = expand rs := by
  unfold pack
  rw [atoms_group,expand_slice]

theorem unpack_clean (d : Nat) (x : Chunk k) : Clean (unpack d x) := parse_clean _

theorem expand_unpack (d : Nat) (x : Chunk k) :
    expand (unpack d x) = expand (atoms d x) := expand_parse _

theorem unpack_pack (d : Nat) (rs : List (Run k)) (h : Clean rs) :
    unpack d (pack d rs) = rs := by
  unfold unpack
  rw [expand_pack,parse_expand _ h]

theorem pack_unpack {d : Nat} (hd : 0<d) (x : Chunk k) (hx : Valid d x) :
    pack d (unpack d x) = x := by
  unfold pack unpack
  rw [slice_parse hd _ (atomic_atoms d x hx.1) hx.2, group_atoms d x hx.1]

theorem bad_unpack {d : Nat} (hd : 0<d) (x : Chunk k) (hx : Valid d x) :
    bad d (unpack d x) = x.2.length := by
  rw [← pack_length,pack_unpack hd x hx]

theorem unique_chunk {d : Nat} (hd : 0<d) (w : List (Fin k)) (x : Chunk k) :
    Valid d x ∧ expand (atoms d x)=w ↔ x=pack d (parse w) := by
  constructor
  · rintro ⟨hx,rfl⟩
    exact (pack_unpack hd x hx).symm
  · rintro rfl
    exact ⟨pack_valid _ _ (parse_clean _), (expand_pack _ _).trans (expand_parse w)⟩

/-- For a fixed word and number of exceptional runs, the decorated block
description and the canonical run list determine each other uniquely. -/
theorem chunk_fiber {d : Nat} (hd : 0<d) (w : List (Fin k)) (b : Nat) (x : Chunk k) :
    Valid d x ∧ x.2.length=b ∧ expand (atoms d x)=w ↔
      bad d (parse w)=b ∧ x=pack d (parse w) := by
  constructor
  · rintro ⟨hx,hb,hw⟩
    have he := (unique_chunk hd w x).mp ⟨hx,hw⟩
    exact ⟨by rw [he,pack_length] at hb; exact hb,he⟩
  · rintro ⟨hb,rfl⟩
    exact ⟨pack_valid _ _ (parse_clean _),(pack_length _ _).trans hb,
      (expand_pack _ _).trans (expand_parse w)⟩

end RunShift

/-! ## A residue comparison -/

namespace RunShift
def correction (a b : Int) : Int := if b ≤ a then 1 else 0

theorem adjacent_shift (d a b x y : Int) (ha : 0 ≤ a) (hA : a < d)
    (hb : 0 ≤ b) (hB : b < d) :
    d*y+b ≤ d*x+a ↔ y < x + correction a b := by
  have hd : 0 ≤ d := by omega
  by_cases h : b ≤ a
  · rw [correction,if_pos h]
    constructor
    · intro he
      apply Int.lt_of_not_ge
      intro hn
      have hm := Int.mul_le_mul_of_nonneg_left hn hd
      rw [Int.mul_add,Int.mul_one] at hm
      omega
    · intro he
      have hm := Int.mul_le_mul_of_nonneg_left (show y≤x by omega) hd
      omega
  · rw [correction,if_neg h,Int.add_zero]
    constructor
    · intro he
      apply Int.lt_of_not_ge
      intro hn
      have hm := Int.mul_le_mul_of_nonneg_left hn hd
      omega
    · intro he
      have hm := Int.mul_le_mul_of_nonneg_left (show y+1≤x by omega) hd
      rw [Int.mul_add,Int.mul_one] at hm
      omega

end RunShift

/-! ## From weak to strict inequalities in any dimension -/

namespace RunShift

variable {k : Nat}

def Weak (x : Shape k) : Prop := ∀ i j : Fin k, i < j → x j ≤ x i

def residue (d : Nat) (x : Shape k) : Shape k := fun i => x i % (d:Int)

/-- The offset up to a row, measured downwards from the top.
Only the differences between adjacent offsets matter. -/
def debt (r : Shape k) : Nat → Int
  | 0 => 0
  | n+1 => debt r n +
    if h : n+1<k then correction (r ⟨n,by omega⟩) (r ⟨n+1,h⟩) else 0

def shift (d : Nat) (x : Shape k) : Shape k :=
  fun i => x i / (d:Int) - debt (residue d x) i.val

theorem neighbors (d : Nat) (hd : 0<d) (x : Shape k) (i j : Fin k)
    (h : i.val+1=j.val) : x j ≤ x i ↔ shift d x j < shift d x i := by
  have hh : (0:Int)<d := by omega
  have ha := adjacent_shift d (residue d x i) (residue d x j) (x i/d) (x j/d)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hh)
    (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hh)
  have e : debt (residue d x) j.val =
      debt (residue d x) i.val + correction (residue d x i) (residue d x j) := by
    rw [← h, debt, dif_pos (show i.val+1<k by omega)]
    congr 3
    exact Fin.ext h
  unfold residue at ha
  rw [Int.mul_ediv_add_emod,Int.mul_ediv_add_emod] at ha
  unfold shift
  rw [e,ha]
  unfold residue
  omega

theorem chain {P : Fin k → Fin k → Prop}
    (ht : ∀ i j l, P i j → P j l → P i l)
    (ha : ∀ i j : Fin k, i.val+1=j.val → P i j) (i j : Fin k) (h : i<j) : P i j := by
  suffices ∀ n : Nat, ∀ l : Fin k, i.val+n+1=l.val → P i l from
    this (j.val-i.val-1) j (by omega)
  intro n
  induction n with
  | zero => exact ha i
  | succ n ih =>
    intro l hl
    let p : Fin k := ⟨i.val+n+1,by omega⟩
    exact ht i p l (ih p rfl) (ha p l (by change i.val+n+1+1=l.val; omega))

theorem chamber (d : Nat) (hd : 0<d) (x : Shape k) :
    Weak x ↔ Strict (shift d x) := by
  constructor
  · intro w
    apply chain (P:=fun i j => shift d x j < shift d x i)
      (fun _ _ _ a b => Int.lt_trans b a)
    exact fun i j h => (neighbors d hd x i j h).mp (w i j (by omega))
  · intro w
    apply chain (P:=fun i j => x j ≤ x i) (fun _ _ _ a b => Int.le_trans b a)
    exact fun i j h => (neighbors d hd x i j h).mpr (w i j (by omega))

theorem recover (d : Nat) (x y : Shape k) (hr : residue d x=residue d y)
    (hs : shift d x=shift d y) : x=y := by
  funext i
  have h := congrFun hs i
  unfold shift at h
  rw [hr] at h
  have he : x i / d = y i / d := by omega
  have hrem : x i % (d:Int) = y i % d := congrFun hr i
  have hx := Int.mul_ediv_add_emod (x i) d
  rw [he,hrem,Int.mul_ediv_add_emod] at hx
  exact hx.symm

end RunShift

/-! ## Ballot words and constant row segments -/

namespace RunShift

variable {k : Nat}

/-- Prefix ballot condition, with both endpoints included. -/
def Path : Shape k → List (Fin k) → Shape k → Prop
  | x, [], y => Weak x ∧ x=y
  | x, i::w, y => Weak x ∧ Path (step x i) w y

def jump (x : Shape k) (i : Fin k) (h : Nat) : Shape k :=
  fun j => if j=i then x j + h else x j

theorem path_start {x y : Shape k} {w : List (Fin k)} (h : Path x w y) : Weak x := by
  cases w <;> exact h.1

theorem path_end {x y : Shape k} {w : List (Fin k)} (h : Path x w y) : Weak y := by
  induction w generalizing x with
  | nil => exact h.2 ▸ h.1
  | cons _ _ ih => exact ih h.2

theorem path_count {x y : Shape k} {w : List (Fin k)} (h : Path x w y) (i : Fin k) :
    y i=x i+w.count i := by
  induction w generalizing x with
  | nil => simp [←h.2]
  | cons a w ih =>
    rw [ih h.2,List.count_cons]
    by_cases ha : a=i
    · subst a; simp [step];omega
    · simp [step,ha,Ne.symm ha]

theorem path_join (x y : Shape k) (u v : List (Fin k)) :
    Path x (u++v) y ↔ ∃ z, Path x u z ∧ Path z v y := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append, Path]
    exact ⟨fun h => ⟨x,⟨path_start h,rfl⟩,h⟩,by rintro ⟨_,⟨_,rfl⟩,h⟩;exact h⟩
  | cons a u ih =>
    simp only [List.cons_append,Path,ih]
    exact ⟨fun ⟨g,z,h,t⟩ => ⟨z,⟨g,h⟩,t⟩,fun ⟨z,⟨g,h⟩,t⟩ => ⟨g,z,h,t⟩⟩

theorem step_jump (x : Shape k) (i : Fin k) (h : Nat) :
    jump (step x i) i h = jump x i (h+1) := by
  funext j
  by_cases hj : j=i <;> simp [jump,step,hj] <;> omega

theorem inside (x : Shape k) (i : Fin k) (h : Nat) (h0 : Weak x)
    (h1 : Weak (jump x i (h+1))) : Weak (step x i) := by
  intro a b hab
  have p := h0 a b hab
  have q := h1 a b hab
  by_cases ha : a=i <;> by_cases hb : b=i <;>
    simp [jump,step,ha,hb] at p q ⊢ <;> omega

/-- A constant row segment needs only two tests, regardless of length. -/
theorem constant_path (x y : Shape k) (i : Fin k) (h : Nat) (w : List (Fin k)) :
    Path x (List.replicate h i ++ w) y ↔ Weak x ∧ Path (jump x i h) w y := by
  induction h generalizing x with
  | zero =>
    have e : jump x i 0 = x := by funext j; simp [jump]
    simp only [List.replicate_zero,List.nil_append,e]
    exact ⟨fun h => ⟨path_start h,h⟩,fun h => h.2⟩
  | succ h ih =>
    rw [List.replicate_succ,List.cons_append,Path,ih,step_jump]
    exact ⟨fun ⟨a,_,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,inside x i h a (path_start b),b⟩⟩

theorem jump_residue (d : Nat) (x : Shape k) (i : Fin k) :
    residue d (jump x i d) = residue d x := by
  funext j
  by_cases hj : j=i <;> simp [residue,jump,hj]

theorem jump_shift (d : Nat) (hd : 0<d) (x : Shape k) (i : Fin k) :
    shift d (jump x i d) = step (shift d x) i := by
  funext j
  unfold step shift
  rw [jump_residue]
  by_cases hj : j=i
  · have hp := Int.add_mul_ediv_right (x j) 1 (show (d:Int)≠0 by omega)
    rw [Int.one_mul] at hp
    rw [jump,if_pos hj,if_pos hj,hp];omega
  · simp [jump,hj]

end RunShift

/-! ## Transport of block paths and the cut criterion -/

namespace RunShift

variable {k : Nat}

/-- An ordinary strict chamber walk between shifted endpoints. -/
def Gap (d : Nat) (x : Shape k) (w : List (Fin k)) (y : Shape k) :=
  residue d x=residue d y ∧ Walk (shift d x) w (shift d y)

/-- The same row word indexes both sides. The left expands it into d-blocks. -/
theorem gap_iff (d : Nat) (hd : 0<d) (x y : Shape k) (w : List (Fin k)) :
    Path x (expand (blocks d w)) y ↔ Gap d x w y := by
  induction w generalizing x with
  | nil =>
    simp only [blocks,List.map_nil,expand,Path,Gap,Walk,chamber d hd]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨rfl,h,rfl⟩
    · rintro ⟨hr,h,hs⟩
      exact ⟨h,recover d x y hr hs⟩
  | cons i w ih =>
    change Path x (List.replicate d i ++ expand (blocks d w)) y ↔ _
    rw [constant_path,ih,chamber d hd]
    unfold Gap
    rw [jump_residue,jump_shift d hd,Walk]
    exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩, fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩

theorem blocks_count (d : Nat) (w : List (Fin k)) (i : Fin k) :
    (expand (blocks d w)).count i = d * w.count i := by
  induction w with
  | nil => simp [blocks,expand]
  | cons a w ih =>
    change (List.replicate d a ++ expand (blocks d w)).count i = _
    rw [List.count_append,ih,List.count_replicate,List.count_cons,Nat.mul_add]
    split <;> simp [Nat.add_comm]

theorem gap_displacement (d : Nat) (hd : 0<d) {x y : Shape k} {w : List (Fin k)}
    (h : Gap d x w y) (i : Fin k) : y i = x i + (d:Int) * w.count i := by
  have p := path_count ((gap_iff d hd x y w).mpr h) i
  rwa [blocks_count,Int.natCast_mul] at p

theorem gap_unique (d : Nat) (hd : 0<d) {x y z : Shape k} {w : List (Fin k)}
    (h : Gap d x w y) (g : Gap d x w z) : y=z := by
  funext i
  rw [gap_displacement d hd h i,gap_displacement d hd g i]

theorem gap_bounds (d : Nat) (hd : 0<d) {x y : Shape k} {w : List (Fin k)}
    (h : Gap d x w y) (i : Fin k) : x i ≤ y i := by
  have := path_count ((gap_iff d hd x y w).mpr h) i
  omega

/-- A run specification is feasible precisely when its gaps are walks.
The exception between two consecutive walks is an endpoint translation. -/
def Route (d : Nat) : Shape k → List (Fin k) → List (Run k × List (Fin k)) → Shape k → Prop
  | x, w, [], y => Gap d x w y
  | x, w, (a,v)::t, y => ∃ z, Gap d x w z ∧ Route d (jump z a.1 a.2) v t y

theorem spread_append (a b : List (Run k)) :
    expand (a++b)=expand a++expand b := by
  induction a with
  | nil => simp [expand]
  | cons a t ih => simp [expand,ih]

theorem cut_iff (d : Nat) (hd : 0<d) (x y : Shape k) (w : List (Fin k))
    (t : List (Run k × List (Fin k))) :
    Path x (expand (atoms d (w,t))) y ↔ Route d x w t y := by
  induction t generalizing x w with
  | nil => simp [atoms,Route,gap_iff d hd]
  | cons p t ih =>
    obtain ⟨a,v⟩ := p
    have e : atoms d (w,(a,v)::t) = blocks d w ++ a :: atoms d (v,t) := by
      simp [atoms]
    rw [e,spread_append,path_join,Route]
    apply exists_congr
    intro z
    rw [expand,constant_path,ih,gap_iff d hd]
    exact ⟨fun ⟨g,_,r⟩ => ⟨g,r⟩,fun ⟨g,r⟩ =>
      ⟨g,path_end ((gap_iff d hd _ _ _).mpr g),r⟩⟩

end RunShift

/-! ## Retaining only the ends of a gap -/

namespace RunShift

inductive Shell (k : Nat) where
  | empty
  | single (i : Fin k)
  | many (i j : Fin k) (n : Nat)

variable {k : Nat}

def size : Shell k → Nat
  | .empty => 0
  | .single _ => 0
  | .many _ _ n => n

def wrap : Shell k → List (Fin k) → List (Fin k)
  | .empty, _ => []
  | .single i, _ => [i]
  | .many i j _, middle => i::(middle ++ [j])

def peel : List (Fin k) → Shell k × List (Fin k)
  | [] => (.empty,[])
  | i::xs => match xs.reverse with
    | [] => (.single i,[])
    | j::ys => (.many i j ys.length,ys.reverse)

theorem wrap_peel (w : List (Fin k)) : wrap (peel w).1 (peel w).2 = w := by
  cases w with
  | nil => rfl
  | cons i xs =>
    rw [peel]
    cases h : xs.reverse with
    | nil =>
      have e := congrArg List.reverse h
      simp only [List.reverse_reverse,List.reverse_nil] at e
      rw [e]
      rfl
    | cons j ys =>
      have e := congrArg List.reverse h
      simp only [List.reverse_reverse,List.reverse_cons] at e
      rw [e]
      rfl

theorem size_peel (w : List (Fin k)) : (peel w).2.length = size (peel w).1 := by
  cases w with
  | nil => rfl
  | cons i xs =>
    rw [peel]
    cases xs.reverse <;> simp [size]

theorem peel_wrap (s : Shell k) (w : List (Fin k)) (h : w.length = size s) :
    peel (wrap s w) = (s,w) := by
  cases s with
  | empty =>
    have e : w=[] := List.length_eq_zero_iff.mp h
    rw [e]
    rfl
  | single i =>
    have e : w=[] := List.length_eq_zero_iff.mp h
    rw [e]
    rfl
  | many i j n =>
    simp [wrap, peel, List.reverse_append, h, size]

private theorem joined_replace (d : Nat) (pre xs ys : List (Run k))
    (hh : xs.head?=ys.head?) (hj : Joined d xs ↔ Joined d ys) :
    Joined d (pre ++ xs) ↔ Joined d (pre ++ ys) := by
  induction pre with
  | nil => exact hj
  | cons a as ih =>
    rw [List.cons_append, List.cons_append, Joined, Joined, ih,
      List.head?_append, List.head?_append, hh]

private theorem joined_block_pair (d : Nat) (i j : Fin k) (post : List (Run k)) :
    Joined d ((i,d)::(j,d)::post) ↔ Joined d ((j,d)::post) := by
  rw [Joined]
  simp

private theorem joined_inside (d : Nat) (i j : Fin k) (w : List (Fin k)) (post : List (Run k)) :
    Joined d ((i,d)::(blocks d w ++ (j,d)::post)) ↔ Joined d ((j,d)::post) := by
  induction w generalizing i with
  | nil => exact joined_block_pair d i j post
  | cons a as ih =>
    change Joined d ((i,d)::(a,d)::(blocks d as ++ (j,d)::post)) ↔ _
    rw [joined_block_pair,ih]

theorem joined_wrap (d : Nat) (pre post : List (Run k)) (s : Shell k) (w : List (Fin k)) :
    Joined d (pre ++ blocks d (wrap s w) ++ post) ↔
    Joined d (pre ++ blocks d (wrap s []) ++ post) := by
  cases s with
  | empty => rfl
  | single i => rfl
  | many i j n =>
    rw [List.append_assoc,List.append_assoc]
    apply joined_replace
    · rfl
    · simp only [wrap, blocks, List.map_cons, List.map_append, List.map_nil,
        List.cons_append, List.nil_append, List.append_assoc]
      exact (joined_inside d i j w post).trans (joined_block_pair d i j post).symm

end RunShift

/-! ## The signed score for one gap -/

namespace RunShift

variable {k : Nat}
open Classical

def back (y : Shape k) (j : Fin k) : Shape k := fun i => if i=j then y i-1 else y i

theorem step_back (x y : Shape k) (j : Fin k) :
    step x j=y ↔ x=back y j := by
  constructor
  · rintro rfl
    funext i
    by_cases h : i=j <;> simp [step,back,h]
  · rintro rfl
    funext i
    by_cases h : i=j <;> simp [step,back,h]

theorem last_in (x y : Shape k) (w : List (Fin k)) (j : Fin k) :
    Walk x (w++[j]) y ↔ Walk x w (back y j) ∧ Strict y := by
  induction w generalizing x with
  | nil =>
    simp only [List.nil_append,Walk]
    constructor
    · rintro ⟨g,h,q⟩
      exact ⟨⟨g,(step_back _ _ j).mp q⟩,q ▸ h⟩
    · rintro ⟨⟨g,h⟩,q⟩
      have e := (step_back _ _ j).mpr h
      exact ⟨g,e.symm ▸ q,e⟩
  | cons i t ih =>
    simp only [List.cons_append,Walk,ih,and_assoc]

theorem strict_ends {x y : Shape k} {w : List (Fin k)} (h : Walk x w y) :
    Strict x ∧ Strict y := by
  induction w generalizing x with
  | nil => exact ⟨h.1,h.2 ▸ h.1⟩
  | cons a w ih => exact ⟨h.1,(ih h.2).2⟩

theorem word_congr (n : Nat) (f g : List (Fin k) → Int)
    (h : ∀ w, w.length=n → f w=g w) :
    wordSum n f=wordSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [wordSum,wordSum]
    apply congrArg sumFin
    funext i
    exact ih _ _ (fun w hw => h (i::w) (by simp [hw]))

noncomputable def mark (p : Prop) : Int := if p then 1 else 0

theorem mark_both (p q : Prop) : mark (p ∧ q)=mark p*mark q := by
  by_cases hp : p <;> simp [mark,hp]

theorem word_guard (n : Nat) (p : Prop) (q : List (Fin k) → Prop) :
    wordSum n (fun w => mark (p ∧ q w)) =
      if p then wordSum n (fun w => mark (q w)) else 0 := by
  by_cases h : p
  · simp [h]
  · simp [h,mark,wordSum_zero]

noncomputable def kernel (x y : Shape k) (n : Nat) : Int :=
  if Strict x ∧ Strict y then
    total ((orbit y).map (fun z =>
      multinomial (delta x z) n * orientation (List.ofFn z)))
  else 0

theorem kernel_count (x y : Shape k) (n : Nat) :
    wordSum n (fun w => mark (Walk x w y)) = kernel x y n := by
  change count x y n = _
  unfold kernel
  split
  next h => exact alternating_multinomial h.1 h.2 n
  next h =>
    unfold count
    have hh : ∀ w, ¬ Walk x w y := fun _ g => h (strict_ends g)
    simp only [hh,if_false,wordSum_zero]

/-- Closed endpoint tests for zero or one block. For longer gaps only the
interior uses a signed unconstrained walk sum. -/
noncomputable def score (d : Nat) (x y : Shape k) (s : Shell k) : Int :=
  match s with
  | .empty => mark (Gap d x [] y)
  | .single i => mark (Gap d x [i] y)
  | .many i j n =>
    if residue d x=residue d y ∧ Strict (shift d x) ∧ Strict (shift d y)
    then kernel (step (shift d x) i) (back (shift d y) j) n else 0

theorem score_count (d : Nat) (x y : Shape k) (s : Shell k) :
    wordSum (size s) (fun w => mark (Gap d x (wrap s w) y)) = score d x y s := by
  cases s with
  | empty => rfl
  | single => rfl
  | many i j n =>
    let P := residue d x=residue d y ∧ Strict (shift d x) ∧ Strict (shift d y)
    let Q := fun w => Walk (step (shift d x) i) w (back (shift d y) j)
    have e : ∀ w, Gap d x (wrap (.many i j n) w) y ↔ P ∧ Q w := by
      intro w
      simp only [Gap,wrap,Walk,last_in,P,Q]
      exact ⟨fun ⟨a,b,c,e⟩ => ⟨⟨a,b,e⟩,c⟩,fun ⟨⟨a,b,e⟩,c⟩ => ⟨a,b,c,e⟩⟩
    simp only [e,size,word_guard n P Q,score,Q,kernel_count,P]

end RunShift

/-! ## Data at the cuts -/

namespace RunShift

/-- Keep only boundary colors, interior lengths, exception data and shapes
just before each exception. A plan with b cuts has b+1 gaps. -/
inductive Plan (k : Nat) where
  | last (s : Shell k)
  | cut (s : Shell k) (z : Shape k) (a : Run k) (rest : Plan k)

variable {k : Nat}
abbrev Mids (k : Nat) := List (List (Fin k))

def front (m : Mids k) := m.headD []

def build : Plan k → Mids k → Chunk k
  | .last s, m => (wrap s (front m), [])
  | .cut s _ a p, m =>
    let c := build p m.tail
    (wrap s (front m), (a,c.1)::c.2)

def Allowed (d b : Nat) (p : Plan k) := Valid d (build p []) ∧ (build p []).2.length=b

end RunShift

/-! ## Recovering the plan and all interior words -/

namespace RunShift

variable {k : Nat}

/-- Exactly the independent middle-word tests for a fixed plan. -/
def Fits (d : Nat) : Shape k → Shape k → Plan k → Mids k → Prop
  | x,y,.last s,[u] => u.length=size s ∧ Gap d x (wrap s u) y
  | x,y,.cut s z a p,u::us =>
    (u.length=size s ∧ Gap d x (wrap s u) z) ∧ Fits d (jump z a.1 a.2) y p us
  | _,_,_,_ => False

def exitAt (d : Nat) (x : Shape k) (w : List (Fin k)) : Shape k :=
  fun i => x i + (d:Int)*w.count i

theorem exit_exact (d : Nat) (hd : 0<d) {x y : Shape k} {w : List (Fin k)}
    (h : Gap d x w y) : exitAt d x w=y :=
  funext fun i => (gap_displacement d hd h i).symm

def locate (d : Nat) : Shape k → List (Fin k) → List (Run k × List (Fin k)) → Plan k
  | _,w,[] => .last (peel w).1
  | x,w,(a,v)::t =>
    let z := exitAt d x w
    .cut (peel w).1 z a (locate d (jump z a.1 a.2) v t)

def cores (w : List (Fin k)) (t : List (Run k × List (Fin k))) : Mids k :=
  (peel w).2 :: t.map (fun a => (peel a.2).2)

theorem cores_cons (w : List (Fin k)) (a : Run k) (v : List (Fin k))
    (t : List (Run k × List (Fin k))) :
    cores w ((a,v)::t) = (peel w).2 :: cores v t := rfl

theorem restore (d : Nat) (x : Shape k) (w : List (Fin k))
    (t : List (Run k × List (Fin k))) :
    build (locate d x w t) (cores w t) = (w,t) := by
  induction t generalizing x w with
  | nil => simp [locate,build,front,cores,wrap_peel]
  | cons p t ih =>
    obtain ⟨a,v⟩ := p
    rw [locate,cores_cons,build]
    simp only [front,List.headD_cons,List.tail_cons,wrap_peel,ih]

theorem locate_fits (d : Nat) (hd : 0<d) (x y : Shape k) (w : List (Fin k))
    (t : List (Run k × List (Fin k))) (h : Route d x w t y) :
    Fits d x y (locate d x w t) (cores w t) := by
  induction t generalizing x w with
  | nil =>
    change Gap d x w y at h
    change Fits d x y (.last (peel w).1) [(peel w).2]
    rw [Fits,wrap_peel];exact ⟨size_peel w,h⟩
  | cons p t ih =>
    obtain ⟨a,v⟩ := p
    rw [Route] at h
    obtain ⟨z,hg,hr⟩ := h
    rw [locate,cores_cons,exit_exact d hd hg,Fits,wrap_peel]
    exact ⟨⟨size_peel _,hg⟩,ih _ _ hr⟩

theorem fits_locate (d : Nat) (hd : 0<d) (x y : Shape k) (p : Plan k)
    (m : Mids k) (h : Fits d x y p m) :
    Route d x (build p m).1 (build p m).2 y ∧
    locate d x (build p m).1 (build p m).2=p ∧
    cores (build p m).1 (build p m).2=m := by
  induction p generalizing x m with
  | last s =>
    cases m with
    | nil => simp [Fits] at h
    | cons u us =>
      cases us with
      | cons => simp [Fits] at h
      | nil =>
        rw [Fits] at h
        simp only [build,front,List.headD_cons,Route,locate,cores,peel_wrap s u h.1,
          List.map_nil]
        simp [h.2]
  | cut s z a p ih =>
    cases m with
    | nil => simp [Fits] at h
    | cons u us =>
      rw [Fits] at h
      obtain ⟨r,b,c⟩ := ih _ _ h.2
      simp only [build,front,List.headD_cons,List.tail_cons,Route,locate,cores_cons,
        peel_wrap s u h.1.1,exit_exact d hd h.1.2,b,c]
      exact ⟨⟨z,h.1.2,r⟩,by simp⟩

end RunShift

/-! ## Boundary tests are independent of the interiors -/

namespace RunShift

variable {k : Nat}

def cuts : Plan k → Nat
  | .last _ => 0
  | .cut _ _ _ p => cuts p + 1

theorem count_cuts (p : Plan k) (m : Mids k) : (build p m).2.length=cuts p := by
  induction p generalizing m with
  | last s => rfl
  | cut s z a p ih => simp [build, cuts, ih]

private theorem build_marks (d : Nat) (p : Plan k) (m : Mids k) :
    (∀ q ∈ (build p []).2, q.1.2 % d ≠ 0) ↔
    (∀ q ∈ (build p m).2, q.1.2 % d ≠ 0) := by
  induction p generalizing m with
  | last s => rfl
  | cut s z a p ih =>
    simp only [build, List.tail_nil, List.forall_mem_cons]
    exact and_congr_right (fun _ => ih m.tail)

private theorem atoms_cut (d : Nat) (s : Shell k) (z : Shape k) (a : Run k)
    (p : Plan k) (m : Mids k) :
    atoms d (build (.cut s z a p) m) =
      blocks d (wrap s (front m)) ++ (a::atoms d (build p m.tail)) := by
  simp only [build, atoms, List.flatMap_cons, List.cons_append]

private theorem build_joined (d : Nat) (p : Plan k) (m : Mids k) (pre : List (Run k)) :
    Joined d (pre ++ atoms d (build p [])) ↔
    Joined d (pre ++ atoms d (build p m)) := by
  induction p generalizing m pre with
  | last s =>
    simpa [build,atoms,front] using (joined_wrap d pre [] s (front m)).symm
  | cut s z a p ih =>
    rw [atoms_cut,atoms_cut]
    have e := ih m.tail (pre ++ blocks d (wrap s []) ++ [a])
    simp only [List.append_assoc, List.singleton_append] at e
    have h := (joined_wrap d pre (a::atoms d (build p m.tail)) s (front m)).symm
    rw [List.append_assoc,List.append_assoc] at h
    exact e.trans h

theorem allowed_iff (d b : Nat) (p : Plan k) (m : Mids k) :
    Allowed d b p ↔ Valid d (build p m) ∧ (build p m).2.length=b := by
  unfold Allowed Valid
  rw [count_cuts,count_cuts, build_marks d p m]
  exact and_congr (and_congr Iff.rfl (build_joined d p m [])) Iff.rfl

end RunShift

/-! ## The bijection with restricted words -/

namespace RunShift

variable {k : Nat}

/-- The unrestricted outer shape can be skew. For a rectangle use constants 0 and n. -/
def Restricted (d b : Nat) (x y : Shape k) (w : List (Fin k)) :=
  Path x w y ∧ bad d (parse w)=b

def record (d : Nat) (x : Shape k) (w : List (Fin k)) : Plan k × Mids k :=
  let c := pack d (parse w)
  (locate d x c.1 c.2,cores c.1 c.2)

def readWord (d : Nat) (p : Plan k) (m : Mids k) :=
  expand (atoms d (build p m))

theorem read_record (d : Nat) (x : Shape k) (w : List (Fin k)) :
    readWord d (record d x w).1 (record d x w).2 = w := by
  simp only [readWord,record,restore]
  exact (expand_pack d (parse w)).trans (expand_parse w)

theorem route_chunk (d : Nat) (hd : 0<d) (x y : Shape k) (c : Chunk k) :
    Path x (expand (atoms d c)) y ↔ Route d x c.1 c.2 y := cut_iff d hd x y c.1 c.2

/-- Every restricted row word supplies one allowed plan and its free interiors. -/
theorem encode (d b : Nat) (hd : 0<d) (x y : Shape k) (w : List (Fin k))
    (h : Restricted d b x y w) :
    Allowed d b (record d x w).1 ∧ Fits d x y (record d x w).1 (record d x w).2 := by
  let c := pack d (parse w)
  obtain ⟨hv,hb,he⟩ := (chunk_fiber hd w b c).mpr ⟨h.2,rfl⟩
  have r := (route_chunk d hd x y c).mp (he.symm ▸ h.1)
  refine ⟨?_,locate_fits d hd x y c.1 c.2 r⟩
  apply (allowed_iff d b _ (cores c.1 c.2)).mpr
  change Valid d (build (locate d x c.1 c.2) _) ∧ (build (locate d x c.1 c.2) _).2.length=b
  rw [restore]
  exact ⟨hv,hb⟩

/-- Recombination is unambiguous, including empty gaps and touching exceptions. -/
theorem decode (d b : Nat) (hd : 0<d) (x y : Shape k) (p : Plan k) (m : Mids k)
    (ha : Allowed d b p) (h : Fits d x y p m) :
    Restricted d b x y (readWord d p m) ∧ record d x (readWord d p m) = (p,m) := by
  obtain ⟨r,l,c⟩ := fits_locate d hd x y p m h
  obtain ⟨hv,hb⟩ := (allowed_iff d b p m).mp ha
  obtain ⟨he,hp⟩ := (chunk_fiber hd (readWord d p m) b (build p m)).mp ⟨hv,hb,rfl⟩
  refine ⟨⟨(route_chunk d hd x y _).mpr r,he⟩,?_⟩
  simp only [record,←hp,l,c]

theorem unique_description (d b : Nat) (hd : 0<d) (x y : Shape k) (w : List (Fin k))
    (p : Plan k) (m : Mids k) :
    Allowed d b p ∧ Fits d x y p m ∧ readWord d p m=w ↔
      Restricted d b x y w ∧ record d x w=(p,m) := by
  constructor
  · rintro ⟨ha,h,rfl⟩; exact decode d b hd x y p m ha h
  · rintro ⟨h,he⟩
    have g := encode d b hd x y w h
    have e := read_record d x w
    rw [he] at g e
    exact ⟨g.1,g.2,e⟩

end RunShift

/-! ## Counting independent interiors -/

namespace RunShift

variable {k : Nat}
open Classical

/-- Sum over all possible interior words of the prescribed lengths. -/
def tally : Plan k → (Mids k → Int) → Int
  | .last s,f => wordSum (size s) (fun u => f [u])
  | .cut s _ _ p,f => wordSum (size s) (fun u => tally p (fun us => f (u::us)))

/-- One factor for every gap, including the two end gaps. -/
noncomputable def productScore (d : Nat) : Shape k → Shape k → Plan k → Int
  | x,y,.last s => score d x y s
  | x,y,.cut s z a p =>
    score d x z s * productScore d (jump z a.1 a.2) y p

theorem tally_zero (p : Plan k) : tally p (fun _ => 0) = 0 := by
  induction p with
  | last s => simp only [tally,wordSum_zero]
  | cut s z a p ih => simp only [tally,ih,wordSum_zero]

theorem tally_guard (p : Plan k) (g : Prop) (f : Mids k → Prop) :
    tally p (fun m => mark (g ∧ f m)) = mark g * tally p (fun m => mark (f m)) := by
  by_cases h : g
  · simp [h,mark]
  · simp [h,mark,tally_zero]

theorem product_formula (d : Nat) (x y : Shape k) (p : Plan k) :
    tally p (fun m => mark (Fits d x y p m)) = productScore d x y p := by
  induction p generalizing x with
  | last s =>
    rw [tally,productScore,←score_count]
    apply word_congr
    intro u hu
    simp [Fits,hu]
  | cut s z a p ih =>
    rw [tally,productScore,←score_count,←word_mul]
    apply word_congr
    intro u hu
    simp only [Fits,hu,true_and]
    rw [tally_guard p _ (Fits d (jump z a.1 a.2) y p),ih]

theorem word_single (w : List (Fin k)) :
    wordSum w.length (fun v => mark (v=w))=1 := by
  induction w with
  | nil => simp [wordSum,mark]
  | cons j w ih =>
    rw [List.length_cons,wordSum,←sumFin_single j]
    apply congrArg sumFin
    funext i
    by_cases h : i=j
    · subst i;simpa using ih
    · simp [h,mark,wordSum_zero]

theorem tally_single (d : Nat) (x y : Shape k) (p : Plan k) (m : Mids k)
    (h : Fits d x y p m) : tally p (fun v => mark (v=m))=1 := by
  induction p generalizing m x with
  | last s =>
    cases m with
    | nil => simp [Fits] at h
    | cons u us =>
      cases us with
      | cons => simp [Fits] at h
      | nil =>
        rw [Fits] at h
        simpa [tally,h.1] using word_single u
  | cut s z a p ih =>
    cases m with
    | nil => simp [Fits] at h
    | cons u us =>
      rw [Fits] at h
      rw [tally,←word_single u,h.1.1]
      apply word_congr
      intro w _
      simp only [List.cons.injEq]
      rw [tally_guard p _ (fun v => v=us),ih _ _ h.2,Int.mul_one]

end RunShift

/-! ## Interchanging the finite sums -/

namespace RunShift

variable {k : Nat}
open Classical

theorem fin_list (f : Shape k) : sumFin f = total ((List.finRange k).map f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumFin_succ,List.finRange_succ,List.map_cons,List.map_map,total,ih]
    rfl

theorem swap_words (n m : Nat) (f : List (Fin k) → List (Fin k) → Int) :
    wordSum n (fun w => wordSum m (f w)) =
    wordSum m (fun v => wordSum n (fun w => f w v)) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [wordSum,fin_list]
    rw [word_total (List.finRange k) (fun i w => wordSum m (fun v => f w (i::v)))]
    apply congrArg total
    apply congrArg (fun g : Fin k → Int => (List.finRange k).map g)
    funext i
    exact ih (fun w v => f w (i::v))

theorem swap_tally (n : Nat) (p : Plan k) (f : List (Fin k) → Mids k → Int) :
    wordSum n (fun w => tally p (f w)) =
    tally p (fun m => wordSum n (fun w => f w m)) := by
  induction p generalizing f with
  | last s => exact swap_words n (size s) (fun w u => f w [u])
  | cut s z a p ih =>
    simp only [tally]
    rw [swap_words n (size s) (fun w u => tally p (fun us => f w (u::us)))]
    apply word_congr
    intro u _
    exact ih (fun w us => f w (u::us))

theorem rectangle_length (n : Nat) (w : List (Fin k))
    (h : Path (fun _ => 0) w (fun _ => (n:Int))) : w.length=k*n := by
  have e : finish (fun _ => 0) w = fun _ => (n:Int) := by
    funext i
    rw [finish_count]
    exact (path_count h i).symm
  have c := count_sum (fun _ => 0) w
  rw [e] at c
  have ht : ∀ l, sumFin (fun _ : Fin l => (n:Int)) = l*(n:Int) := by
    intro l
    induction l with
    | zero => simp [sumFin,total]
    | succ l ih => rw [sumFin_succ,ih,Int.natCast_succ,Int.add_mul,Int.one_mul];omega
  have he : delta (fun _ : Fin k => 0) (fun _ => (n:Int)) = (fun _ => (n:Int)) := by
    funext i; simp [delta]
  rw [he,ht] at c
  omega

end RunShift

/-! ## Counting one part of the partition -/

namespace RunShift

open Classical
variable {k : Nat}

noncomputable def bucket (d b : Nat) (x y : Shape k) (p : Plan k) (w : List (Fin k)) : Int :=
  tally p (fun m => mark (Allowed d b p ∧ Fits d x y p m ∧ readWord d p m=w))

theorem in_bucket (d b : Nat) (hd : 0<d) (x y : Shape k) (p : Plan k) (w : List (Fin k)) :
    bucket d b x y p w =
      (if (record d x w).1=p then (1:Int) else 0) * mark (Restricted d b x y w) := by
  have e : ∀ m, (Allowed d b p ∧ Fits d x y p m ∧ readWord d p m=w) ↔
      ((record d x w).1=p ∧ Restricted d b x y w) ∧ m=(record d x w).2 := by
    intro m
    rw [unique_description d b hd]
    constructor
    · rintro ⟨h,hp⟩
      rw [hp]
      exact ⟨⟨rfl,h⟩,rfl⟩
    · rintro ⟨⟨hp,h⟩,rfl⟩
      rw [←hp]
      exact ⟨h,rfl⟩
  simp only [bucket,e]
  rw [tally_guard p _ (fun m => m=(record d x w).2)]
  by_cases hh : (record d x w).1=p
  · subst p
    by_cases h : Restricted d b x y w
    · rw [tally_single d x y _ _ (encode d b hd x y w h).2]
      simp [mark,h]
    · simp [h,mark]
  · simp [hh,mark]

/-- Summing a single plan over actual tableau words yields the gap product. -/
theorem bucket_size (d b n : Nat) (hd : 0<d) (p : Plan k) :
    wordSum (k*n) (bucket d b (fun _ => 0) (fun _ => n) p) =
    mark (Allowed d b p) * productScore d (fun _ => 0) (fun _ => n) p := by
  let x : Shape k := fun _ => 0
  let y : Shape k := fun _ => n
  let f := fun (w : List (Fin k)) (m : Mids k) =>
    mark (Allowed d b p ∧ Fits d x y p m ∧ readWord d p m=w)
  change wordSum (k*n) (fun w => tally p (f w)) =
    mark (Allowed d b p) * productScore d x y p
  rw [swap_tally _ p f,←product_formula,←tally_guard]
  apply congrArg (tally p)
  funext m
  by_cases ha : Allowed d b p
  · by_cases h : Fits d x y p m
    · have he := rectangle_length n (readWord d p m) (decode d b hd x y p m ha h).1.1
      rw [←he]
      simp only [f,ha,h,true_and]
      rw [show mark True=1 by simp [mark],←word_single (readWord d p m)]
      apply word_congr
      intro w _
      exact congrArg mark (propext eq_comm)
    · simp [f,h,mark,wordSum_zero]
  · simp [f,ha,mark,wordSum_zero]

end RunShift

/-! ## Explicit bounds and finite enumeration of plans -/

namespace RunShift

variable {k : Nat}

/-- All row labels, including the empty alphabet when k=0. -/
def rows (k : Nat) := List.ofFn (fun i : Fin k => i)

theorem mem_rows (i : Fin k) : i ∈ rows k :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

/-- All triples of boundary rows and inner lengths, plus the short cases. -/
def shells (k n : Nat) : List (Shell k) :=
  .empty :: ((rows k).map Shell.single ++
    (rows k).flatMap (fun i => (rows k).flatMap (fun j =>
      (List.range (k*n+1)).map (Shell.many i j))))

theorem mem_shells (n : Nat) (s : Shell k) (h : size s ≤ k*n) : s ∈ shells k n := by
  cases s with
  | empty => exact List.mem_cons_self
  | single i =>
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i,mem_rows i,rfl⟩))
  | many i j m =>
    change m ≤ k*n at h
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i,mem_rows i,List.mem_flatMap.mpr
        ⟨j,mem_rows j,List.mem_map.mpr ⟨m,List.mem_range.mpr (by omega),rfl⟩⟩⟩))

/-- Each shape coordinate independently ranges over {0,...,n}. -/
def cube (n : Nat) : (k : Nat) → List (Shape k)
  | 0 => [fun _ => 0]
  | k+1 => (List.range (n+1)).flatMap (fun j : Nat =>
      (cube n k).map (prepend (j:Int)))

theorem mem_cube (n : Nat) (z : Shape k) (h : ∀ i, 0 ≤ z i ∧ z i ≤ (n:Int)) :
    z ∈ cube n k := by
  induction k with
  | zero =>
    have he : z = fun _ => 0 := by funext i;exact Fin.elim0 i
    simp [cube,he]
  | succ k ih =>
    have h0 := h 0
    rw [cube]
    refine List.mem_flatMap.mpr ⟨(z 0).toNat,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨fun i => z i.succ,ih _ (fun i => h i.succ),?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact Int.toNat_of_nonneg h0.1
    | succ => rfl

def exceptions (k n : Nat) : List (Run k) :=
  (rows k).flatMap (fun i => (List.range (n+1)).map (fun t => (i,t)))

theorem mem_exceptions (n : Nat) (a : Run k) (h : a.2 ≤ n) : a ∈ exceptions k n :=
  List.mem_flatMap.mpr ⟨a.1,mem_rows _,List.mem_map.mpr
    ⟨a.2,List.mem_range.mpr (by omega),rfl⟩⟩

def plans (k n : Nat) : Nat → List (Plan k)
  | 0 => (shells k n).map Plan.last
  | b+1 => (shells k n).flatMap (fun s => (cube n k).flatMap (fun z =>
      (exceptions k n).flatMap (fun a => (plans k n b).map (Plan.cut s z a))))

/-- A finite search space for precisely b cuts, independent of d.
Membership does not assert that the plan is allowed or feasible. -/
noncomputable def box (k n b : Nat) : List (Plan k) := distinct (plans k n b)

theorem box_unique (k n b : Nat) : (box k n b).Nodup :=
  nodup_distinct _

theorem sumFin_upper (f : Shape k) (a : Int) (h : ∀ i, f i ≤ a) :
    sumFin f ≤ (k:Int)*a := by
  induction k with
  | zero => simp [sumFin,total]
  | succ k ih =>
    have ht := ih (fun i => f i.succ) (fun i => h i.succ)
    have h0 := h 0
    rw [sumFin_succ,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem gap_length (d n : Nat) (hd : 0<d) {x z : Shape k} {w : List (Fin k)}
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, z i ≤ (n:Int)) (h : Gap d x w z) :
    w.length ≤ k*n := by
  have hc : ∀ i, delta x (finish x w) i ≤ (n:Int) := by
    intro i
    have hb := gap_displacement d hd h i
    have hh := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ (d:Int) by omega)
      (show (0:Int) ≤ (w.count i:Int) by omega)
    have h0 := hx i
    have h1 := hz i
    rw [Int.one_mul] at hh
    rw [delta,finish_count]
    omega
  have ht := sumFin_upper _ _ hc
  rw [count_sum,← Int.natCast_mul] at ht
  omega

theorem shell_bound (d n : Nat) (hd : 0<d) {x z : Shape k} (s : Shell k)
    (u : List (Fin k)) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, z i ≤ (n:Int))
    (h : u.length = size s ∧ Gap d x (wrap s u) z) :
    size s ≤ k*n := by
  have h1 := gap_length d n hd hx hz h.2
  have h2 : size s ≤ (wrap s u).length := by
    cases s <;> simp [wrap,size] at h ⊢ <;> omega
  exact Nat.le_trans h2 h1

theorem jump_grows (z : Shape k) (a : Run k) (i : Fin k) :
    z i ≤ jump z a.1 a.2 i := by
  unfold jump
  split <;> omega

theorem fits_grows (d : Nat) (hd : 0<d) {x y : Shape k} {p : Plan k}
    {m : Mids k} (h : Fits d x y p m) (i : Fin k) : x i ≤ y i := by
  induction p generalizing x m with
  | last s =>
    cases m with
    | nil => simp [Fits] at h
    | cons u us =>
      cases us with
      | cons => simp [Fits] at h
      | nil =>
        rw [Fits] at h
        exact gap_bounds d hd h.2 i
  | cut s z a p ih =>
    cases m with
    | nil => simp [Fits] at h
    | cons u us =>
      rw [Fits] at h
      exact Int.le_trans (gap_bounds d hd h.1.2 i)
        (Int.le_trans (jump_grows z a i) (ih h.2))

theorem plans_cover (d n : Nat) (hd : 0<d) (x : Shape k) (hx : ∀ i, 0 ≤ x i)
    (p : Plan k) (m : Mids k) (h : Fits d x (fun _ => (n:Int)) p m) :
    p ∈ plans k n (cuts p) := by
  induction p generalizing x m with
  | last s =>
    cases m with
    | nil => simp [Fits] at h
    | cons u us =>
      cases us with
      | cons => simp [Fits] at h
      | nil =>
        rw [Fits] at h
        have hs := shell_bound d n hd s u hx (fun _ => Int.le_refl _) h
        rw [cuts,plans]
        exact List.mem_map.mpr ⟨s,mem_shells n s hs,rfl⟩
  | cut s z a p ih =>
    cases m with
    | nil => simp [Fits] at h
    | cons u us =>
      rw [Fits] at h
      have h0 (i : Fin k) : 0 ≤ z i := Int.le_trans (hx i) (gap_bounds d hd h.1.2 i)
      have h1 (i : Fin k) : jump z a.1 a.2 i ≤ (n:Int) := fits_grows d hd h.2 i
      have hz (i : Fin k) : z i ≤ (n:Int) := Int.le_trans (jump_grows z a i) (h1 i)
      have ha : a.2 ≤ n := by
        have h2 := h1 a.1
        have := h0 a.1
        simp [jump] at h2
        omega
      have hs := shell_bound d n hd s u hx hz h.1
      have hp := ih _ (fun i => Int.le_trans (h0 i) (jump_grows z a i)) us h.2
      rw [cuts,plans]
      exact List.mem_flatMap.mpr ⟨s,mem_shells n s hs,List.mem_flatMap.mpr
        ⟨z,mem_cube n z (fun i => ⟨h0 i,hz i⟩),List.mem_flatMap.mpr
          ⟨a,mem_exceptions n a ha,List.mem_map.mpr ⟨p,hp,rfl⟩⟩⟩⟩

/-- Every feasible allowed plan from the origin to the n rectangle occurs
in the finite list with exactly the prescribed number of exceptions. -/
theorem box_covers (d n b : Nat) (hd : 0<d) (p : Plan k) (m : Mids k)
    (ha : Allowed d b p)
    (h : Fits d (fun _ => 0) (fun _ => (n:Int)) p m) :
    p ∈ box k n b := by
  have he : cuts p = b := (count_cuts p []).symm.trans ha.2
  rw [box,mem_distinct,←he]
  exact plans_cover d n hd _ (fun _ => Int.le_refl _) p m h

end RunShift

/-! ## The rectangle formula -/

namespace RunShift

open Classical

/-- Count the rectangle words with b exceptional maximal runs by full enumeration. -/
noncomputable def tableaux (k d b n : Nat) :=
  wordSum (k*n) (fun w : List (Fin k) =>
    mark (Restricted d b (fun _ => 0) (fun _ => n) w))

/-- A finite formula involving only bounded cut data and alternating multinomials.
In particular the right side does not test paths through the gap interiors. -/
noncomputable def formula (k d b n : Nat) :=
  total ((box k n b).map (fun p =>
    mark (Allowed d b p) * productScore d (fun _ => 0) (fun _ => n) p))

theorem partition (k d b n : Nat) (hd : 0<d) (w : List (Fin k)) :
    mark (Restricted d b (fun _ => 0) (fun _ => n) w) =
      total ((box k n b).map (fun p => bucket d b (fun _ => 0) (fun _ => n) p w)) := by
  let x : Shape k := fun _ => 0
  let y : Shape k := fun _ => n
  simp only [in_bucket d b hd]
  rw [sum_point _ (box_unique k n b) (record d x w).1
    (fun _ => mark (Restricted d b x y w))]
  by_cases h : Restricted d b x y w
  · have e := encode d b hd x y w h
    rw [if_pos (box_covers d n b hd _ _ e.1 e.2)]
  · change mark (Restricted d b x y w) = _
    simp [mark,h]

/-- The exact count for any alphabet size and width, any positive block
length, and any number of exceptional runs, with no bound on good runs. -/
theorem bounded_exception_formula (k d b n : Nat) (hd : 0<d) :
    tableaux k d b n = formula k d b n := by
  unfold tableaux formula
  simp only [partition k d b n hd]
  rw [word_total (box k n b) (bucket d b (fun _ => 0) (fun _ => n))]
  simp only [bucket_size d b n hd]

end RunShift

/-! ## Inspection -/

#print RunShift.Path
#print RunShift.Clean
#print RunShift.bad
#print RunShift.parse
#print RunShift.Restricted
#print RunShift.tableaux
#print RunShift.Gap
#print RunShift.Shell
#print RunShift.Plan
#print RunShift.Allowed
#print RunShift.kernel
#print RunShift.score
#print RunShift.productScore
#print RunShift.plans
#print RunShift.box
#print RunShift.formula
#check RunShift.chunk_fiber
#check RunShift.chamber
#check RunShift.gap_iff
#check RunShift.reflection
#check RunShift.alternating_multinomial
#check RunShift.score_count
#check RunShift.unique_description
#check RunShift.product_formula
#check RunShift.box_covers
#check RunShift.partition
#check RunShift.bounded_exception_formula
#print axioms RunShift.involutive
#print axioms RunShift.step_exchange
#print axioms RunShift.adjacent
#print axioms RunShift.adj_perm
#print axioms RunShift.adj_total
#print axioms RunShift.exchange_sum
#print axioms RunShift.neg_sum
#print axioms RunShift.zero_sum
#print axioms RunShift.sgn_flip
#print axioms RunShift.adj_against
#print axioms RunShift.adj_orientation
#print axioms RunShift.sorted_against
#print axioms RunShift.sorted_orientation
#print axioms RunShift.sorted_unique
#print axioms RunShift.strict_list
#print axioms RunShift.ofFn_ext
#print axioms RunShift.weight_flip
#print axioms RunShift.weight_strict
#print axioms RunShift.wordSum_zero
#print axioms RunShift.signed_succ
#print axioms RunShift.signed_flip
#print axioms RunShift.wall_zero
#print axioms RunShift.exits
#print axioms RunShift.count_succ
#print axioms RunShift.count_outside
#print axioms RunShift.reflection
#print axioms RunShift.against_unit
#print axioms RunShift.orientation_unit
#print axioms RunShift.signed_unit
#print axioms RunShift.finish_count
#print axioms RunShift.finish_iff
#print axioms RunShift.sumFin_succ
#print axioms RunShift.sumFin_add
#print axioms RunShift.sumFin_mul
#print axioms RunShift.sumFin_single
#print axioms RunShift.sumFin_nonneg
#print axioms RunShift.sumFin_zero
#print axioms RunShift.denom_succ
#print axioms RunShift.denom_zero
#print axioms RunShift.denom_step
#print axioms RunShift.delta_step
#print axioms RunShift.delta_sum
#print axioms RunShift.unrestricted_succ
#print axioms RunShift.unreachable
#print axioms RunShift.count_sum
#print axioms RunShift.wrong_length
#print axioms RunShift.multinomial_identity
#print axioms RunShift.fac_pos
#print axioms RunShift.denom_pos
#print axioms RunShift.unrestricted_formula
#print axioms RunShift.in_arrange
#print axioms RunShift.mem_distinct
#print axioms RunShift.nodup_distinct
#print axioms RunShift.mem_orbit
#print axioms RunShift.word_add
#print axioms RunShift.word_mul
#print axioms RunShift.word_total
#print axioms RunShift.sum_point
#print axioms RunShift.expand_weight
#print axioms RunShift.alternating_multinomial
#print axioms RunShift.pushLetter_clean
#print axioms RunShift.parse_clean
#print axioms RunShift.expand_pushLetter
#print axioms RunShift.expand_parse
#print axioms RunShift.parse_prefix
#print axioms RunShift.parse_expand
#print axioms RunShift.unique_clean
#print axioms RunShift.atoms_groupStep
#print axioms RunShift.atoms_group
#print axioms RunShift.groupBlocks
#print axioms RunShift.group_atoms
#print axioms RunShift.atomic_atoms
#print axioms RunShift.group_info
#print axioms RunShift.atomic_slice
#print axioms RunShift.bad_slice
#print axioms RunShift.expand_replicate
#print axioms RunShift.expand_slice
#print axioms RunShift.head_slice
#print axioms RunShift.joined_replicate
#print axioms RunShift.joined_slice
#print axioms RunShift.slice_atomic_cons
#print axioms RunShift.slice_extra_block
#print axioms RunShift.slice_parse
#print axioms RunShift.pack_valid
#print axioms RunShift.pack_length
#print axioms RunShift.expand_pack
#print axioms RunShift.unpack_clean
#print axioms RunShift.expand_unpack
#print axioms RunShift.unpack_pack
#print axioms RunShift.pack_unpack
#print axioms RunShift.bad_unpack
#print axioms RunShift.unique_chunk
#print axioms RunShift.chunk_fiber
#print axioms RunShift.adjacent_shift
#print axioms RunShift.neighbors
#print axioms RunShift.chain
#print axioms RunShift.chamber
#print axioms RunShift.recover
#print axioms RunShift.path_start
#print axioms RunShift.path_end
#print axioms RunShift.path_count
#print axioms RunShift.path_join
#print axioms RunShift.step_jump
#print axioms RunShift.inside
#print axioms RunShift.constant_path
#print axioms RunShift.jump_residue
#print axioms RunShift.jump_shift
#print axioms RunShift.gap_iff
#print axioms RunShift.blocks_count
#print axioms RunShift.gap_displacement
#print axioms RunShift.gap_unique
#print axioms RunShift.gap_bounds
#print axioms RunShift.spread_append
#print axioms RunShift.cut_iff
#print axioms RunShift.wrap_peel
#print axioms RunShift.size_peel
#print axioms RunShift.peel_wrap
#print axioms RunShift.joined_replace
#print axioms RunShift.joined_block_pair
#print axioms RunShift.joined_inside
#print axioms RunShift.joined_wrap
#print axioms RunShift.step_back
#print axioms RunShift.last_in
#print axioms RunShift.strict_ends
#print axioms RunShift.word_congr
#print axioms RunShift.mark_both
#print axioms RunShift.word_guard
#print axioms RunShift.kernel_count
#print axioms RunShift.score_count
#print axioms RunShift.exit_exact
#print axioms RunShift.cores_cons
#print axioms RunShift.restore
#print axioms RunShift.locate_fits
#print axioms RunShift.fits_locate
#print axioms RunShift.count_cuts
#print axioms RunShift.build_marks
#print axioms RunShift.atoms_cut
#print axioms RunShift.build_joined
#print axioms RunShift.allowed_iff
#print axioms RunShift.read_record
#print axioms RunShift.route_chunk
#print axioms RunShift.encode
#print axioms RunShift.decode
#print axioms RunShift.unique_description
#print axioms RunShift.tally_zero
#print axioms RunShift.tally_guard
#print axioms RunShift.product_formula
#print axioms RunShift.word_single
#print axioms RunShift.tally_single
#print axioms RunShift.fin_list
#print axioms RunShift.swap_words
#print axioms RunShift.swap_tally
#print axioms RunShift.rectangle_length
#print axioms RunShift.in_bucket
#print axioms RunShift.bucket_size
#print axioms RunShift.mem_rows
#print axioms RunShift.mem_shells
#print axioms RunShift.mem_cube
#print axioms RunShift.mem_exceptions
#print axioms RunShift.box_unique
#print axioms RunShift.sumFin_upper
#print axioms RunShift.gap_length
#print axioms RunShift.shell_bound
#print axioms RunShift.jump_grows
#print axioms RunShift.fits_grows
#print axioms RunShift.plans_cover
#print axioms RunShift.box_covers
#print axioms RunShift.partition
#print axioms RunShift.bounded_exception_formula
