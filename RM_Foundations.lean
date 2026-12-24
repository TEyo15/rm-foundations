/-
Relational Mathematics, foundational papers: machine check of the formal system.

What is checked (Lean core only, no Mathlib, no `Classical.choice`):
* the axioms Provenance (P) and Generation (G), with Determination (D) carried by
  Lean predicates, have a model (`Tr`), so they are consistent relative to Lean;
* any two models of (P) and (G) are uniquely isomorphic (categoricity);
* the five pre-closure operations (composition, decomposition, interaction, primitive
  division, coupling) are non-commutative, nowhere associative, nowhere distributive,
  and decomposition and primitive division erase nothing;
* the shadow map obeys Laws A and B, and closure is unique ("the laws come together");
* a closure that identifies two depths is periodic from there on;
* decomposition closes to subtraction: the closure of the signed sector is unique and its
  classes are the integers;
* no map from depths to transformations turns addition into composition.
-/
namespace RMF

/-- The five operations. -/
inductive Op where
  | comp | decomp | inter | pdiv | coup

/-- Transformations of the formal record: three generators, five free operations. -/
inductive Tr where
  | iota | s | t
  | op (o : Op) (a b : Tr)

@[match_pattern] abbrev Tr.comp (a b : Tr) : Tr := .op .comp a b
@[match_pattern] abbrev Tr.decomp (a b : Tr) : Tr := .op .decomp a b
@[match_pattern] abbrev Tr.inter (a b : Tr) : Tr := .op .inter a b
@[match_pattern] abbrev Tr.pdiv (a b : Tr) : Tr := .op .pdiv a b

/-- The axioms (P) and (G) for a carrier `T`. (D) is comprehension for predicates `T → Prop`. -/
class System (T : Type) where
  iota : T
  s : T
  t : T
  op : Op → T → T → T
  iota_ne_s : iota ≠ s
  iota_ne_t : iota ≠ t
  s_ne_t : s ≠ t
  op_inj : ∀ o o' a b c d, op o a b = op o' c d → o = o' ∧ a = c ∧ b = d
  op_ne_gen : ∀ o a b, op o a b ≠ iota ∧ op o a b ≠ s ∧ op o a b ≠ t
  generation : ∀ X : T → Prop, X iota → X s → X t →
    (∀ o a b, X a → X b → X (op o a b)) → ∀ a, X a

/-- Consistency: the free record is a model. -/
instance model : System Tr where
  iota := .iota
  s := .s
  t := .t
  op := .op
  iota_ne_s := by intro h; cases h
  iota_ne_t := by intro h; cases h
  s_ne_t := by intro h; cases h
  op_inj := by intro o o' a b c d h; cases h; exact ⟨rfl, rfl, rfl⟩
  op_ne_gen := by intro o a b; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  generation := by
    intro X h0 h1 h2 h a
    induction a with
    | iota => exact h0
    | s => exact h1
    | t => exact h2
    | op o a b iha ihb => exact h o a b iha ihb

section Preclosure
variable {T : Type} [S : System T]
open RMF.System

/-- No transformation is a part of itself: left part. -/
theorem op_ne_left (o : Op) (x : T) : ∀ b, op o x b ≠ x := by
  refine generation (fun x => ∀ b, op o x b ≠ x) ?_ ?_ ?_ ?_ x
  · intro b; exact (op_ne_gen _ _ _).1
  · intro b; exact (op_ne_gen _ _ _).2.1
  · intro b; exact (op_ne_gen _ _ _).2.2
  · intro o' a c iha _ b h
    have e := op_inj _ _ _ _ _ _ h
    cases e.1; exact iha c e.2.1

/-- No transformation is a part of itself: right part. -/
theorem op_ne_right (o : Op) (x : T) : ∀ a, op o a x ≠ x := by
  refine generation (fun x => ∀ a, op o a x ≠ x) ?_ ?_ ?_ ?_ x
  · intro b; exact (op_ne_gen _ _ _).1
  · intro b; exact (op_ne_gen _ _ _).2.1
  · intro b; exact (op_ne_gen _ _ _).2.2
  · intro o' a c _ ihc b h
    have e := op_inj _ _ _ _ _ _ h
    cases e.1; exact ihc a e.2.2

/-- No transformation is the left part of its own left part. -/
theorem op_op_ne_left (o o' : Op) (x : T) : ∀ b c, op o (op o' x b) c ≠ x := by
  refine generation (fun x => ∀ o o' b c, op o (op o' x b) c ≠ x) ?_ ?_ ?_ ?_ x o o'
  · intro _ _ _ _; exact (op_ne_gen _ _ _).1
  · intro _ _ _ _; exact (op_ne_gen _ _ _).2.1
  · intro _ _ _ _; exact (op_ne_gen _ _ _).2.2
  · intro p u v ihu _ o o' b c h
    have e := (op_inj _ _ _ _ _ _ h).2.1
    exact ihu o' p v b e

/-- Every operation commutes only on equal arguments. -/
theorem comm_iff (o : Op) (a b : T) : op o a b = op o b a ↔ a = b :=
  ⟨fun h => (op_inj _ _ _ _ _ _ h).2.1, fun h => by subst h; rfl⟩

/-- Every operation is nowhere associative. -/
theorem nowhere_assoc (o : Op) (a b c : T) : op o (op o a b) c ≠ op o a (op o b c) :=
  fun h => op_ne_left o a b (op_inj _ _ _ _ _ _ h).2.1

/-- No operation distributes over another one anywhere, on the left ... -/
theorem nowhere_left_distrib {o o' : Op} (ne : o ≠ o') (a b c : T) :
    op o a (op o' b c) ≠ op o' (op o a b) (op o a c) :=
  fun h => ne (op_inj _ _ _ _ _ _ h).1

/-- ... or on the right. -/
theorem nowhere_right_distrib {o o' : Op} (ne : o ≠ o') (a b c : T) :
    op o (op o' a b) c ≠ op o' (op o a c) (op o b c) :=
  fun h => ne (op_inj _ _ _ _ _ _ h).1

/-- No operation distributes over itself anywhere. -/
theorem nowhere_self_distrib (o : Op) (a b c : T) :
    op o a (op o b c) ≠ op o (op o a b) (op o a c) ∧
    op o (op o a b) c ≠ op o (op o a c) (op o b c) :=
  ⟨fun h => op_ne_left o a b (op_inj _ _ _ _ _ _ h).2.1.symm,
   fun h => op_ne_right o c b (op_inj _ _ _ _ _ _ h).2.2.symm⟩

/-- The null transformation is nowhere neutral. -/
theorem null_not_neutral (o : Op) (a : T) : op o a iota ≠ a ∧ op o iota a ≠ a :=
  ⟨op_ne_left o a _, op_ne_right o a _⟩

/-- Decomposition and primitive division erase nothing. -/
theorem undoing_erases_nothing (a b : T) :
    op .decomp (op .comp a b) b ≠ a ∧ op .comp (op .decomp a b) b ≠ a ∧
    op .decomp a a ≠ iota ∧
    op .pdiv (op .inter a b) b ≠ a ∧ op .inter (op .pdiv a b) b ≠ a ∧
    op .pdiv a a ≠ op .comp t s :=
  ⟨op_op_ne_left _ _ _ _ _, op_op_ne_left _ _ _ _ _, (op_ne_gen _ _ _).1,
   op_op_ne_left _ _ _ _ _, op_op_ne_left _ _ _ _ _,
   fun h => by have := (op_inj _ _ _ _ _ _ h).1; cases this⟩
end Preclosure

section Categoricity
variable {T : Type} [S : System T]
open RMF.System

/-- The reading of a record in any model. -/
def read : Tr → T
  | .iota => iota
  | .s => s
  | .t => t
  | .op o a b => op o (read a) (read b)

theorem read_inj : ∀ a b : Tr, (read a : T) = read b → a = b := by
  intro a
  induction a with
  | iota =>
    intro b h
    cases b with
    | iota => rfl
    | s => exact absurd h iota_ne_s
    | t => exact absurd h iota_ne_t
    | op _ _ _ => exact absurd h.symm (op_ne_gen _ _ _).1
  | s =>
    intro b h
    cases b with
    | iota => exact absurd h.symm iota_ne_s
    | s => rfl
    | t => exact absurd h s_ne_t
    | op _ _ _ => exact absurd h.symm (op_ne_gen _ _ _).2.1
  | t =>
    intro b h
    cases b with
    | iota => exact absurd h.symm iota_ne_t
    | s => exact absurd h.symm s_ne_t
    | t => rfl
    | op _ _ _ => exact absurd h.symm (op_ne_gen _ _ _).2.2
  | op o a₁ a₂ ih₁ ih₂ =>
    intro b h
    cases b with
    | iota => exact absurd h (op_ne_gen _ _ _).1
    | s => exact absurd h (op_ne_gen _ _ _).2.1
    | t => exact absurd h (op_ne_gen _ _ _).2.2
    | op o' b₁ b₂ =>
      have e := op_inj _ _ _ _ _ _ h
      rw [e.1, ih₁ b₁ e.2.1, ih₂ b₂ e.2.2]

theorem read_surj : ∀ x : T, ∃ a : Tr, read a = x := by
  refine generation (fun x => ∃ a : Tr, read a = x) ⟨.iota, rfl⟩ ⟨.s, rfl⟩ ⟨.t, rfl⟩ ?_
  rintro o _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨.op o a b, rfl⟩
end Categoricity

/-! ### Arithmetic at closure -/

/-- The counting step: first the turn, then the fold. -/
def g : Tr := .comp .t .s

/-- The arithmetic sector: generated by the null transformation and the counting step. -/
inductive Ar : Tr → Prop where
  | iota : Ar .iota
  | g : Ar g
  | comp {a b} : Ar a → Ar b → Ar (.comp a b)
  | inter {a b} : Ar a → Ar b → Ar (.inter a b)

theorem not_Ar_t : ¬ Ar .t := by intro h; cases h
theorem not_Ar_s : ¬ Ar .s := by intro h; cases h

/-- Depth records: iterates of the counting step on the null transformation. -/
def rec' : Nat → Tr
  | 0 => .iota
  | n + 1 => .comp g (rec' n)

theorem Ar_rec : ∀ n, Ar (rec' n)
  | 0 => .iota
  | n + 1 => .comp .g (Ar_rec n)

/-- The shadow map (its value outside the sector is irrelevant and set to 0). -/
def shadow : Tr → Nat
  | .comp .t .s => 1
  | .comp a b => shadow a + shadow b
  | .inter a b => shadow a * shadow b
  | _ => 0

theorem shadow_g : shadow g = 1 := rfl

/-- Law A. -/
theorem lawA {a b : Tr} (ha : Ar a) : shadow (.comp a b) = shadow a + shadow b := by
  cases ha <;> cases b <;> rfl

/-- Law B. -/
theorem lawB (a b : Tr) : shadow (.inter a b) = shadow a * shadow b := by
  cases a <;> cases b <;> rfl

theorem shadow_rec : ∀ n, shadow (rec' n) = n
  | 0 => rfl
  | n + 1 => by
    show shadow (.comp g (rec' n)) = n + 1
    rw [lawA .g, shadow_g, shadow_rec n, Nat.add_comm]

/-- A closure: a congruence on the sector with neutral null, associative composition,
persistence, and distribution on one side. -/
structure Closure (E : Tr → Tr → Prop) : Prop where
  refl : ∀ {a}, Ar a → E a a
  symm : ∀ {a b}, E a b → E b a
  trans : ∀ {a b c}, E a b → E b c → E a c
  comp : ∀ {a a' b b'}, E a a' → E b b' → E (.comp a b) (.comp a' b')
  inter : ∀ {a a' b b'}, E a a' → E b b' → E (.inter a b) (.inter a' b')
  null_left : ∀ {a}, Ar a → E (.comp .iota a) a
  null_right : ∀ {a}, Ar a → E (.comp a .iota) a
  assoc : ∀ {a b c}, Ar a → Ar b → Ar c → E (.comp (.comp a b) c) (.comp a (.comp b c))
  persist : ∀ {a}, Ar a → E (.inter g a) a
  null_inter : ∀ {a}, Ar a → E (.inter .iota a) .iota
  distrib : ∀ {a b c}, Ar a → Ar b → Ar c →
    E (.inter (.comp a b) c) (.comp (.inter a c) (.inter b c))

variable {E : Tr → Tr → Prop}

theorem Closure.add (h : Closure E) (n : Nat) : ∀ m, E (.comp (rec' m) (rec' n)) (rec' (m + n))
  | 0 => by rw [Nat.zero_add]; exact h.null_left (Ar_rec n)
  | m + 1 => by
    rw [Nat.succ_add]
    exact h.trans (h.assoc .g (Ar_rec m) (Ar_rec n)) (h.comp (h.refl .g) (h.add n m))

theorem Closure.mul (h : Closure E) (n : Nat) : ∀ m, E (.inter (rec' m) (rec' n)) (rec' (m * n))
  | 0 => by rw [Nat.zero_mul]; exact h.null_inter (Ar_rec n)
  | m + 1 => by
    rw [Nat.succ_mul, Nat.add_comm (m * n) n]
    exact h.trans (h.distrib .g (Ar_rec m) (Ar_rec n))
      (h.trans (h.comp (h.persist (Ar_rec n)) (h.mul n m)) (h.add (m * n) n))

/-- Every transformation of the sector closes onto its depth record. -/
theorem Closure.to_rec (h : Closure E) {a : Tr} (ha : Ar a) : E a (rec' (shadow a)) := by
  induction ha with
  | iota => exact h.refl .iota
  | g => exact h.symm (h.null_right .g)
  | @comp a b ha hb iha ihb =>
    rw [lawA ha]; exact h.trans (h.comp iha ihb) (h.add _ _)
  | @inter a b ha hb iha ihb =>
    rw [lawB]; exact h.trans (h.inter iha ihb) (h.mul _ _)

/-- Equality of shadows is a closure. -/
theorem shadow_closure :
    Closure (fun a b => Ar a ∧ Ar b ∧ shadow a = shadow b) where
  refl ha := ⟨ha, ha, rfl⟩
  symm h := ⟨h.2.1, h.1, h.2.2.symm⟩
  trans h k := ⟨h.1, k.2.1, h.2.2.trans k.2.2⟩
  comp h k := ⟨.comp h.1 k.1, .comp h.2.1 k.2.1, by rw [lawA h.1, lawA h.2.1, h.2.2, k.2.2]⟩
  inter h k := ⟨.inter h.1 k.1, .inter h.2.1 k.2.1, by rw [lawB, lawB, h.2.2, k.2.2]⟩
  null_left ha := ⟨.comp .iota ha, ha, by rw [lawA .iota]; exact Nat.zero_add _⟩
  null_right ha := ⟨.comp ha .iota, ha, by rw [lawA ha]; rfl⟩
  assoc ha hb hc := ⟨.comp (.comp ha hb) hc, .comp ha (.comp hb hc), by
    rw [lawA (.comp ha hb), lawA ha, lawA ha, lawA hb, Nat.add_assoc]⟩
  persist ha := ⟨.inter .g ha, ha, by rw [lawB, shadow_g, Nat.one_mul]⟩
  null_inter ha := ⟨.inter .iota ha, .iota, by rw [lawB]; exact Nat.zero_mul _⟩
  distrib ha hb hc := ⟨.inter (.comp ha hb) hc, .comp (.inter ha hc) (.inter hb hc), by
    rw [lawB, lawA ha, lawA (.inter ha hc), lawB, lawB, Nat.add_mul]⟩

/-- Uniqueness of closure: the equality of shadows is the least closure. -/
theorem closure_least (h : Closure E) {a b : Tr} (ha : Ar a) (hb : Ar b)
    (hs : shadow a = shadow b) : E a b :=
  h.trans (h.to_rec ha) (h.symm (hs ▸ h.to_rec hb))

/-- The laws come together: in every closure, composition and interaction are commutative,
interaction is associative, and it distributes on the other side. -/
theorem laws_together (h : Closure E) {a b c : Tr} (ha : Ar a) (hb : Ar b) (hc : Ar c) :
    E (.comp a b) (.comp b a) ∧ E (.inter a b) (.inter b a) ∧
    E (.inter (.inter a b) c) (.inter a (.inter b c)) ∧
    E (.inter a (.comp b c)) (.comp (.inter a b) (.inter a c)) := by
  refine ⟨closure_least h (.comp ha hb) (.comp hb ha) ?_,
    closure_least h (.inter ha hb) (.inter hb ha) ?_,
    closure_least h (.inter (.inter ha hb) hc) (.inter ha (.inter hb hc)) ?_,
    closure_least h (.inter ha (.comp hb hc)) (.comp (.inter ha hb) (.inter ha hc)) ?_⟩
  · rw [lawA ha, lawA hb, Nat.add_comm]
  · rw [lawB, lawB, Nat.mul_comm]
  · rw [lawB, lawB, lawB, lawB, Nat.mul_assoc]
  · rw [lawB, lawA hb, lawA (.inter ha hb), lawB, lawB, Nat.mul_add]

/-- A closure that identifies two depths is periodic from there on, so enumeration ends. -/
theorem closure_periodic (h : Closure E) {m k : Nat} (hmk : E (rec' m) (rec' (m + k))) :
    ∀ j, E (rec' (m + j)) (rec' (m + j + k))
  | 0 => hmk
  | j + 1 => by
    have ih := closure_periodic h hmk j
    have e : m + (j + 1) + k = (m + j + k) + 1 := Nat.succ_add (m + j) k
    rw [e]
    exact h.comp (h.refl .g) ih

/-! ### Decomposition closes to subtraction -/

/-- The signed sector: composition, decomposition and interaction. -/
inductive Sg : Tr → Prop where
  | iota : Sg .iota
  | g : Sg g
  | comp {a b} : Sg a → Sg b → Sg (.comp a b)
  | decomp {a b} : Sg a → Sg b → Sg (.decomp a b)
  | inter {a b} : Sg a → Sg b → Sg (.inter a b)

theorem not_Sg_t : ¬ Sg .t := by intro h; cases h

theorem Ar.toSg {a : Tr} (h : Ar a) : Sg a := by
  induction h with
  | iota => exact .iota
  | g => exact .g
  | comp _ _ ha hb => exact .comp ha hb
  | inter _ _ ha hb => exact .inter ha hb

/-- The integer shadow. -/
def shadowZ : Tr → Int
  | .comp .t .s => 1
  | .comp a b => shadowZ a + shadowZ b
  | .decomp a b => shadowZ a - shadowZ b
  | .inter a b => shadowZ a * shadowZ b
  | _ => 0

theorem shadowZ_g : shadowZ g = 1 := rfl
theorem lawAZ {a b : Tr} (ha : Sg a) : shadowZ (.comp a b) = shadowZ a + shadowZ b := by
  cases ha <;> cases b <;> rfl
theorem lawS (a b : Tr) : shadowZ (.decomp a b) = shadowZ a - shadowZ b := by
  cases a <;> cases b <;> rfl
theorem lawBZ (a b : Tr) : shadowZ (.inter a b) = shadowZ a * shadowZ b := by
  cases a <;> cases b <;> rfl

/-- A closure of the signed sector: conditions (C0)-(C5). -/
structure ClosureZ (E : Tr → Tr → Prop) : Prop where
  refl : ∀ {a}, Sg a → E a a
  symm : ∀ {a b}, E a b → E b a
  trans : ∀ {a b c}, E a b → E b c → E a c
  comp : ∀ {a a' b b'}, E a a' → E b b' → E (.comp a b) (.comp a' b')
  decomp : ∀ {a a' b b'}, E a a' → E b b' → E (.decomp a b) (.decomp a' b')
  inter : ∀ {a a' b b'}, E a a' → E b b' → E (.inter a b) (.inter a' b')
  null_left : ∀ {a}, Sg a → E (.comp .iota a) a
  null_right : ∀ {a}, Sg a → E (.comp a .iota) a
  assoc : ∀ {a b c}, Sg a → Sg b → Sg c → E (.comp (.comp a b) c) (.comp a (.comp b c))
  persist : ∀ {a}, Sg a → E (.inter g a) a
  null_inter : ∀ {a}, Sg a → E (.inter .iota a) .iota
  distrib : ∀ {a b c}, Sg a → Sg b → Sg c →
    E (.inter (.comp a b) c) (.comp (.inter a c) (.inter b c))
  undo_right : ∀ {a b}, Sg a → Sg b → E (.decomp (.comp a b) b) a
  undo_left : ∀ {a b}, Sg a → Sg b → E (.decomp (.comp a b) a) b
  redo : ∀ {a b}, Sg a → Sg b → E (.comp (.decomp a b) b) a

/-- Equality of integer shadows is a closure of the signed sector. -/
theorem shadowZ_closure :
    ClosureZ (fun a b => Sg a ∧ Sg b ∧ shadowZ a = shadowZ b) where
  refl ha := ⟨ha, ha, rfl⟩
  symm h := ⟨h.2.1, h.1, h.2.2.symm⟩
  trans h k := ⟨h.1, k.2.1, h.2.2.trans k.2.2⟩
  comp h k := ⟨.comp h.1 k.1, .comp h.2.1 k.2.1, by rw [lawAZ h.1, lawAZ h.2.1, h.2.2, k.2.2]⟩
  decomp h k := ⟨.decomp h.1 k.1, .decomp h.2.1 k.2.1, by rw [lawS, lawS, h.2.2, k.2.2]⟩
  inter h k := ⟨.inter h.1 k.1, .inter h.2.1 k.2.1, by rw [lawBZ, lawBZ, h.2.2, k.2.2]⟩
  null_left ha := ⟨.comp .iota ha, ha, by rw [lawAZ .iota]; exact Int.zero_add _⟩
  null_right ha := ⟨.comp ha .iota, ha, by rw [lawAZ ha]; exact Int.add_zero _⟩
  assoc ha hb hc := ⟨.comp (.comp ha hb) hc, .comp ha (.comp hb hc), by
    rw [lawAZ (.comp ha hb), lawAZ ha, lawAZ ha, lawAZ hb, Int.add_assoc]⟩
  persist ha := ⟨.inter .g ha, ha, by rw [lawBZ, shadowZ_g, Int.one_mul]⟩
  null_inter ha := ⟨.inter .iota ha, .iota, by rw [lawBZ]; exact Int.zero_mul _⟩
  distrib ha hb hc := ⟨.inter (.comp ha hb) hc, .comp (.inter ha hc) (.inter hb hc), by
    rw [lawBZ, lawAZ ha, lawAZ (.inter ha hc), lawBZ, lawBZ, Int.add_mul]⟩
  undo_right ha hb := ⟨.decomp (.comp ha hb) hb, ha, by
    rw [lawS, lawAZ ha, Int.add_sub_cancel]⟩
  undo_left ha hb := ⟨.decomp (.comp ha hb) ha, hb, by
    rw [lawS, lawAZ ha, Int.add_comm, Int.add_sub_cancel]⟩
  redo ha hb := ⟨.comp (.decomp ha hb) hb, ha, by
    rw [lawAZ (.decomp ha hb), lawS, Int.sub_add_cancel]⟩

namespace ClosureZ
variable (h : ClosureZ E)
include h

/-- Right cancellation. -/
theorem cancel {a b c : Tr} (ha : Sg a) (hb : Sg b) (hc : Sg c)
    (e : E (.comp a c) (.comp b c)) : E a b :=
  h.trans (h.symm (h.undo_right ha hc)) (h.trans (h.decomp e (h.refl hc)) (h.undo_right hb hc))

/-- Composition is commutative in every closure of the signed sector. -/
theorem comm {a b : Tr} (ha : Sg a) (hb : Sg b) : E (.comp a b) (.comp b a) :=
  h.trans (h.symm (h.redo (.comp ha hb) ha)) (h.comp (h.undo_left ha hb) (h.refl ha))

/-- A decomposition is characterised by what restores it. -/
theorem eq_decomp {x a b : Tr} (hx : Sg x) (ha : Sg a) (hb : Sg b)
    (e : E (.comp x b) a) : E x (.decomp a b) :=
  h.cancel hx (.decomp ha hb) hb (h.trans e (h.symm (h.redo ha hb)))

/-- (a b)(c d) = (a c)(b d) up to closure. -/
theorem swap {a b c d : Tr} (ha : Sg a) (hb : Sg b) (hc : Sg c) (hd : Sg d) :
    E (.comp (.comp a b) (.comp c d)) (.comp (.comp a c) (.comp b d)) := by
  refine h.trans (h.assoc ha hb (.comp hc hd)) (h.trans ?_ (h.symm (h.assoc ha hc (.comp hb hd))))
  refine h.comp (h.refl ha) ?_
  exact h.trans (h.symm (h.assoc hb hc hd))
    (h.trans (h.comp (h.comm hb hc) (h.refl hd)) (h.assoc hc hb hd))

/-- Interaction distributes over decomposition on the same side. -/
theorem distrib_decomp {a b c : Tr} (ha : Sg a) (hb : Sg b) (hc : Sg c) :
    E (.inter (.decomp a b) c) (.decomp (.inter a c) (.inter b c)) :=
  h.eq_decomp (.inter (.decomp ha hb) hc) (.inter ha hc) (.inter hb hc)
    (h.trans (h.symm (h.distrib (.decomp ha hb) hb hc)) (h.inter (h.redo ha hb) (h.refl hc)))

/-- Every closure of the signed sector restricts to a closure on the depth records. -/
theorem add (n : Nat) : ∀ m, E (.comp (rec' m) (rec' n)) (rec' (m + n))
  | 0 => by rw [Nat.zero_add]; exact h.null_left (Ar_rec n).toSg
  | m + 1 => by
    rw [Nat.succ_add]
    exact h.trans (h.assoc .g (Ar_rec m).toSg (Ar_rec n).toSg)
      (h.comp (h.refl .g) (add n m))
end ClosureZ

/-- The signed depth record of performed depth `p` and undone depth `n`. -/
def sg (p n : Nat) : Tr := .decomp (rec' p) (rec' n)
theorem Sg_sg (p n : Nat) : Sg (sg p n) := .decomp (Ar_rec p).toSg (Ar_rec n).toSg

theorem shadowZ_rec : ∀ n, shadowZ (rec' n) = n
  | 0 => rfl
  | n + 1 => by
    show shadowZ (.comp g (rec' n)) = _
    rw [lawAZ .g, shadowZ_g, shadowZ_rec n, Int.add_comm]; rfl

theorem shadowZ_sg (p n : Nat) : shadowZ (sg p n) = (p : Int) - n := by
  show shadowZ (.decomp _ _) = _
  rw [lawS, shadowZ_rec, shadowZ_rec]

namespace ClosureZ
variable (h : ClosureZ E)
include h

theorem sg_add (p n p' n' : Nat) :
    E (.comp (sg p n) (sg p' n')) (sg (p + p') (n + n')) := by
  have R := fun k => (Ar_rec k).toSg
  refine h.eq_decomp (.comp (Sg_sg _ _) (Sg_sg _ _)) (R _) (R _) ?_
  refine h.trans (h.comp (h.refl (.comp (Sg_sg _ _) (Sg_sg _ _))) (h.symm (h.add n' n))) ?_
  refine h.trans (h.swap (Sg_sg _ _) (Sg_sg _ _) (R n) (R n')) ?_
  exact h.trans (h.comp (h.redo (R p) (R n)) (h.redo (R p') (R n'))) (h.add p' p)

theorem sg_sub (p n p' n' : Nat) :
    E (.decomp (sg p n) (sg p' n')) (sg (p + n') (n + p')) := by
  have R := fun k => (Ar_rec k).toSg
  refine h.symm (h.eq_decomp (Sg_sg _ _) (Sg_sg _ _) (Sg_sg _ _) ?_)
  refine h.trans (h.sg_add _ _ _ _) ?_
  -- (p + n' + p') - (n + p' + n') closes onto p - n
  refine h.symm (h.eq_decomp (Sg_sg _ _) (R _) (R _) ?_)
  have e1 : n + p' + n' = n + (n' + p') := by
    rw [Nat.add_assoc, Nat.add_comm p' n']
  have e2 : p + n' + p' = p + (n' + p') := Nat.add_assoc _ _ _
  rw [e1, e2]
  refine h.trans (h.comp (h.refl (Sg_sg _ _)) (h.symm (h.add (n' + p') n))) ?_
  refine h.trans (h.symm (h.assoc (Sg_sg _ _) (R n) (R (n' + p')))) ?_
  exact h.trans (h.comp (h.redo (R p) (R n)) (h.refl (R _))) (h.add _ _)

/-- Two signed records with the same integer shadow are identified by every closure. -/
theorem sg_eq {p n p' n' : Nat} (e : p + n' = p' + n) : E (sg p n) (sg p' n') := by
  have R := fun k => (Ar_rec k).toSg
  refine h.eq_decomp (Sg_sg _ _) (R _) (R _) ?_
  refine h.cancel (.comp (Sg_sg _ _) (R n')) (R p') (R n) ?_
  refine h.trans (h.assoc (Sg_sg _ _) (R n') (R n)) ?_
  refine h.trans (h.comp (h.refl (Sg_sg _ _)) (h.comm (R n') (R n))) ?_
  refine h.trans (h.symm (h.assoc (Sg_sg _ _) (R n) (R n'))) ?_
  refine h.trans (h.comp (h.redo (R p) (R n)) (h.refl (R n'))) ?_
  exact h.trans (h.add _ _) (e ▸ h.symm (h.add n p'))

/-- A depth record acting on a signed record. -/
theorem rec_mul (p n : Nat) : ∀ m, E (.inter (rec' m) (sg p n)) (sg (m * p) (m * n))
  | 0 => by
    rw [Nat.zero_mul, Nat.zero_mul]
    exact h.trans (h.null_inter (Sg_sg _ _))
      (h.eq_decomp .iota .iota .iota (h.null_left .iota))
  | m + 1 => by
    rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm (m * p), Nat.add_comm (m * n)]
    exact h.trans (h.distrib .g (Ar_rec m).toSg (Sg_sg _ _))
      (h.trans (h.comp (h.persist (Sg_sg _ _)) (rec_mul p n m)) (h.sg_add _ _ _ _))

/-- Every history of the signed sector closes onto a signed depth record. -/
theorem to_sg {a : Tr} (ha : Sg a) : ∃ p n, E a (sg p n) := by
  induction ha with
  | iota => exact ⟨0, 0, h.eq_decomp .iota .iota .iota (h.null_left .iota)⟩
  | g => exact ⟨1, 0, h.eq_decomp .g (Ar_rec 1).toSg .iota (h.refl (.comp .g .iota))⟩
  | comp _ _ iha ihb =>
    obtain ⟨p, n, e⟩ := iha; obtain ⟨p', n', e'⟩ := ihb
    exact ⟨_, _, h.trans (h.comp e e') (h.sg_add _ _ _ _)⟩
  | decomp _ _ iha ihb =>
    obtain ⟨p, n, e⟩ := iha; obtain ⟨p', n', e'⟩ := ihb
    exact ⟨_, _, h.trans (h.decomp e e') (h.sg_sub _ _ _ _)⟩
  | inter _ _ iha ihb =>
    obtain ⟨p, n, e⟩ := iha; obtain ⟨p', n', e'⟩ := ihb
    exact ⟨p * p' + n * n', p * n' + n * p', h.trans (h.inter e e') <| h.trans (h.distrib_decomp (Ar_rec p).toSg (Ar_rec n).toSg (Sg_sg _ _))
        (h.trans (h.decomp (h.rec_mul p' n' p) (h.rec_mul p' n' n)) (h.sg_sub _ _ _ _))⟩
end ClosureZ

/-- A closure and the shadow closure, taken together, are a closure. -/
theorem joint (h : ClosureZ E) :
    ClosureZ (fun a b => E a b ∧ Sg a ∧ Sg b ∧ shadowZ a = shadowZ b) where
  refl ha := ⟨h.refl ha, shadowZ_closure.refl ha⟩
  symm k := ⟨h.symm k.1, shadowZ_closure.symm k.2⟩
  trans k l := ⟨h.trans k.1 l.1, shadowZ_closure.trans k.2 l.2⟩
  comp k l := ⟨h.comp k.1 l.1, shadowZ_closure.comp k.2 l.2⟩
  decomp k l := ⟨h.decomp k.1 l.1, shadowZ_closure.decomp k.2 l.2⟩
  inter k l := ⟨h.inter k.1 l.1, shadowZ_closure.inter k.2 l.2⟩
  null_left a := ⟨h.null_left a, shadowZ_closure.null_left a⟩
  null_right a := ⟨h.null_right a, shadowZ_closure.null_right a⟩
  assoc a b c := ⟨h.assoc a b c, shadowZ_closure.assoc a b c⟩
  persist a := ⟨h.persist a, shadowZ_closure.persist a⟩
  null_inter a := ⟨h.null_inter a, shadowZ_closure.null_inter a⟩
  distrib a b c := ⟨h.distrib a b c, shadowZ_closure.distrib a b c⟩
  undo_right a b := ⟨h.undo_right a b, shadowZ_closure.undo_right a b⟩
  undo_left a b := ⟨h.undo_left a b, shadowZ_closure.undo_left a b⟩
  redo a b := ⟨h.redo a b, shadowZ_closure.redo a b⟩

/-- Uniqueness: equality of integer shadows is the least closure of the signed sector.
So the classes are the integers, and decomposition closes to subtraction (`lawS`). -/
theorem closureZ_least (h : ClosureZ E) {a b : Tr} (ha : Sg a) (hb : Sg b)
    (hs : shadowZ a = shadowZ b) : E a b := by
  obtain ⟨p, n, e⟩ := (joint h).to_sg ha
  obtain ⟨p', n', e'⟩ := (joint h).to_sg hb
  have q : (p : Int) - n = (p' : Int) - n' := by
    rw [← shadowZ_sg, ← shadowZ_sg, ← e.2.2.2, ← e'.2.2.2, hs]
  have q' : p + n' = p' + n := by
    apply Int.ofNat.inj
    show ((p + n' : Nat) : Int) = ((p' + n : Nat) : Int)
    rw [Int.natCast_add, Int.natCast_add]
    have : (p : Int) - n + (n + n') = (p' : Int) - n' + (n + n') := by rw [q]
    rw [← Int.add_assoc, Int.sub_add_cancel, Int.add_comm (n : Int) n', ← Int.add_assoc,
      Int.sub_add_cancel] at this
    exact this
  exact h.trans e.1 (h.trans (h.sg_eq q') (h.symm e'.1))

/-- Nothing in the Exterior acts back: no map from depths to transformations turns addition
into composition. -/
theorem no_return (τ : Nat → Tr) : ¬ ∀ m n, τ (m + n) = .comp (τ m) (τ n) := by
  intro h
  exact op_ne_left (T := Tr) .comp (τ 0) (τ 0) (h 0 0).symm

/-- Not even on positive depths. -/
theorem no_return_pos (τ : Nat → Tr) : ¬ ∀ m n, 0 < m → 0 < n → τ (m + n) = .comp (τ m) (τ n) := by
  intro h
  have h12 := h 1 2 (Nat.succ_pos 0) (Nat.succ_pos 1)
  have h21 := h 2 1 (Nat.succ_pos 1) (Nat.succ_pos 0)
  have h11 := h 1 1 (Nat.succ_pos 0) (Nat.succ_pos 0)
  have e : Tr.comp (τ 1) (τ 2) = Tr.comp (τ 2) (τ 1) := h12.symm.trans h21
  have : τ 1 = τ 2 := by injection e
  exact op_ne_left (T := Tr) .comp (τ 1) (τ 1) (by rw [this] at h11 ⊢; exact h11.symm)

end RMF

#print axioms RMF.model
#print axioms RMF.read_inj
#print axioms RMF.read_surj
#print axioms RMF.nowhere_assoc
#print axioms RMF.nowhere_self_distrib
#print axioms RMF.undoing_erases_nothing
#print axioms RMF.closure_least
#print axioms RMF.laws_together
#print axioms RMF.closure_periodic
#print axioms RMF.shadowZ_closure
#print axioms RMF.closureZ_least
#print axioms RMF.no_return_pos
