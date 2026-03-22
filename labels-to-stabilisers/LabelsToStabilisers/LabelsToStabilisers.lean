/-
# From Labels to Stabilisers — Formalization

Formalization of the principle framework from "From Labels to Stabilisers" (Reynolds 2025).
Defines two principle constraints on grammatical kinds (robust projectibility and stability
under perturbation), a diagnostic vocabulary (thin clustering, fat clustering, zombie
categories), and the relationship between principle and constructive theories.
-/
import Mathlib

/-! ## Basic Setup

We work over arbitrary types for categories, items, properties, and perturbations.
A `GrammaticalSystem` bundles the membership and property-possession relations.
-/

/-- A grammatical system specifying which items belong to which categories
    and which items have which properties. -/
structure GrammaticalSystem (Category Item Property : Type) where
  /-- Whether an item belongs to a category -/
  member : Item → Category → Prop
  /-- Whether an item has a property -/
  has_property : Item → Property → Prop

variable {Category Item Property Perturbation : Type}

/-! ## Robust Projectibility

A category is *robustly projectible* with respect to a set of properties if membership
in the category predicts possession of the properties, up to a bounded number of
exceptions per property.
-/

/-- A category `C` is robustly projectible w.r.t. properties `props` with at most
    `threshold_count` exceptions per property: for each property in `props`, all members
    of `C` have that property except for at most `threshold_count` many. -/
def GrammaticalSystem.robustly_projectible [Fintype Item]
    (G : GrammaticalSystem Category Item Property)
    (C : Category) (props : Set Property) (threshold_count : ℕ) : Prop :=
  ∀ p ∈ props, ∃ (exceptions : Finset Item),
    exceptions.card ≤ threshold_count ∧
    ∀ x, G.member x C → x ∉ exceptions → G.has_property x p

/-- A category `C` is (strongly) projectible if membership perfectly predicts all
    properties in `props`. -/
def GrammaticalSystem.projectible
    (G : GrammaticalSystem Category Item Property)
    (C : Category) (props : Set Property) : Prop :=
  ∀ p ∈ props, ∀ x, G.member x C → G.has_property x p

/-! ## Stability Under Perturbation

A category is *stable* if applying any perturbation preserves membership for a
designated core set of items.
-/

/-- A category `C` is stable under perturbation with respect to a core set of items:
    for every perturbation, core items' membership is preserved. -/
def GrammaticalSystem.stable
    (G : GrammaticalSystem Category Item Property)
    (C : Category) (core : Set Item)
    (perturb : Perturbation → Category → Category) : Prop :=
  ∀ pert : Perturbation, ∀ x ∈ core,
    G.member x C ↔ G.member x (perturb pert C)

/-! ## Diagnostic Vocabulary -/

/-- Thin clustering: properties don't co-occur reliably. The category fails to be
    robustly projectible. -/
def GrammaticalSystem.thin_clustering [Fintype Item]
    (G : GrammaticalSystem Category Item Property)
    (C : Category) (props : Set Property) (threshold_count : ℕ) : Prop :=
  ¬ G.robustly_projectible C props threshold_count

/-- Fat clustering (Simpson's paradox): the category lumps together items from
    subcategories that are individually projectible, but the union category is not.
    The subcategories partition the category's membership. -/
def GrammaticalSystem.fat_clustering [Fintype Item]
    (G : GrammaticalSystem Category Item Property)
    (C : Category) (subs : Set Category) (props : Set Property)
    (threshold_count : ℕ) : Prop :=
  (∀ S ∈ subs, G.robustly_projectible S props threshold_count) ∧
  ¬ G.robustly_projectible C props threshold_count ∧
  (∀ x, G.member x C ↔ ∃ S ∈ subs, G.member x S)

/-- A zombie category persists through institutional inertia: it is not stable under
    perturbation but is institutionally persistent (modelled as an abstract predicate). -/
def GrammaticalSystem.zombie
    (G : GrammaticalSystem Category Item Property)
    (C : Category) (core : Set Item)
    (perturb : Perturbation → Category → Category)
    (institutional_persistence : Category → Prop) : Prop :=
  ¬ G.stable C core perturb ∧ institutional_persistence C

/-! ## Principle vs Constructive Theories -/

/-- A principle theory states constraints that every robust category must satisfy,
    without specifying mechanisms. -/
structure PrincipleTheory (Category : Type) where
  /-- The set of constraints on categories -/
  constraints : Set (Category → Prop)

/-- A constructive theory derives constraints from elementary parts and dynamics. -/
structure ConstructiveTheory (Category : Type) where
  /-- The type of elementary parts -/
  Parts : Type
  /-- The configuration space -/
  ConfigSpace : Type
  /-- The dynamics on the configuration space -/
  dynamics : ConfigSpace → ConfigSpace
  /-- The constraints that emerge from the dynamics -/
  derived_constraints : Set (Category → Prop)

/-- A constructive theory subsumes a principle theory if every principle constraint
    is among the derived constraints. -/
def ConstructiveTheory.subsumes
    (ct : ConstructiveTheory Category) (pt : PrincipleTheory Category) : Prop :=
  pt.constraints ⊆ ct.derived_constraints

/-! ## Theorems -/

/-! ### T1: Projectibility and stability are independent -/

/-
PROBLEM
There exists a system with a category that is projectible but not stable.
    Uses `Bool` as the category type so perturbation can map to a distinct category.

PROVIDED SOLUTION
Construct G with Category=Bool, Item=Unit, Property=Unit. Let member () true = True, member () false = False, has_property () () = True. Then projectible true Set.univ holds (the only item () is a member and has the only property). For instability, let core = Set.univ, perturb () true = false. Then stable requires member () true ↔ member () (perturb () true) = True ↔ False, which fails. Use exact! / refine ⟨⟨fun _ c => c = true, fun _ _ => True⟩, Set.univ, fun _ c => !c, ?_, ?_⟩ and unfold definitions.
-/
theorem T1a_projectible_not_stable :
    ∃ (G : GrammaticalSystem Bool Unit Unit)
      (core : Set Unit)
      (perturb : Unit → Bool → Bool),
      G.projectible true (Set.univ) ∧ ¬ G.stable true core perturb := by
  unfold GrammaticalSystem.projectible GrammaticalSystem.stable;
  refine' ⟨ _, _, _, _, _ ⟩;
  refine' ⟨ fun _ _ => ‹_› = true, fun _ _ => True ⟩;
  exacts [ Set.univ, fun _ _ => Bool.false, by simp +decide, by simp +decide ]

/-
PROBLEM
There exists a system with a category that is stable but not projectible
    (a zombie-type scenario).

PROVIDED SOLUTION
Construct G with all Unit types. Let member () () = True, has_property () () = False. Then stable () Set.univ (fun _ _ => ()) holds trivially (perturb always returns (), so member x C ↔ member x (perturb pert C) is reflexive). But projectible () Set.univ fails because has_property () () is False. Use refine ⟨⟨fun _ _ => True, fun _ _ => False⟩, Set.univ, fun _ _ => (), ?_, ?_⟩ and unfold.
-/
theorem T1b_stable_not_projectible :
    ∃ (G : GrammaticalSystem Unit Unit Unit)
      (core : Set Unit)
      (perturb : Unit → Unit → Unit),
      G.stable () core perturb ∧ ¬ G.projectible () (Set.univ) := by
  use ⟨fun _ _ => True, fun _ _ => False⟩;
  unfold GrammaticalSystem.stable GrammaticalSystem.projectible; aesop;

/-! ### T2: Fat clustering implies subcategories exist -/

/-
PROBLEM
If fat clustering holds for a set of subcategories, then there are at least
    two subcategories (assuming the category has members and properties are nonempty).

PROVIDED SOLUTION
By contradiction. Suppose subs.card ≤ 1.

Case 1: subs is empty. Then hfat.2.2 says ∀ x, member x C ↔ ∃ S ∈ (∅ : Finset Category), member x S. The right side is always false (no S in empty set). So no x is a member of C, contradicting hmem.

Case 2: subs = {S} (singleton). Then hfat.2.2 says member x C ↔ member x S. And hfat.1 says robustly_projectible S props threshold_count. Since membership in C is equivalent to membership in S, robustly_projectible C props threshold_count holds (use the same exceptions, rewriting member via the equivalence). This contradicts hfat.2.1 (¬ robustly_projectible C).

The key step in case 2: from robustly_projectible S and (∀ x, member x C ↔ member x S), derive robustly_projectible C. For any p ∈ props, get exceptions for S, then for any x with member x C and x ∉ exceptions, we have member x S (by the equivalence), hence has_property x p.

For the card ≤ 1 case analysis on Finset, use Finset.card_le_one_iff or similar. Actually, use by_contra and show subs.card ≤ 1 leads to contradiction.

Actually, the simplest approach: assume ¬(1 < subs.card), so subs.card ≤ 1. Use Finset.card_le_one to get ∀ a b ∈ subs, a = b. If subs is empty, use hmem to get a member of C, apply hfat.2.2 to get ∃ S ∈ subs, member x S, contradicting subs being empty. If subs is nonempty with one element S, then member x C ↔ member x S for all x. Transfer robustly_projectible from S to C, contradicting hfat.2.1.
-/
theorem T2_fat_clustering_implies_subcategories [Fintype Item]
    (G : GrammaticalSystem Category Item Property)
    (C : Category) (subs : Finset Category) (props : Set Property)
    (threshold_count : ℕ)
    (hfat : G.fat_clustering C (↑subs) props threshold_count)
    (hmem : ∃ x, G.member x C)
    (hnonempty_props : props.Nonempty) :
    1 < subs.card := by
  by_contra h_contra;
  interval_cases _ : subs.card <;> simp_all +decide [ Set.Nonempty ];
  · cases hfat ; aesop;
  · obtain ⟨ S, hS ⟩ := Finset.card_eq_one.mp ‹_›; simp_all +decide [ GrammaticalSystem.fat_clustering ] ;
    exact hfat.2.1 ( fun p hp => by obtain ⟨ exceptions, hexceptions₁, hexceptions₂ ⟩ := hfat.1 p hp; exact ⟨ exceptions, hexceptions₁, fun x hx hx' => hexceptions₂ x ( by aesop ) hx' ⟩ )

/-! ### T3: Thin clustering implies failure of projectibility -/

/-
PROBLEM
Thin clustering (failure of robust projectibility with threshold 0) implies
    failure of strong projectibility, since strong projectibility implies robust
    projectibility with threshold 0.

PROVIDED SOLUTION
Assume projectible C props holds. Then for all p ∈ props and all x, member x C → has_property x p. This means robustly_projectible C props 0 holds: take exceptions = ∅ (card 0 ≤ 0) and the universal property follows. But thin_clustering says ¬ robustly_projectible C props 0, contradiction. Key: show projectible → robustly_projectible with threshold 0 by using ∅ as exceptions.
-/
theorem T3_thin_clustering_implies_not_projectible [Fintype Item]
    (G : GrammaticalSystem Category Item Property)
    (C : Category) (props : Set Property)
    (hthin : G.thin_clustering C props 0) :
    ¬ G.projectible C props := by
  -- Assume that G is projectible but not thin clustering.
  intro hprojectible
  have hrob : G.robustly_projectible C props 0 := by
    intro p hp; use ∅; aesop;
  exact hthin hrob

/-! ### T4: Zombie categories are not stable -/

/-
PROBLEM
A zombie category (by definition) is not stable under perturbation.

PROVIDED SOLUTION
Direct from the definition of zombie: hzombie.1 is exactly ¬ G.stable C core perturb.
-/
theorem T4_zombie_not_stable
    (G : GrammaticalSystem Category Item Property)
    (C : Category) (core : Set Item)
    (perturb : Perturbation → Category → Category)
    (ip : Category → Prop)
    (hzombie : G.zombie C core perturb ip) :
    ¬ G.stable C core perturb := by
  exact hzombie.1

/-! ### T5: A principle theory is weaker than a constructive theory -/

/-
PROBLEM
If a constructive theory subsumes a principle theory, then every principle
    constraint is derivable.

PROVIDED SOLUTION
Direct from the definition of subsumes: h is pt.constraints ⊆ ct.derived_constraints, which is exactly ∀ c ∈ pt.constraints, c ∈ ct.derived_constraints. Use exact h.
-/
theorem T5a_constructive_subsumes_principle
    (ct : ConstructiveTheory Category)
    (pt : PrincipleTheory Category)
    (h : ct.subsumes pt) :
    ∀ c ∈ pt.constraints, c ∈ ct.derived_constraints := by
  exact h

/-
PROBLEM
A principle theory can exist without any constructive theory subsuming it:
    there exist principle theories with constraints not in any given constructive
    theory's derived constraints.

PROVIDED SOLUTION
Construct pt with constraints = {fun _ => True}. It's nonempty. Construct ct with derived_constraints = ∅. Then ct.subsumes pt means {fun _ => True} ⊆ ∅ which is false. Use refine ⟨⟨{fun _ => True}⟩, ⟨fun _ => True, rfl⟩, ⟨Unit, Unit, id, ∅⟩, ?_⟩ and show the subset relation fails.
-/
theorem T5b_principle_without_constructive :
    ∃ (pt : PrincipleTheory Unit),
      pt.constraints.Nonempty ∧
      ∃ (ct : ConstructiveTheory Unit), ¬ ct.subsumes pt := by
  -- Consider the principle theory with constraints = {fun _ => True}.
  use ⟨{fun _ => True}⟩;
  refine' ⟨ _, _ ⟩;
  · exact ⟨ _, rfl ⟩;
  · refine' ⟨ ⟨ _, _, _, ∅ ⟩, _ ⟩ <;> norm_num [ ConstructiveTheory.subsumes ];
    exacts [ PUnit, PUnit, fun _ => PUnit.unit ]

/-! ### T6: The diagnostic vocabulary can overlap -/

/-
PROBLEM
The diagnostics (thin clustering, fat clustering, zombie) are **not** mutually
    exclusive in general: a category can simultaneously exhibit thin clustering and
    be a zombie. This shows the diagnostics have overlapping failure modes.

PROVIDED SOLUTION
Construct G with Category=Bool, Item=Bool, Property=Unit.
- member x true = True (all items in category true)
- member x false = True (all items in category false)
- has_property true () = True, has_property false () = False
- C = true

thin_clustering true Set.univ 0: robustly_projectible true Set.univ 0 would need for p=() an exceptions set with card ≤ 0 such that all members not in exceptions have the property. But member false true = True and has_property false () = False, and exceptions must be empty. So robustly_projectible fails, hence thin_clustering holds.

zombie true core perturb ip: Let core = Set.univ, perturb () true = false, ip = fun _ => True.
- ¬stable: stable requires ∀ x ∈ core, member x true ↔ member x (perturb () true) = member x true ↔ member x false. Since member is always True for both categories, this is True ↔ True which holds. So stable holds, and we can't get ¬stable.

Hmm, I need member to differ between categories. Let me try:
- member true true = True, member false true = True (both items in category true)
- member true false = True, member false false = False (only true-item in category false)
- has_property true () = True, has_property false () = False
- C = true, core = Set.univ, perturb () true = false

thin_clustering: For p=(), need exceptions with card ≤ 0 s.t. all members of true not in exceptions have property. member false true = True, has_property false () = False, exceptions = ∅, so false is a counterexample. So not robustly projectible, thin_clustering holds. ✓

¬stable: stable requires for pert=(), ∀ x ∈ Set.univ, member x true ↔ member x false.
- x = false: member false true = True ↔ member false false = False. This is False. So ¬stable. ✓

ip = fun _ => True, so institutional_persistence holds trivially. ✓
-/
theorem T6_diagnostics_overlap :
    ∃ (G : GrammaticalSystem Bool Bool Unit)
      (C : Bool)
      (core : Set Bool)
      (perturb : Unit → Bool → Bool)
      (ip : Bool → Prop),
      G.thin_clustering C (Set.univ) 0 ∧
      G.zombie C core perturb ip := by
  fconstructor;
  constructor;
  exact fun x y => x = Bool.true ∨ y = Bool.true;
  exact fun x y => x = Bool.true;
  refine' ⟨ Bool.true, _, _, _, _, _ ⟩ <;> norm_num [ GrammaticalSystem.zombie ];
  exact Set.univ;
  exact fun _ _ => Bool.false;
  exact fun _ => True;
  · unfold GrammaticalSystem.thin_clustering GrammaticalSystem.robustly_projectible; aesop;
  · unfold GrammaticalSystem.stable; aesop;

#print axioms T1a_projectible_not_stable
#print axioms T1b_stable_not_projectible
#print axioms T2_fat_clustering_implies_subcategories
#print axioms T3_thin_clustering_implies_not_projectible
#print axioms T4_zombie_not_stable
#print axioms T5a_constructive_subsumes_principle
#print axioms T5b_principle_without_constructive
#print axioms T6_diagnostics_overlap