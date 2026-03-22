/-
# Object-Level Mereology of Language

Formalization of the core framework from "Toward an Object-Level Mereology of Language"
(Reynolds 2025). This applies typed mereology to linguistic objects themselves, with
parthood indexed by lens, adjacency for interfaces, fusion for constructions, the
three-strata model, and double-fuzzy HPC realism.
-/
import Mathlib

/-! ## Core Types -/

/-- Strata of linguistic organization. -/
inductive Stratum where
  | expression_shape  -- membership tests (phonotactics, prosodic patterns)
  | operator          -- public update (clause type, polarity, tense)
  | payload           -- conceptual/indexical content (open to negotiation)
  deriving DecidableEq, Repr

/-- Failure types corresponding to perturbation of different strata. -/
inductive FailureType where
  | slip       -- stays within contrast system (expression-shape level)
  | jam        -- crashes after locally coherent assembly (operator level)
  | mis_track  -- preserves form, drifts in inference (payload level)
  deriving DecidableEq, Repr

/-- The failure profile maps each stratum to its characteristic failure type. -/
def failure_profile : Stratum → FailureType
  | .expression_shape => .slip
  | .operator         => .jam
  | .payload          => .mis_track

/-! ## Typed Mereological Framework -/

/-- A typed mereological framework for linguistic objects.
    Parthood is indexed by lens (projectibility regime). -/
structure MereologicalFramework where
  Entity : Type
  Lens : Type
  /-- Lens-indexed parthood relation. -/
  part_of : Lens → Entity → Entity → Prop
  /-- Adjacency relation: symmetric interaction without containment. -/
  adjac : Entity → Entity → Prop
  /-- Each entity belongs to at least one stratum. -/
  stratum_of : Entity → Set Stratum
  /-- Reflexivity of parthood per lens. -/
  part_of_refl : ∀ (L : Lens) (x : Entity), part_of L x x
  /-- Transitivity of parthood per lens. -/
  part_of_trans : ∀ (L : Lens) (x y z : Entity),
    part_of L x y → part_of L y z → part_of L x z
  /-- Antisymmetry of parthood per lens. -/
  part_of_antisymm : ∀ (L : Lens) (x y : Entity),
    part_of L x y → part_of L y x → x = y
  /-- Adjacency is symmetric. -/
  adjac_symm : ∀ (x y : Entity), adjac x y → adjac y x
  /-- Adjacency is irreflexive. -/
  adjac_irrefl : ∀ (x : Entity), ¬adjac x x

/-- Proper parthood: x is a proper part of y under lens L. -/
def MereologicalFramework.proper_part (M : MereologicalFramework)
    (L : M.Lens) (x y : M.Entity) : Prop :=
  M.part_of L x y ∧ x ≠ y

/-- Fusion of entities x and y under lens L with result fus. -/
structure Fusion (M : MereologicalFramework) (L : M.Lens) (x y fus : M.Entity) : Prop where
  contains_left : M.part_of L x fus
  contains_right : M.part_of L y fus
  least : ∀ w, M.part_of L x w → M.part_of L y w → M.part_of L fus w

/-- Predicate for being an HPC (homeostatic property cluster) kind.
    An entity is HPC if it has a nonempty cluster of parts across lenses. -/
def IsHPCKind (M : MereologicalFramework) (x : M.Entity) : Prop :=
  ∃ S : Set M.Entity, S.Nonempty ∧ ∀ p ∈ S, ∃ L, M.part_of L p x

/-- Double-fuzzy HPC: a whole that is an HPC kind whose parts are themselves HPC kinds. -/
structure DoubleFuzzyHPC (M : MereologicalFramework) where
  whole : M.Entity
  whole_is_hpc : IsHPCKind M whole
  parts : Set M.Entity
  parts_nonempty : parts.Nonempty
  parts_are_hpc : ∀ p ∈ parts, IsHPCKind M p
  parthood : ∀ p ∈ parts, ∃ L, M.part_of L p whole

/-! ## Concrete Model

We construct a small finite model to witness all consistency theorems.
The model has 8 entities and 3 lenses.

**Entities:**
- `seg1`, `seg2`: segmental phonological units
- `tone1`: a suprasegmental tonal unit (operator-type)
- `neg1`: a negation marker (operator-type, present in clause but not construction)
- `syll1`: a syllable
- `clause1`: a clause
- `constr1`: a construction (cross-lens fusion)
- `content1`: pure payload entity (conceptual content)

**Key parthood relationships:**
- Phonological lens: seg1, seg2 → syll1 → clause1, constr1
- Operator lens: tone1 → clause1, constr1; neg1 → clause1 only
- Semantic lens: seg1 → constr1

This design witnesses non-extensionality (clause1 and constr1 have the same proper
phon-parts but different proper op-parts) and suprasegmental operators (tone1 is an
op-part of clause1 but not a phon-part).
-/

/-- Entities in the concrete model. -/
inductive MEntity where
  | seg1     -- segmental unit 1
  | seg2     -- segmental unit 2
  | tone1    -- suprasegmental tonal unit
  | neg1     -- negation marker
  | syll1    -- syllable
  | clause1  -- clause
  | constr1  -- construction (cross-lens fusion)
  | content1 -- pure payload entity (conceptual content)
  deriving DecidableEq, Repr

/-- Lenses in the concrete model. -/
inductive MLens where
  | phon  -- phonological lens
  | op    -- operator lens
  | sem   -- semantic lens
  deriving DecidableEq, Repr

/-- Parthood relation for the concrete model, defined by explicit enumeration.
    `mpart_of L x y` means x is a part of y as viewed through lens L. -/
def mpart_of (L : MLens) (x y : MEntity) : Prop :=
  x = y ∨ match L, x, y with
  -- Phonological parts
  | .phon, .seg1,  .syll1   => True
  | .phon, .seg2,  .syll1   => True
  | .phon, .seg1,  .clause1 => True
  | .phon, .seg2,  .clause1 => True
  | .phon, .syll1, .clause1 => True
  | .phon, .seg1,  .constr1 => True
  | .phon, .seg2,  .constr1 => True
  | .phon, .syll1, .constr1 => True
  -- Operator parts
  | .op, .tone1, .clause1   => True
  | .op, .neg1,  .clause1   => True
  | .op, .tone1, .constr1   => True
  -- Semantic parts
  | .sem, .seg1, .constr1   => True
  | _, _, _                  => False

/-- Adjacency in the concrete model.
    Models interaction between suprasegmental and segmental tiers. -/
def madjac (x y : MEntity) : Prop :=
  match x, y with
  | .seg1,  .tone1 => True  -- tone associated with segment
  | .tone1, .seg1  => True
  | .syll1, .tone1 => True  -- tone associated with syllable
  | .tone1, .syll1 => True
  | _, _           => False

/-- Stratum assignment in the concrete model. -/
def mstratum_of (x : MEntity) : Set Stratum :=
  match x with
  | .seg1     => {.expression_shape}
  | .seg2     => {.expression_shape}
  | .tone1    => {.operator}
  | .neg1     => {.operator}
  | .syll1    => {.expression_shape}
  | .clause1  => {.operator, .payload}
  | .constr1  => {.expression_shape, .operator, .payload}
  | .content1 => {.payload}

/-- Reflexivity of mpart_of. -/
lemma mpart_of_refl (L : MLens) (x : MEntity) : mpart_of L x x :=
  Or.inl rfl

/-- Transitivity of mpart_of. -/
lemma mpart_of_trans (L : MLens) (x y z : MEntity) :
    mpart_of L x y → mpart_of L y z → mpart_of L x z := by
  cases L <;> cases x <;> cases y <;> cases z <;> simp +decide [mpart_of] at *

/-- Antisymmetry of mpart_of. -/
lemma mpart_of_antisymm (L : MLens) (x y : MEntity) :
    mpart_of L x y → mpart_of L y x → x = y := by
  unfold mpart_of; aesop

/-- Symmetry of madjac. -/
lemma madjac_symm (x y : MEntity) : madjac x y → madjac y x := by
  cases x <;> cases y <;> simp [madjac]

/-- Irreflexivity of madjac. -/
lemma madjac_irrefl (x : MEntity) : ¬madjac x x := by
  cases x <;> simp [madjac]

/-- The concrete mereological framework. -/
def concreteFramework : MereologicalFramework where
  Entity := MEntity
  Lens := MLens
  part_of := mpart_of
  adjac := madjac
  stratum_of := mstratum_of
  part_of_refl := mpart_of_refl
  part_of_trans := mpart_of_trans
  part_of_antisymm := mpart_of_antisymm
  adjac_symm := madjac_symm
  adjac_irrefl := madjac_irrefl

/-! ## Theorems -/

/-- **T1**: Typed parthood is non-extensional.
Two wholes can have the same proper parts under one lens but differ under another.

Note: The original spec states this with `part_of` rather than `proper_part`, but
that formulation is inconsistent with antisymmetric parthood (reflexivity forces
`part_of L x x`, so `∀ z, part_of L z x ↔ part_of L z y` implies `x = y` by
antisymmetry). We therefore use proper parts, which is the standard formulation
of mereological (non-)extensionality.

Witness: clause1 and constr1 have the same proper phon-parts {seg1, seg2, syll1}
but different proper op-parts ({tone1, neg1} vs {tone1}). -/
theorem T1_non_extensional :
    ∃ (x y : concreteFramework.Entity), x ≠ y ∧
      (∀ z, concreteFramework.proper_part .phon z x ↔
            concreteFramework.proper_part .phon z y) ∧
      ¬(∀ z, concreteFramework.proper_part .op z x ↔
             concreteFramework.proper_part .op z y) := by
  exists .clause1, .constr1
  simp [concreteFramework, MereologicalFramework.proper_part]
  constructor <;> simp +decide [mpart_of]
  · intro z; rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | z) <;> simp +decide
  · exists MEntity.neg1

/-- **T2**: Multiparthood is consistent.
An entity can be a part of different wholes under different lenses.
Witness: seg1 is a phon-part of syll1 and a sem-part of constr1. -/
theorem T2_multiparthood :
    ∃ (x y₁ y₂ : concreteFramework.Entity) (L₁ L₂ : concreteFramework.Lens),
      L₁ ≠ L₂ ∧
      concreteFramework.part_of L₁ x y₁ ∧
      concreteFramework.part_of L₂ x y₂ := by
  use .seg1, .syll1, .constr1, .phon, .sem
  exact ⟨by tauto, Or.inr <| by tauto, Or.inr <| by tauto⟩

/-- **T3**: Strata are pairwise distinct.
The three strata (expression-shape, operator, payload) are distinct values. -/
theorem T3_strata_distinct :
    Stratum.expression_shape ≠ Stratum.operator ∧
    Stratum.operator ≠ Stratum.payload ∧
    Stratum.expression_shape ≠ Stratum.payload := by
  exact ⟨by decide, by decide, by decide⟩

/-- **T3b**: Strata are not nested.
In the concrete model, no stratum is a subset of another
(each stratum contains entities not in the others). -/
theorem T3b_strata_not_nested :
    (∃ e : MEntity, .expression_shape ∈ mstratum_of e ∧ .operator ∉ mstratum_of e) ∧
    (∃ e : MEntity, .operator ∈ mstratum_of e ∧ .expression_shape ∉ mstratum_of e) ∧
    (∃ e : MEntity, .operator ∈ mstratum_of e ∧ .payload ∉ mstratum_of e) ∧
    (∃ e : MEntity, .payload ∈ mstratum_of e ∧ .operator ∉ mstratum_of e) := by
  exact ⟨⟨.seg1, by tauto, by tauto⟩, ⟨.tone1, by tauto, by tauto⟩,
         ⟨.tone1, by tauto, by tauto⟩, ⟨.content1, by tauto, by tauto⟩⟩

/-- **T4**: Cross-lens parthood structure differs from single-lens structure.
A construction has proper parts under one lens that are not parts under another,
showing that cross-lens structure is irreducible to any single lens.
Witness: constr1 has seg1 as a proper phon-part (but not op-part) and tone1 as
a proper op-part (but not phon-part). -/
theorem T4_cross_lens_irreducible :
    ∃ (x : concreteFramework.Entity) (L₁ L₂ : concreteFramework.Lens),
      L₁ ≠ L₂ ∧
      (∃ p₁, concreteFramework.proper_part L₁ p₁ x ∧
              ¬concreteFramework.part_of L₂ p₁ x) ∧
      (∃ p₂, concreteFramework.proper_part L₂ p₂ x ∧
              ¬concreteFramework.part_of L₁ p₂ x) := by
  use .constr1, .phon, .op
  refine' ⟨by rintro ⟨⟩, _, _⟩
  · unfold concreteFramework; simp +decide [MereologicalFramework.proper_part]
    exists MEntity.seg1
    simp +decide [mpart_of]
  · use .tone1
    unfold MereologicalFramework.proper_part MereologicalFramework.part_of; simp +decide
    exact ⟨by exact Or.inr <| by tauto, by exact fun h => by cases h <;> tauto⟩

/-- **T5**: Failure profiles are stratum-specific.
Different strata produce different failure types. -/
theorem T5_failure_profiles_distinct :
    failure_profile .expression_shape ≠ failure_profile .operator ∧
    failure_profile .operator ≠ failure_profile .payload ∧
    failure_profile .expression_shape ≠ failure_profile .payload := by
  simp [failure_profile]

/-- **T6**: Operator parts can be suprasegmental.
An operator part need not be a phon-part. Specifically, there exists an entity
that is an op-part of some whole, NOT a phon-part of that whole, yet adjacent to
a segmental entity that IS a phon-part.
Witness: tone1 is an op-part of clause1, not a phon-part of clause1, and is
adjacent to syll1 which is a phon-part of clause1. -/
theorem T6_suprasegmental_operators :
    ∃ (x y z : concreteFramework.Entity),
      concreteFramework.part_of .op x y ∧
      ¬concreteFramework.part_of .phon x y ∧
      concreteFramework.adjac x z ∧
      concreteFramework.part_of .phon z y := by
  exact ⟨.tone1, .clause1, .syll1, by simp +decide [concreteFramework, mpart_of, madjac]⟩

/-- **T7**: Double-fuzzy HPC is consistent.
There exists a valid DoubleFuzzyHPC instance in the concrete framework.
Witness: constr1 is an HPC kind (has parts seg1 under phon, tone1 under op),
and its parts (seg1, tone1) are themselves HPC kinds (each has itself as a
trivial cluster via reflexivity). -/
theorem T7_double_fuzzy_hpc :
    ∃ _ : DoubleFuzzyHPC concreteFramework, True := by
  constructor
  · trivial
  · constructor
    rotate_left
    exact ⟨.seg1, Set.mem_singleton _⟩
    rotate_left
    exact fun p hp => ⟨.phon, by unfold concreteFramework; tauto⟩
    · use {.seg1}
      exact ⟨Set.singleton_nonempty _, fun p hp => ⟨.phon, by unfold concreteFramework; tauto⟩⟩
    · simp [IsHPCKind]
      exact ⟨{MEntity.seg1}, by tauto,
             fun p hp => ⟨.phon, by unfold concreteFramework; tauto⟩⟩
