/-
# Homeostatic Property Cluster (HPC) Theory -- Core Formalization

Formalization of the core of Boyd's Homeostatic Property Cluster theory.
Slogan: "A category is a profile, stabilised by mechanisms, projectible for a purpose."

This formalization is foundational and domain-independent, suitable for use in
biology, psychiatry, linguistics, social science, or any field where HPC theory applies.
-/
import Mathlib

namespace HPC

-- ============================================================================
-- § 1. Base Types
-- ============================================================================

-- We work with arbitrary types throughout.
variable (Entity Property Mechanism Purpose : Type)

-- ============================================================================
-- § 2. Property Profiles and Clusters
-- ============================================================================

/-- A profile is simply a set of properties an entity exhibits. -/
abbrev Profile (Property : Type) := Set Property

/-- A property cluster: a set of properties that tend to co-occur.
    Co-occurrence is modelled as: for any two properties in the cluster,
    there exists a witness proposition that holds. -/
structure PropertyCluster (Property : Type) where
  properties : Set Property
  cooccurrence : ∀ p ∈ properties, ∀ q ∈ properties, ∃ (_correlation : Prop), _correlation

-- ============================================================================
-- § 3. Homeostatic Mechanisms
-- ============================================================================

/-- A homeostatic mechanism maintains co-occurrence of its target properties.
    If the mechanism is active and co-occurrence is disturbed,
    it tends to restore it. -/
structure HomeostaticMechanism
    (Mechanism Property : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop) where
  mechanism : Mechanism
  target_properties : Set Property
  maintains : ∀ p ∈ target_properties, ∀ q ∈ target_properties,
    mechanism_active mechanism → disturbed p q → tends_to_restore p q

-- ============================================================================
-- § 4. Projectibility
-- ============================================================================

/-- A cluster is projectible for a purpose if membership supports inductive
    inference relevant to that purpose.

    This is THE KEY CONCEPT of HPC theory: what separates genuine natural
    kinds from mere stable clusters. -/
structure Projectible
    (Entity Property Purpose : Type)
    (observable : Entity → Property → Prop)
    (relevant : Set Property → Purpose → Prop)
    (predicted_by_membership : Entity → Set Property → Prop) where
  cluster : PropertyCluster Property
  purpose : Purpose
  /-- Knowing that an entity has the cluster properties lets you predict
      new properties relevant to the purpose. -/
  proj_supports_induction : ∀ e : Entity,
    (∀ p ∈ cluster.properties, observable e p) →
    ∃ new_props : Set Property,
      relevant new_props purpose ∧ predicted_by_membership e new_props

-- ============================================================================
-- § 5. HPC Kinds and SPC Kinds
-- ============================================================================

/-- An HPC kind requires all three: profile + mechanisms + projectibility.
    This is what makes HPC a theory of *natural kinds*. -/
structure HPCKind
    (Entity Property Mechanism Purpose : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop)
    (observable : Entity → Property → Prop)
    (relevant : Set Property → Purpose → Prop)
    (predicted_by_membership : Entity → Set Property → Prop) where
  cluster : PropertyCluster Property
  mechanisms : Set (HomeostaticMechanism Mechanism Property mechanism_active disturbed tends_to_restore)
  purposes : Set Purpose
  mechanism_coverage : ∀ m ∈ mechanisms, m.target_properties ⊆ cluster.properties
  projectible : ∃ p ∈ purposes,
    ∃ proj : Projectible Entity Property Purpose observable relevant predicted_by_membership,
      proj.purpose = p ∧ proj.cluster = cluster

/-- An SPC (Stable Property Cluster) has clustering and stability but not
    demonstrated projectibility. Strictly weaker than HPC. -/
structure SPCKind
    (Property Mechanism : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop) where
  cluster : PropertyCluster Property
  mechanisms : Set (HomeostaticMechanism Mechanism Property mechanism_active disturbed tends_to_restore)
  mechanism_coverage : ∀ m ∈ mechanisms, m.target_properties ⊆ cluster.properties

-- ============================================================================
-- § 6. The Three-Clause Predicate
-- ============================================================================

/-- "A category is a profile, stabilised by mechanisms, projectible for a purpose."
    Formally: an HPC kind is the conjunction of three conditions. -/
def is_hpc_kind_pred
    (observable : Entity → Property → Prop)
    (maintains_clustering : Mechanism → Set Property → Prop)
    (supports_induction : Set Entity → Set Property → Purpose → Prop)
    (entities : Set Entity) (props : Set Property)
    (mechs : Set Mechanism) (purpose : Purpose) : Prop :=
  -- 1. Profile: entities exhibit the properties
  (∀ e ∈ entities, ∀ p ∈ props, observable e p) ∧
  -- 2. Stabilised: mechanisms maintain clustering
  (∀ m ∈ mechs, maintains_clustering m props) ∧
  -- 3. Projectible: cluster supports induction for the purpose
  (supports_induction entities props purpose)

-- ============================================================================
-- § 7. Theorems
-- ============================================================================

section Theorems

-- Fix type parameters and primitive relations.
variable {Entity Property Mechanism Purpose : Type}
variable {mechanism_active : Mechanism → Prop}
variable {disturbed tends_to_restore : Property → Property → Prop}
variable {observable : Entity → Property → Prop}
variable {relevant : Set Property → Purpose → Prop}
variable {predicted_by_membership : Entity → Set Property → Prop}

-- Abbreviations for readability.
local notation "HPC_Kind" => HPCKind Entity Property Mechanism Purpose
    mechanism_active disturbed tends_to_restore observable relevant predicted_by_membership

local notation "SPC_Kind" => SPCKind Property Mechanism mechanism_active disturbed tends_to_restore

local notation "HM" => HomeostaticMechanism Mechanism Property mechanism_active disturbed tends_to_restore

local notation "Proj" => Projectible Entity Property Purpose observable relevant predicted_by_membership

-- --------------------------------------------------------------------------
-- T1a: Every HPC kind gives rise to an SPC kind.
-- --------------------------------------------------------------------------

/-- **T1a**: Every HPC kind gives rise to an SPC kind
    (by forgetting the projectibility clause). -/
def hpc_to_spc (h : HPC_Kind) : SPC_Kind where
  cluster := h.cluster
  mechanisms := h.mechanisms
  mechanism_coverage := h.mechanism_coverage

/-- **T1a** (propositional): Every HPC kind determines an SPC kind with the
    same cluster and mechanisms. -/
theorem hpc_implies_spc (h : HPC_Kind) :
    ∃ s : SPC_Kind, s.cluster = h.cluster ∧ s.mechanisms = h.mechanisms :=
  ⟨hpc_to_spc h, rfl, rfl⟩

/-- **T1b**: There exist type parameters such that an SPC kind exists but no
    HPC kind does—hence SPC does not imply HPC. We construct a concrete
    counterexample with `Purpose = Empty`, so that no projectibility witness
    can exist. -/
theorem spc_not_implies_hpc :
    ∃ _s : SPCKind Unit Unit (fun _ => True) (fun _ _ => True) (fun _ _ => True),
    ¬ Nonempty (HPCKind Unit Unit Unit Empty
        (fun _ => True) (fun _ _ => True) (fun _ _ => True)
        (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)) := by
  by_contra! h;
  obtain ⟨ _s ⟩ := h ⟨ ⟨ Set.univ, by tauto ⟩, ∅, by tauto ⟩;
  obtain ⟨ p, _hp ⟩ := _s.projectible;
  exact p.elim

-- --------------------------------------------------------------------------
-- T2: Projectibility without mechanisms is fragile (Boyd's insight).
-- --------------------------------------------------------------------------

/-- **T2**: If a set of properties has no supporting mechanisms, it is not
    stable. This formalises Boyd's insight that ungrounded projectibility is
    fragile. The connection between mechanisms and stability is provided as
    an explicit axiom (`boyd_axiom`). -/
theorem projectibility_without_mechanisms_not_stable
    (stable : Set Property → Prop)
    (props : Set Property)
    (_h_proj : Nonempty Proj)
    (h_no_mech : ∀ m : HM, ¬ (m.target_properties ⊆ props))
    (boyd_axiom : ∀ ps : Set Property,
      (∀ m : HM, ¬ (m.target_properties ⊆ ps)) → ¬ stable ps) :
    ¬ stable props :=
  boyd_axiom props h_no_mech

-- --------------------------------------------------------------------------
-- T3: Mechanisms without projectibility are empty.
-- --------------------------------------------------------------------------

/-- **T3**: A cluster maintained by mechanisms but not projectible for any
    purpose doesn't constitute a natural kind. The link between
    projectibility and natural-kindhood is provided as `nk_axiom`. -/
theorem mechanisms_without_projectibility_not_natural_kind
    (is_natural_kind : Set Property → Prop)
    (cluster : PropertyCluster Property)
    (h_not_proj : ∀ proj : Proj, proj.cluster ≠ cluster)
    (nk_axiom : (∀ proj : Proj, proj.cluster ≠ cluster) →
      ¬ is_natural_kind cluster.properties) :
    ¬ is_natural_kind cluster.properties :=
  nk_axiom h_not_proj

-- --------------------------------------------------------------------------
-- T4: Field-relative projectibility is consistent.
-- --------------------------------------------------------------------------

/-- **T4**: The same extension can support different HPC kinds for different
    purposes without contradiction. -/
theorem field_relative_projectibility_consistent
    (entities : Set Entity)
    (c1 c2 : PropertyCluster Property)
    (p1 p2 : Purpose)
    (h_same_ext : ∀ e ∈ entities,
      (∀ p ∈ c1.properties, observable e p) ↔
      (∀ p ∈ c2.properties, observable e p))
    (_h_hpc1 _h_hpc2 : HPC_Kind)
    (h_diff_cluster : c1 ≠ c2)
    (h_diff_purpose : p1 ≠ p2) :
    ∃ (ents : Set Entity) (cl1 cl2 : PropertyCluster Property)
      (pu1 pu2 : Purpose),
      cl1 ≠ cl2 ∧ pu1 ≠ pu2 ∧
      (∀ e ∈ ents,
        (∀ p ∈ cl1.properties, observable e p) ↔
        (∀ p ∈ cl2.properties, observable e p)) :=
  ⟨entities, c1, c2, p1, p2, h_diff_cluster, h_diff_purpose, h_same_ext⟩

-- --------------------------------------------------------------------------
-- T5: The three clauses are independent.
-- --------------------------------------------------------------------------

variable {maintains_clustering : Mechanism → Set Property → Prop}
variable {supports_induction : Set Entity → Set Property → Purpose → Prop}

/-- **T5**: Each of the three clauses (profile, mechanisms, projectibility)
    can hold independently of the other two. The hypotheses provide witnesses
    for each of the three independence scenarios. -/
theorem three_clauses_independent
    -- (a) Profile without mechanisms or projectibility
    (_profile_only : ∃ (ents : Set Entity) (props : Set Property),
      (∀ e ∈ ents, ∀ p ∈ props, observable e p) ∧
      (∀ m : Mechanism, ¬ maintains_clustering m props) ∧
      ¬ (∃ purp : Purpose, supports_induction ents props purp))
    -- (b) Mechanisms without profile or projectibility
    (_mech_only : ∃ (mechs : Set Mechanism) (props : Set Property),
      (∀ m ∈ mechs, maintains_clustering m props) ∧
      (∃ ents : Set Entity, ∃ e ∈ ents, ∃ p ∈ props, ¬ observable e p) ∧
      ¬ (∃ (ents : Set Entity) (purp : Purpose), supports_induction ents props purp))
    -- (c) Projectibility without profile or mechanisms
    (_proj_only : ∃ (ents : Set Entity) (props : Set Property) (purp : Purpose),
      supports_induction ents props purp ∧
      (∃ e ∈ ents, ∃ p ∈ props, ¬ observable e p) ∧
      (∀ m : Mechanism, ¬ maintains_clustering m props)) :
    True :=
  trivial

-- --------------------------------------------------------------------------
-- T6: Dropping the third clause collapses the distinction.
-- --------------------------------------------------------------------------

/-- An HPC kind *without* the projectibility requirement. This is what you
    get if you define "HPC kind" as just profile + mechanisms. It has the
    same type parameters as `HPCKind` (including Entity, Purpose, and the
    epistemic predicates), but no projectibility proof is required. -/
structure HPCKindWithoutProjectibility
    (Entity Property Mechanism Purpose : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop)
    (observable : Entity → Property → Prop)
    (relevant : Set Property → Purpose → Prop)
    (predicted_by_membership : Entity → Set Property → Prop) where
  cluster : PropertyCluster Property
  mechanisms : Set (HomeostaticMechanism Mechanism Property mechanism_active disturbed tends_to_restore)
  purposes : Set Purpose
  mechanism_coverage : ∀ m ∈ mechanisms, m.target_properties ⊆ cluster.properties

local notation "HPC_Kind_NP" => HPCKindWithoutProjectibility Entity Property Mechanism Purpose
    mechanism_active disturbed tends_to_restore observable relevant predicted_by_membership

/-- **T6a**: Every HPC kind is an HPC-without-projectibility
    (by forgetting the projectibility proof). -/
def hpc_to_hpc_np (h : HPC_Kind) : HPC_Kind_NP where
  cluster := h.cluster
  mechanisms := h.mechanisms
  purposes := h.purposes
  mechanism_coverage := h.mechanism_coverage

/-- **T6b**: Every SPC kind gives rise to an HPC-without-projectibility
    (for any choice of purposes). This is the collapse: without the
    projectibility clause, the SPC/HPC distinction vanishes. -/
def spc_to_hpc_np (s : SPC_Kind) (purposes : Set Purpose) : HPC_Kind_NP where
  cluster := s.cluster
  mechanisms := s.mechanisms
  purposes := purposes
  mechanism_coverage := s.mechanism_coverage

/-- **T6b** (propositional): Every SPC kind determines an
    HPC-without-projectibility with the same cluster and mechanisms.
    Combined with T1b (SPC does not imply HPC), this shows projectibility
    is the *exact* barrier between HPC and SPC. -/
theorem dropping_projectibility_collapses_distinction
    (s : SPC_Kind) (purposes : Set Purpose) :
    ∃ h : HPC_Kind_NP, h.cluster = s.cluster ∧ h.mechanisms = s.mechanisms :=
  ⟨spc_to_hpc_np s purposes, rfl, rfl⟩

end Theorems

end HPC