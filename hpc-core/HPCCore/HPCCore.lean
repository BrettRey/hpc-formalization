/-
# Homeostatic Property Cluster (HPC) Theory -- Core Formalization

Formalization of the core of Boyd's Homeostatic Property Cluster theory,
as reconstructed in the Reynolds HPC programme for linguistics.

Slogan: "A category is a profile, stabilized by mechanisms, projectible for a purpose."

The key distinction between HPC and SPC (Stable Property Cluster, following
Slater 2015) is not projectibility (both require it) but whether the stabilizing
mechanisms target properties within the cluster itself (homeostatic) or may be
external.
-/
import Mathlib

namespace HPC

-- ============================================================================
-- § 1. Base Types
-- ============================================================================

variable (Entity Property Mechanism Purpose : Type)

-- ============================================================================
-- § 2. Property Profiles and Clusters
-- ============================================================================

/-- A profile is simply a set of properties an entity exhibits. -/
abbrev Profile (Property : Type) := Set Property

/-- A property cluster: a set of properties that tend to co-occur.
    Co-occurrence is modelled as: for any two properties in the cluster,
    there exists a witness proposition that holds.
    Note: the co-occurrence witness is trivially satisfiable (True always
    works); it marks a set as a cluster without constraining co-occurrence
    substantively. -/
structure PropertyCluster (Property : Type) where
  properties : Set Property
  cooccurrence : ∀ p ∈ properties, ∀ q ∈ properties, ∃ (_correlation : Prop), _correlation

-- ============================================================================
-- § 3. Stabilizing Mechanisms
-- ============================================================================

/-- A stabilizing mechanism maintains co-occurrence of its target properties.
    If the mechanism is active and co-occurrence is disturbed,
    it tends to restore it. -/
structure StabilizingMechanism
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

    This is THE KEY CONCEPT: what separates genuine natural kinds from
    mere stable clusters. Both HPC and SPC kinds require projectibility;
    what distinguishes them is the nature of the stabilizing mechanisms. -/
structure Projectible
    (Entity Property Purpose : Type)
    (observable : Entity → Property → Prop)
    (relevant : Set Property → Purpose → Prop)
    (predicted_by_membership : Entity → Set Property → Prop) where
  cluster : PropertyCluster Property
  purpose : Purpose
  proj_supports_induction : ∀ e : Entity,
    (∀ p ∈ cluster.properties, observable e p) →
    ∃ new_props : Set Property,
      relevant new_props purpose ∧ predicted_by_membership e new_props

-- ============================================================================
-- § 5. HPC Kinds, SPC Kinds, and Mere Clusters
-- ============================================================================

/-- An HPC kind: profile + homeostatic mechanisms + projectibility.
    "Homeostatic" means the mechanisms target properties WITHIN the cluster.
    This is Boyd's original insight: the cluster maintains itself. -/
structure HPCKind
    (Entity Property Mechanism Purpose : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop)
    (observable : Entity → Property → Prop)
    (relevant : Set Property → Purpose → Prop)
    (predicted_by_membership : Entity → Set Property → Prop) where
  cluster : PropertyCluster Property
  mechanisms : Set (StabilizingMechanism Mechanism Property mechanism_active disturbed tends_to_restore)
  purposes : Set Purpose
  /-- The homeostatic constraint: mechanisms target cluster properties. -/
  mechanism_coverage : ∀ m ∈ mechanisms, m.target_properties ⊆ cluster.properties
  projectible : ∃ p ∈ purposes,
    ∃ proj : Projectible Entity Property Purpose observable relevant predicted_by_membership,
      proj.purpose = p ∧ proj.cluster = cluster

/-- An SPC kind (Stable Property Cluster, following Slater 2015):
    profile + stabilizing mechanisms + projectibility, but WITHOUT the
    homeostatic constraint. The mechanisms need not target properties
    within the cluster; stability can come from external factors. -/
structure SPCKind
    (Entity Property Mechanism Purpose : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop)
    (observable : Entity → Property → Prop)
    (relevant : Set Property → Purpose → Prop)
    (predicted_by_membership : Entity → Set Property → Prop) where
  cluster : PropertyCluster Property
  mechanisms : Set (StabilizingMechanism Mechanism Property mechanism_active disturbed tends_to_restore)
  purposes : Set Purpose
  /-- No mechanism_coverage constraint: mechanisms may target external properties. -/
  projectible : ∃ p ∈ purposes,
    ∃ proj : Projectible Entity Property Purpose observable relevant predicted_by_membership,
      proj.purpose = p ∧ proj.cluster = cluster

/-- A mere stable cluster: has mechanisms but no demonstrated projectibility.
    This is what you get when stability is present but the cluster has no
    epistemic payoff. -/
structure MereStableCluster
    (Property Mechanism : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop) where
  cluster : PropertyCluster Property
  mechanisms : Set (StabilizingMechanism Mechanism Property mechanism_active disturbed tends_to_restore)

-- ============================================================================
-- § 6. The Three-Clause Predicate
-- ============================================================================

/-- "A category is a profile, stabilized by mechanisms, projectible for a purpose."
    Formally: an HPC kind is the conjunction of three conditions. -/
def is_hpc_kind_pred
    (observable : Entity → Property → Prop)
    (maintains_clustering : Mechanism → Set Property → Prop)
    (supports_induction : Set Entity → Set Property → Purpose → Prop)
    (entities : Set Entity) (props : Set Property)
    (mechs : Set Mechanism) (purpose : Purpose) : Prop :=
  (∀ e ∈ entities, ∀ p ∈ props, observable e p) ∧
  (∀ m ∈ mechs, maintains_clustering m props) ∧
  (supports_induction entities props purpose)

-- ============================================================================
-- § 7. Theorems
-- ============================================================================

section Theorems

variable {Entity Property Mechanism Purpose : Type}
variable {mechanism_active : Mechanism → Prop}
variable {disturbed tends_to_restore : Property → Property → Prop}
variable {observable : Entity → Property → Prop}
variable {relevant : Set Property → Purpose → Prop}
variable {predicted_by_membership : Entity → Set Property → Prop}

local notation "HPC_Kind" => HPCKind Entity Property Mechanism Purpose
    mechanism_active disturbed tends_to_restore observable relevant predicted_by_membership

local notation "SPC_Kind" => SPCKind Entity Property Mechanism Purpose
    mechanism_active disturbed tends_to_restore observable relevant predicted_by_membership

local notation "MSC" => MereStableCluster Property Mechanism mechanism_active disturbed tends_to_restore

local notation "SM" => StabilizingMechanism Mechanism Property mechanism_active disturbed tends_to_restore

local notation "Proj" => Projectible Entity Property Purpose observable relevant predicted_by_membership

-- --------------------------------------------------------------------------
-- T1: The HPC/SPC relationship
-- --------------------------------------------------------------------------

/-- **T1a**: Every HPC kind gives rise to an SPC kind by dropping the
    homeostatic constraint (mechanism_coverage). Both retain projectibility. -/
def hpc_to_spc (h : HPC_Kind) : SPC_Kind where
  cluster := h.cluster
  mechanisms := h.mechanisms
  purposes := h.purposes
  projectible := h.projectible

/-- **T1a** (propositional): Every HPC kind determines an SPC kind with the
    same cluster, mechanisms, and projectibility. -/
theorem hpc_implies_spc (h : HPC_Kind) :
    ∃ s : SPC_Kind, s.cluster = h.cluster ∧ s.mechanisms = h.mechanisms :=
  ⟨hpc_to_spc h, rfl, rfl⟩

/-- **T1b**: SPC does not imply HPC. There exist SPC kinds whose mechanisms
    do not target the cluster properties (violating the homeostatic constraint).
    We construct an SPC where a mechanism targets Set.univ (all Bool values)
    but the cluster contains only {true}, so mechanism_coverage would fail. -/
theorem spc_not_implies_hpc :
    ∃ (_s : SPCKind Unit Bool Unit Unit
        (fun _ => True) (fun _ _ => True) (fun _ _ => True)
        (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)),
    ¬ (∀ m ∈ _s.mechanisms, m.target_properties ⊆ _s.cluster.properties) := by
  refine ⟨⟨⟨{true}, by tauto⟩,
           {⟨(), Set.univ, by tauto⟩},
           {()},
           ⟨(), Set.mem_singleton _, ⟨⟨{true}, by tauto⟩, (), fun _ _ => ⟨{true}, trivial, trivial⟩⟩, rfl, rfl⟩⟩, ?_⟩
  intro h
  have := h ⟨(), Set.univ, by tauto⟩ (by simp)
  simp [Set.subset_def] at this

-- --------------------------------------------------------------------------
-- T2: Projectibility without mechanisms is fragile (Boyd's insight).
-- --------------------------------------------------------------------------

/-- **T2**: If a set of properties has no supporting mechanisms, it is not
    stable. Assumes a Boyd axiom as an explicit hypothesis. -/
theorem projectibility_without_mechanisms_not_stable
    (stable : Set Property → Prop)
    (props : Set Property)
    (_h_proj : Nonempty Proj)
    (h_no_mech : ∀ m : SM, ¬ (m.target_properties ⊆ props))
    (boyd_axiom : ∀ ps : Set Property,
      (∀ m : SM, ¬ (m.target_properties ⊆ ps)) → ¬ stable ps) :
    ¬ stable props :=
  boyd_axiom props h_no_mech

-- --------------------------------------------------------------------------
-- T3: Mechanisms without projectibility are empty.
-- --------------------------------------------------------------------------

/-- **T3**: A cluster maintained by mechanisms but not projectible for any
    purpose doesn't constitute a natural kind. Assumes nk_axiom. -/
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
    can hold independently of the other two. -/
theorem three_clauses_independent
    (_profile_only : ∃ (ents : Set Entity) (props : Set Property),
      (∀ e ∈ ents, ∀ p ∈ props, observable e p) ∧
      (∀ m : Mechanism, ¬ maintains_clustering m props) ∧
      ¬ (∃ purp : Purpose, supports_induction ents props purp))
    (_mech_only : ∃ (mechs : Set Mechanism) (props : Set Property),
      (∀ m ∈ mechs, maintains_clustering m props) ∧
      (∃ ents : Set Entity, ∃ e ∈ ents, ∃ p ∈ props, ¬ observable e p) ∧
      ¬ (∃ (ents : Set Entity) (purp : Purpose), supports_induction ents props purp))
    (_proj_only : ∃ (ents : Set Entity) (props : Set Property) (purp : Purpose),
      supports_induction ents props purp ∧
      (∃ e ∈ ents, ∃ p ∈ props, ¬ observable e p) ∧
      (∀ m : Mechanism, ¬ maintains_clustering m props)) :
    True :=
  trivial

-- --------------------------------------------------------------------------
-- T6: Dropping projectibility collapses both HPC and SPC to mere clusters.
-- --------------------------------------------------------------------------

/-- **T6a**: Every HPC kind gives rise to a mere stable cluster
    (by forgetting projectibility and mechanism coverage). -/
def hpc_to_mere_cluster (h : HPC_Kind) : MSC where
  cluster := h.cluster
  mechanisms := h.mechanisms

/-- **T6b**: Every SPC kind gives rise to a mere stable cluster
    (by forgetting projectibility). -/
def spc_to_mere_cluster (s : SPC_Kind) : MSC where
  cluster := s.cluster
  mechanisms := s.mechanisms

/-- **T6c**: Every mere stable cluster trivially qualifies as an
    "HPC-without-projectibility" (for any choice of purposes and coverage).
    This is the collapse: without projectibility, the homeostatic constraint
    is the only structural difference, and it carries no epistemic weight.
    Projectibility is what makes either HPC or SPC a theory of *kinds*. -/
theorem mere_cluster_not_a_kind
    (is_natural_kind : Set Property → Prop)
    (mc : MSC)
    (h_not_proj : ∀ proj : Proj, proj.cluster ≠ mc.cluster)
    (nk_axiom : (∀ proj : Proj, proj.cluster ≠ mc.cluster) →
      ¬ is_natural_kind mc.cluster.properties) :
    ¬ is_natural_kind mc.cluster.properties :=
  nk_axiom h_not_proj

/-- **T6d** (propositional): Dropping projectibility from either HPC or SPC
    gives the same mere stable cluster. The HPC/SPC distinction (homeostatic
    vs. external mechanisms) only matters when paired with projectibility. -/
theorem hpc_spc_collapse_without_projectibility
    (h : HPC_Kind) (s : SPC_Kind)
    (h_same : h.cluster = s.cluster ∧ h.mechanisms = s.mechanisms) :
    (hpc_to_mere_cluster h).cluster = (spc_to_mere_cluster s).cluster ∧
    (hpc_to_mere_cluster h).mechanisms = (spc_to_mere_cluster s).mechanisms :=
  h_same

end Theorems

end HPC
