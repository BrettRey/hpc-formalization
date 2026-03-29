import Mathlib

/-!
# Boyd/Slater Core

Clean separation of Boyd-style HPC (mechanism-backed, projectible) from
Slater-style SPC (stability-backed, projectible).

This module replaces the earlier hybrid core with a repaired public-facing
formalization of the Boyd/Slater distinction.
-/

namespace HPC

variable (Entity Property Mechanism Purpose : Type)

/-- A profile is simply a set of properties. -/
abbrev Profile (Property : Type) := Set Property

/-- A property cluster: a set of properties that tend to co-occur.
    The co-occurrence witness is structural and weak by design. -/
structure PropertyCluster (Property : Type) where
  properties : Set Property
  cooccurrence :
    ∀ p ∈ properties, ∀ q ∈ properties, ∃ (_correlation : Prop), _correlation

/-- A stabilizing mechanism maintains co-occurrence of its target properties. -/
structure StabilizingMechanism
    (Mechanism Property : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop) where
  mechanism : Mechanism
  target_properties : Set Property
  maintains :
    ∀ p ∈ target_properties, ∀ q ∈ target_properties,
      mechanism_active mechanism → disturbed p q → tends_to_restore p q

/-- A cluster is projectible for a purpose if membership supports inductive
    inference relevant to that purpose. -/
structure Projectible
    (Entity Property Purpose : Type)
    (observable : Entity → Property → Prop)
    (relevant : Set Property → Purpose → Prop)
    (predicted_by_membership : Entity → Set Property → Prop) where
  cluster : PropertyCluster Property
  purpose : Purpose
  proj_supports_induction :
    ∀ e : Entity,
      (∀ p ∈ cluster.properties, observable e p) →
      ∃ new_props : Set Property,
        relevant new_props purpose ∧ predicted_by_membership e new_props

/-- A mechanism-backed cluster: the residual "HPC minus projectibility"
    structure. -/
structure MechanismBackedCluster
    (Property Mechanism : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop) where
  cluster : PropertyCluster Property
  mechanisms :
    Set (StabilizingMechanism Mechanism Property mechanism_active disturbed tends_to_restore)
  mechanisms_nonempty : mechanisms.Nonempty
  mechanism_coverage :
    ∀ m ∈ mechanisms, m.target_properties ⊆ cluster.properties

/-- A stable property cluster: the residual "SPC minus projectibility"
    structure. Stability is modeled abstractly and independently of mechanisms. -/
structure StablePropertyCluster
    (Property : Type)
    (stable_cluster : Set Property → Prop) where
  cluster : PropertyCluster Property
  stable : stable_cluster cluster.properties

/-- Boyd-style HPC kind: mechanism-backed cluster plus projectibility. -/
structure HPCKind
    (Entity Property Mechanism Purpose : Type)
    (mechanism_active : Mechanism → Prop)
    (disturbed tends_to_restore : Property → Property → Prop)
    (observable : Entity → Property → Prop)
    (relevant : Set Property → Purpose → Prop)
    (predicted_by_membership : Entity → Set Property → Prop) where
  backed :
    MechanismBackedCluster Property Mechanism mechanism_active disturbed tends_to_restore
  purposes : Set Purpose
  projectible :
    ∃ p ∈ purposes,
      ∃ proj : Projectible Entity Property Purpose observable relevant predicted_by_membership,
        proj.purpose = p ∧ proj.cluster = backed.cluster

/-- Slater-style SPC kind: stable cluster plus projectibility.
    By design, there is no mechanism field here. -/
structure SPCKind
    (Entity Property Purpose : Type)
    (stable_cluster : Set Property → Prop)
    (observable : Entity → Property → Prop)
    (relevant : Set Property → Purpose → Prop)
    (predicted_by_membership : Entity → Set Property → Prop) where
  stable_part : StablePropertyCluster Property stable_cluster
  purposes : Set Purpose
  projectible :
    ∃ p ∈ purposes,
      ∃ proj : Projectible Entity Property Purpose observable relevant predicted_by_membership,
        proj.purpose = p ∧ proj.cluster = stable_part.cluster

section ForgetfulMaps

variable {Entity Property Mechanism Purpose : Type}
variable {mechanism_active : Mechanism → Prop}
variable {disturbed tends_to_restore : Property → Property → Prop}
variable {observable : Entity → Property → Prop}
variable {relevant : Set Property → Purpose → Prop}
variable {predicted_by_membership : Entity → Set Property → Prop}
variable {stable_cluster : Set Property → Prop}

/-- Every `HPCKind` forgets to its underlying mechanism-backed cluster. -/
def HPCKind.toMechanismBackedCluster
    (h : HPCKind Entity Property Mechanism Purpose
      mechanism_active disturbed tends_to_restore
      observable relevant predicted_by_membership) :
    MechanismBackedCluster Property Mechanism mechanism_active disturbed tends_to_restore :=
  h.backed

/-- Every `SPCKind` forgets to its underlying stable property cluster. -/
def SPCKind.toStablePropertyCluster
    (s : SPCKind Entity Property Purpose
      stable_cluster observable relevant predicted_by_membership) :
    StablePropertyCluster Property stable_cluster :=
  s.stable_part

end ForgetfulMaps

section BridgeToSPC

variable {Entity Property Mechanism Purpose : Type}
variable {mechanism_active : Mechanism → Prop}
variable {disturbed tends_to_restore : Property → Property → Prop}
variable {observable : Entity → Property → Prop}
variable {relevant : Set Property → Purpose → Prop}
variable {predicted_by_membership : Entity → Set Property → Prop}
variable {stable_cluster : Set Property → Prop}

local notation "HKind" => HPCKind Entity Property Mechanism Purpose
    mechanism_active disturbed tends_to_restore observable relevant predicted_by_membership

local notation "SKind" => SPCKind Entity Property Purpose
    stable_cluster observable relevant predicted_by_membership

local notation "MBC" => MechanismBackedCluster Property Mechanism
    mechanism_active disturbed tends_to_restore

/-- Under an explicit bridge from mechanism-backed clusters to stable clusters,
every HPC kind yields an SPC kind with the same underlying cluster. -/
theorem hpc_implies_spc_under_bridge
    (mechanisms_secure_stability :
      ∀ c : MBC, stable_cluster c.cluster.properties)
    (h : HKind) :
    ∃ s : SKind, s.stable_part.cluster = h.backed.cluster := by
  refine ⟨{
    stable_part := ⟨h.backed.cluster, mechanisms_secure_stability h.backed⟩
    purposes := h.purposes
    projectible := ?_
  }, rfl⟩
  simpa using h.projectible

end BridgeToSPC

section ConcreteSeparation

/-- There is a concrete Slater-style SPC witness in a trivial one-point model,
but no Boyd-style HPC witness when the mechanism type is empty. -/
theorem spc_does_not_imply_hpc :
    ∃ _s : SPCKind Unit Unit Unit
      (fun _ => True)
      (fun _ _ => True)
      (fun _ _ => True)
      (fun _ _ => True),
      ∀ (mechanism_active : Empty → Prop)
        (disturbed tends_to_restore : Unit → Unit → Prop),
        ¬ Nonempty (HPCKind Unit Unit Empty Unit
          mechanism_active disturbed tends_to_restore
          (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)) := by
  let cluster : PropertyCluster Unit := {
    properties := {()}
    cooccurrence := by
      intro p hp q hq
      exact ⟨True, trivial⟩
  }
  let proj : Projectible Unit Unit Unit
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) := {
    cluster := cluster
    purpose := ()
    proj_supports_induction := by
      intro e he
      exact ⟨{()}, trivial, trivial⟩
  }
  refine ⟨{
    stable_part := ⟨cluster, trivial⟩
    purposes := {()}
    projectible := ?_
  }, ?_⟩
  · exact ⟨(), by simp, proj, rfl, rfl⟩
  · intro mechanism_active disturbed tends_to_restore h
    rcases h with ⟨h⟩
    rcases h.backed.mechanisms_nonempty with ⟨m, hm⟩
    exact Empty.elim m.mechanism

end ConcreteSeparation

section FieldRelativeProjectibilityAndKindhood

variable {Entity Property Mechanism Purpose : Type}
variable {mechanism_active : Mechanism → Prop}
variable {disturbed tends_to_restore : Property → Property → Prop}
variable {observable : Entity → Property → Prop}
variable {relevant : Set Property → Purpose → Prop}
variable {predicted_by_membership : Entity → Set Property → Prop}
variable {stable_cluster : Set Property → Prop}

local notation "MBC" => MechanismBackedCluster Property Mechanism
    mechanism_active disturbed tends_to_restore

local notation "StPC" => StablePropertyCluster Property stable_cluster

local notation "Proj" => Projectible Entity Property Purpose
    observable relevant predicted_by_membership

/-- Generic packaging lemma: if you already have the same-extension relation,
distinct clusters, and distinct purposes, you can bundle them into a single
consistency witness. -/
theorem field_relative_projectibility_from_hypotheses
    (entities : Set Entity)
    (c1 c2 : PropertyCluster Property)
    (p1 p2 : Purpose)
    (h_same_ext : ∀ e ∈ entities,
      (∀ p ∈ c1.properties, observable e p) ↔
      (∀ p ∈ c2.properties, observable e p))
    (h_diff_cluster : c1 ≠ c2)
    (h_diff_purpose : p1 ≠ p2) :
    ∃ (ents : Set Entity) (cl1 cl2 : PropertyCluster Property)
      (pu1 pu2 : Purpose),
      cl1 ≠ cl2 ∧ pu1 ≠ pu2 ∧
      (∀ e ∈ ents,
        (∀ p ∈ cl1.properties, observable e p) ↔
        (∀ p ∈ cl2.properties, observable e p)) := by
  exact ⟨entities, c1, c2, p1, p2, h_diff_cluster, h_diff_purpose, h_same_ext⟩

section ConcreteFieldRelativeProjectibility

def concreteObservable : Unit → Bool → Prop := fun _ _ => True

def concreteRelevant : Set Bool → Bool → Prop := fun new_props purpose =>
  new_props = {purpose}

def concretePredictedByMembership : Unit → Set Bool → Prop := fun _ _ => True

def singletonCluster (b : Bool) : PropertyCluster Bool where
  properties := {b}
  cooccurrence := by
    intro p hp q hq
    exact ⟨True, trivial⟩

def singletonProjectible (b : Bool) :
    Projectible Unit Bool Bool
      concreteObservable concreteRelevant concretePredictedByMembership where
  cluster := singletonCluster b
  purpose := b
  proj_supports_induction := by
    intro e h_obs
    exact ⟨{b}, rfl, trivial⟩

/-- A concrete witness that the same extension can support different clusters
and different purposes, with actual projectibility witnesses on both sides. -/
theorem field_relative_projectibility_consistent :
    ∃ (entities : Set Unit)
      (c1 c2 : PropertyCluster Bool)
      (p1 p2 : Bool)
      (proj1 proj2 : Projectible Unit Bool Bool
        concreteObservable concreteRelevant concretePredictedByMembership),
      p1 ≠ p2 ∧
      c1 ≠ c2 ∧
      proj1.cluster = c1 ∧
      proj1.purpose = p1 ∧
      proj2.cluster = c2 ∧
      proj2.purpose = p2 ∧
      (∀ e ∈ entities,
        (∀ p ∈ c1.properties, concreteObservable e p) ↔
        (∀ p ∈ c2.properties, concreteObservable e p)) := by
  refine ⟨Set.univ, singletonCluster false, singletonCluster true,
    false, true, singletonProjectible false, singletonProjectible true, ?_⟩
  refine ⟨by decide, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · intro h_eq
    have h_props := congrArg PropertyCluster.properties h_eq
    simp [singletonCluster] at h_props
  · intro e he
    simp [concreteObservable]

end ConcreteFieldRelativeProjectibility

/-- A mechanism-backed cluster without projectibility is not a natural kind,
given an explicit natural-kindhood principle. -/
theorem mechanism_backed_without_projectibility_not_kind
    (is_natural_kind : Set Property → Prop)
    (mc : MBC)
    (h_not_proj : ∀ proj : Proj, proj.cluster ≠ mc.cluster)
    (nk_axiom :
      (∀ proj : Proj, proj.cluster ≠ mc.cluster) →
        ¬ is_natural_kind mc.cluster.properties) :
    ¬ is_natural_kind mc.cluster.properties :=
  nk_axiom h_not_proj

/-- A stable property cluster without projectibility is not a natural kind,
given an explicit natural-kindhood principle. -/
theorem stable_without_projectibility_not_kind
    (is_natural_kind : Set Property → Prop)
    (sc : StPC)
    (h_not_proj : ∀ proj : Proj, proj.cluster ≠ sc.cluster)
    (nk_axiom :
      (∀ proj : Proj, proj.cluster ≠ sc.cluster) →
        ¬ is_natural_kind sc.cluster.properties) :
    ¬ is_natural_kind sc.cluster.properties :=
  nk_axiom h_not_proj

end FieldRelativeProjectibilityAndKindhood

end HPC
