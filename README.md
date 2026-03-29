# hpc-formalization

Machine-verified foundations for Homeostatic Property Cluster (HPC) theory in Lean 4.

Four formalizations, 29 theorems, zero `sorry`s. Verified with Lean 4.28.0 and Mathlib.

## Formalizations

| Component | Directory | Theorems | Source |
|-----------|-----------|----------|--------|
| **HPC Theory Core** | `hpc-core/` | 6 | Boyd (1991); Reynolds programme |
| **Labels to Stabilisers** | `labels-to-stabilisers/` | 8 | Reynolds (2025) |
| **Disciplinary Mereology** | `disciplinary-mereology/` | 7 | Reynolds (2025) |
| **Object-Level Mereology** | `object-level-mereology/` | 8 | Reynolds (2025) |

### HPC Theory Core

Formalizes a repaired Boyd/Slater split: Boyd-style HPC kinds are mechanism-backed and projectible; Slater-style SPC kinds are stability-backed and projectible, with no mechanism field. Key results: an explicit bridge theorem from HPC to SPC under a stability bridge, a concrete separation theorem showing SPC does not imply HPC, and concrete witnesses for field-relative projectibility.

### Labels to Stabilisers

Formalizes the principle framework for grammatical kinds: robust projectibility, stability under perturbation, and the diagnostic vocabulary (thin clustering, fat clustering, zombie categories). Key result: **T6** proves the diagnostic categories can overlap.

### Disciplinary Mereology

Formalizes typed mereological relations where parthood is indexed to analytical lenses (phenomena, methods, theory, institutions). Key result: **T1** proves lenses are independent.

### Object-Level Mereology

Applies typed mereology to linguistic objects with a concrete 8-entity model. Key result: **T1** proves non-extensionality (correcting a naive formulation that is inconsistent with antisymmetric parthood; the fix uses proper parts).

## Building

Each formalization is an independent Lake project. To build:

```bash
cd hpc-core  # or any subdirectory
lake exe cache get  # download prebuilt Mathlib (recommended)
lake build
```

### Requirements

- [Lean 4.28.0](https://leanprover.github.io/lean4/doc/setup.html) (via elan)
- Internet connection (for Mathlib download)

## Axioms

All formalizations use only standard Lean/Mathlib axioms:
- `propext` (propositional extensionality)
- `Classical.choice`
- `Quot.sound`

Some theorems are constructive and depend on no axioms at all.

## Author

Brett Reynolds

## License

Apache 2.0. See [LICENSE](LICENSE).
