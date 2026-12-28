# Exponential Energy: Lean formalization

Source companion to Alex Chengyu Li, *Exact Configurations and Collision
Scales for Exponential Energy*, https://doi.org/10.5281/zenodo.22651089.

The mathematical sources are unchanged from the checked whole-paper source
set. The package uses Lean 4.30.0 and the pinned Mathlib revision in
lake-manifest.json. All 245 project modules are included. The portable Lake
configuration selects WholePaperKernelRoot rather than the earlier small-n
development targets. Only the build configuration and dependency-directory
location have been adapted for distribution; the proof sources are unchanged.

With Git and elan installed, extract this archive and run from its root:

```text
lake exe cache get
lake build ExponentialEnergyKernel.WholePaperKernelRoot
```

The root imports the seven result modules and audits eleven named consumers.
Its source requires that their axioms belong to propext, Classical.choice and
Quot.sound. See ENDPOINTS.md for their mathematical scope. SOURCE_MANIFEST.json
lists the exact distributed bytes; verify them with:

```text
python verify_source_manifest.py
```

The archive contains authored proof source, not compiled outputs or bundled
third-party dependencies. The portable recipe has been inspected against the
checked source set; it has not been executed in a clean public installation.
Machine verification is distinct from mathematical originality and independent
human peer review.

The authored code is licensed under MIT. Dependency licenses apply separately;
dependency repositories and revisions are recorded in lake-manifest.json.
