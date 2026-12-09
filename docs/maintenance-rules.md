## 6. Research methodology and maintenance rules

[↑ Back to table of contents](../README.md#table-of-contents)

These rules apply to both research tracks, the README and all linked documentation, and to every contributor, including AI agents. Keep open research, established mathematics, formal verification, registry review and independent scientific assessment distinct. Follow the research cycle in [§6.6](#66-research-workflow).

### 6.1. Scientific record and navigation

[↑ Back to table of contents](../README.md#table-of-contents)

**Scientific record.** Preserve previous mathematical results, their references, historical registrations and original research objectives. Chapter 1 is the cumulative consolidated scientific record; Chapter 2 is the temporary record of current research (see §6.6). Update the canonical Chapter 4 module catalogue whenever source imports change.

**GitHub navigation.** Use native Markdown links in the main Table of Contents (TOC), with repository-relative paths and exact heading fragments. Avoid linked HTML summaries, obsolete HTML anchors and branch-specific blob URLs. Whenever sections are added, renamed, archived or reorganized, update the TOC and affected internal links; verify destinations against actual headings. Keep the active README aligned with the current documentation. Preserve historical navigation, anchors and compatibility aliases in archived documents rather than in active documentation. Retain stable numbering of results and research objectives; a gap can indicate a completed objective.

**Mandatory pre-merge documentation review.** Before proposing the merge of any pull request, reread the entire README and every documentation chapter linked from its TOC, not just the changed files. Check statements against the latest verified results, current priorities and open questions; correct obsolete or contradictory statements while preserving historical results and verbatim registered descriptions within their explicitly identified historical scope. Check rendered navigation on GitHub before merge.

### 6.2. Roadmap policy: remaining work only

[↑ Back to table of contents](../README.md#table-of-contents)

Chapter 5 lists remaining scientific objectives, their motivations, dependencies and priorities. Milestone identifiers are stable references, not a prescribed execution order or a guarantee of success. Apply this policy to all roadmaps:

- **Completed and documented:** remove the objective and completed checklist from active work once the verified result is documented in Chapter 2 or Chapter 1. Do not duplicate the proof narrative in the roadmap.
- **Partly completed:** retain only unresolved obligations and a short link to the established result when its scope or dependency matters.
- **Paused or deferred:** retain the unresolved objective and label its status; postponement is not cancellation.
- **Superseded or ruled out:** remove obsolete active tasks, record the reason and link to the relevant theorem or decision. Preserve the historical proposal, not a misleading open checkbox.
- **History:** archive former cumulative roadmap material separately, retaining historical anchors within the archive. Keep active documentation self-contained and free of links to the historical archive and superseded milestone labels; consult archived material when needed. Never erase a proved result or a genuinely open question while shortening the roadmap.

### 6.3. Verification and Palomar packaging

[↑ Back to table of contents](../README.md#table-of-contents)

**Verification status.** Never mark a result as verified before its required checks have succeeded. Report full Lean/Mathlib proof checking, independent Comparator verification of selected statements, registry review and independent human scientific assessment separately. None alone establishes novelty or experimental relevance.

**Official Palomar submission guidelines.** Before preparing or revising a Palomar submission, consult the current official [How to Submit guidelines](https://palomar-registry.org/how-to-submit). Prepare Challenge.lean, Solution.lean, formalization.yaml and the corresponding Comparator configuration in accordance with applicable requirements and recommendations. Check compliance again before submission; successful Lean and Comparator checks do not replace the registry's submission requirements.

**Package integrity.** Preserve all Palomar-related files within each `palomar/<candidate>/` directory, including the Comparator configuration, Challenge.lean, Solution.lean, formalization.yaml and any other submission-related files. Preserve predecessor packages in their entirety. Keep exactly one canonical metadata file per candidate, at `palomar/<candidate>/formalization.yaml`. Never place a redundant Comparator or `formalization.yaml` at the repository root. The root `README.md` is the canonical scientific record; the package README describes the candidate and its verification. Pass explicit per-candidate paths to validation and registration tools. Research candidates may be packaged before consolidation, but their verification status and unresolved submission requirements must be explicit. Preserve registered executive-summary descriptions verbatim in their historical candidate packages and proof records. For expressly authorized notation-only revisions to the visible scientific narrative, apply the exact historical-description comparison specified in §6.4; explicitly identify historical scope and document later results separately. Do not edit archived metadata merely to make a changed historical summary pass. For a new candidate, keep its executive-summary description, active formalization description and candidate snapshot identical.

### 6.4. Plain English and scientific documentation

[↑ Back to table of contents](../README.md#table-of-contents)

Keep the scientific documentation cumulative and readable in plain English, including for readers who do not read Lean code. Explain the mathematical meaning, assumptions, precise conclusions, dependencies, proof scope, limitations and relationship to earlier results. Retain useful formulas, references and Lean declaration names with accessible explanations. Distinguish conjectures, incomplete arguments, exploratory computations and application hypotheses from established results. Update obsolete status statements and open-problem descriptions as proofs resolve them, without erasing historical context.

**Explicit mathematical notation.** Define every symbol and nonstandard operator when first used in a formula or in its immediately accompanying explanation. Specify variables, parameters, functions, domains, quantifiers, norms, relevant units, and the meaning of subscripts and superscripts where needed. State hypotheses and inequalities explicitly enough that a reader can interpret and check the claim without reconstructing the notation from formal source code. If a symbol is reused with another meaning, norm or domain, define the new interpretation locally. Distinguish exact values from approximations, dimensionless coefficients from dimensional bounds, and proved estimates from supplied assumptions or prospective applications. Prefer a continuous explanatory narrative that introduces each quantity and its meaning at its first occurrence, in the order needed to understand the argument. Use a concise local notation table only when it improves readability; it must not replace explanations at first use. Present a proof-flow diagram after the corresponding explanation when it helps summarize the logical structure. In an audit, check both formula correctness and the completeness and consistency of its notation.

**Notation style.** Use readable Unicode mathematical notation as the standard for scientific Markdown and reader-facing metadata: ordinary mathematical symbols, subscripts and superscripts where available, clear spacing, and separate lines for important equations. Break long expressions into named, explicitly defined components when this improves clarity. Explain domain conditions in plain scientific English. Preserve legibility even in renderers that do not support LaTeX. Use typeset mathematics only when necessary and demonstrably clearer in the intended renderer; do not expose raw LaTeX commands or delimiters in scientific prose. When a dimensionless coefficient multiplies a physical or geometric scale, show that product explicitly and define the factors, units, hypotheses and whether the expression is an admissible bound or an exact optimum. Check both rendered Markdown and plain-text readability, including table cells and mobile-width layouts.

Apply this rule to new and expressly revised scientific descriptions, including the active Palomar metadata description. Preserve mathematical meaning, scope and limitations, and maintain the verbatim equality of the active executive summary and metadata required by §6.3. Supplement preserved historical scientific descriptions without rewriting historical submission metadata or packages. When the author expressly authorizes notation-only editorial revisions to an earlier scientific description, retain the exact historical description in its original package and proof record. The documentation audit must check the visible revision against that exact text using only the explicitly approved formula substitutions; keep every other character of the scientific description unchanged. The active candidate's verbatim summary and metadata equality remains mandatory.

Chapter 2 is a progressive mathematical account of the current research, not a programming diary. Do not include commit hashes, pull request references, numbered CI runs, build logs, failed proof attempts or operational development chronology in the README. Such provenance belongs in repository history, CI records or separate technical notes. Keep existing Palomar registry identifiers and links because they identify registered mathematical statements; report verification status and scope without operational identifiers.

### 6.5. Scientific significance and mathematical distinctiveness

[↑ Back to table of contents](../README.md#table-of-contents)

Before selecting a target theorem in either track, identify the scientific question, examine relevant specialist literature and articulate the expected contribution beyond established general theorems and previously proved results.

When applying a general theorem to the Ammann–Beenker graph, investigate whether the application reveals a substantive geometric, spectral or dynamical consequence specific to the model, or a broader mathematically significant distinction. Identify the assumptions and limitations of the proposed contribution; distinguish a new mathematical consequence from a new formalization or a direct application of known results. Treat anticipated contributions as research objectives, not established claims.

Formal verification establishes mathematical correctness within the formalized scope, but does not by itself establish novelty or scientific significance. Reassess the contribution as the research develops and compare established results with the relevant literature under [independent verification and scientific assessment](research-roadmap.md#c3--independent-verification-and-scientific-assessment).

### 6.6. Research workflow

[↑ Back to table of contents](../README.md#table-of-contents)

The research cycle connects [Chapter 5 — Roadmap](research-roadmap.md#5-research-roadmap-and-open-questions), [Chapter 2 — Work in progress](work-in-progress.md#2-work-in-progress), [Chapter 1 — Scientific record](../README.md#1-research-overview-and-main-results) and [Chapter 4 — Building and verification](building-and-verification.md#41-canonical-lean-module-catalogue). Each new session or contributor should use the current documentation to resume the same research process.

1. **Selection.** Consider a remaining milestone in Chapter 5. Study the relevant literature and assess the expected scientific contribution, dependencies and feasibility under §6.5 before investing in formalization.
2. **Designation.** The author explicitly designates the next research target. Record the chosen milestone, scientific motivation, proposed theorem, assumptions and intended conclusions in [§2.1](work-in-progress.md#21-current-target-theorem). State unproved claims as research targets. Until a target is designated, do not begin a new proof program on the project's behalf.
3. **Development.** Decompose the target into mathematical steps and develop, prove and formalize them progressively. Accumulate the intermediate results in [§2.2](work-in-progress.md#22-intermediate-steps), explaining their purpose, precise statements, assumptions, dependencies, proof scope, limitations and verification status, with references to the corresponding Lean declarations where available. Keep Chapter 2 current as results are acquired, rather than reconstructing the argument only at the end.
4. **Assessment.** Verify each result at the appropriate stage under §6.3 and periodically reassess the scientific contribution under §6.5. If new findings reveal an obstruction or a more meaningful direction, document them and propose a revised target; obtain the author's agreement before materially changing the designated objective. Preserve established intermediate results even if the original target is not attained.
5. **Consolidation.** Once the target has been established and verified, retain the acquired mathematical results in Chapter 2 until the author explicitly requests consolidation in Chapter 1. Only then summarize the established results in Chapter 1, preserving their mathematical content, scope, limitations, historical record and formal references. A proved result is not automatically a consolidated result. Registration in the Palomar Registry is a separate process and is not required for consolidation.
6. **New research cycle.** Keep the roadmap and module catalogue aligned with acquired results throughout the cycle, following §§6.1–6.2. After authorized consolidation, ensure that the results and references formerly in Chapter 2 are preserved in Chapter 1 or its linked scientific documentation before resetting Chapter 2. Retain unresolved objectives in Chapter 5; leave the next target undesignated until the author selects it.

The author controls both the designation of a new research target and the consolidation of acquired results. Formal verification, scientific assessment and registry registration remain distinct throughout the cycle.
