## 6. Research methodology and maintenance rules

[↑ Back to table of contents](../README.md#table-of-contents)

The repository distinguishes established mathematics, open research, independent verification and registry review. The scientific chapters are cumulative; the roadmap is prospective. These rules apply to the README and all linked documentation.

### 6.1. Scientific record and navigation

[↑ Back to table of contents](../README.md#table-of-contents)

**Maintain the scientific record.** Chapter 2 (Work in progress) temporarily collects acquired results and intermediate steps toward the current target theorem before the verified results are summarized in Chapter 1. Results may be summarized in Chapter 1 only at the author's explicit request. Explain the assumptions, precise conclusions, proof scope and limitations. Preserve previous results, historical registrations and original research objectives. Update the canonical §4 module list whenever source imports change. Review the Table of Contents and check links when sections are added, renamed, archived or reorganized. Keep the active README aligned with the current document structure; preserve historical navigation in the archived documents. Retain stable numbering; a gap in the active roadmap may indicate a completed section, not missing mathematics.

**GitHub navigation.** Use native Markdown links in the main Table of Contents, with repository-relative paths and exact heading fragments. Avoid linked HTML summaries and branch-specific blob URLs. The active README and its Table of Contents must use only the native heading anchors of the current documentation. Remove obsolete HTML anchors and update internal links to the correct active destinations. Preserve historical anchors and compatibility aliases in archived documents, not in active documentation. Verify each destination against the actual heading; before merge, also check rendered navigation on GitHub.

**Mandatory pre-merge documentation review.** Before proposing the merge of any pull request, reread the entire README and every documentation chapter linked from its Table of Contents, not only the files changed by the pull request. Check all statements against the latest verified results, current research priorities and remaining open questions. Correct obsolete or contradictory statements before proposing the merge, while preserving historical results and verbatim registered descriptions in their explicitly identified historical scope.

### 6.2. Roadmap policy: remaining work only

[↑ Back to table of contents](../README.md#table-of-contents)

- **Completed and documented:** remove the objective and its completed checklist from the active roadmap; retain the verified result in Chapter 2 until it is summarized in Chapter 1. Summarizing results in Chapter 1 requires an explicit request from the author. Do not duplicate the proof narrative in the roadmap.
- **Partly completed:** keep only unresolved obligations and a short link to the established result when its scope or dependency matters.
- **Paused or deferred:** keep the unresolved goal and clearly label its priority; postponement is not cancellation.
- **Superseded or ruled out:** remove obsolete tasks from active work, record the reason and link to the theorem or decision. Preserve the historical proposal, not a misleading open checkbox.
- **History:** archive former cumulative roadmap material separately and retain historical anchors within the archive. Keep active documentation self-contained and free of links to the historical archive and superseded milestone labels; consult archived material only when needed. Never erase a proved result or a genuinely open question while shortening the roadmap.

Apply this policy to every research roadmap, regardless of the research track, topic or current priority. The roadmap should show what remains to be proved, why it matters, its dependencies and current priority.

### 6.3. Verification and Palomar packaging

[↑ Back to table of contents](../README.md#table-of-contents)

**Official Palomar submission guidelines.** Before preparing or revising any Palomar submission, consult the current official [How to Submit guidelines](https://palomar-registry.org/how-to-submit). Prepare Challenge.lean, Solution.lean, formalization.yaml and the corresponding Comparator configuration in accordance with the applicable requirements and recommendations. Check compliance again before submission; successful local Lean and Comparator checks do not replace the registry's submission requirements.

Never mark a result as verified before its required checks have succeeded. Distinguish full Lean/Mathlib proof checking, independent Comparator verification of the selected statements, registry review and independent human scientific assessment. None alone establishes novelty or experimental relevance.

Preserve a separate Comparator inside each `palomar/<candidate>/` directory, preserve predecessor packages, and never place a redundant Comparator at the repository root. Preserve registered executive-summary descriptions verbatim where the packaging audit compares them with historical metadata. Explicitly mark their historical scope and document later results separately. Do not edit archived metadata merely to make a changed historical summary pass. For a new candidate, keep its executive-summary description, active formalization description and candidate snapshot identical.

### 6.4. Plain English and scientific documentation

[↑ Back to table of contents](../README.md#table-of-contents)

Keep the README and linked scientific documentation cumulative and readable in plain English. Explain each result's mathematical meaning, assumptions, exact conclusions, limitations and relationship to earlier theorems. Retain useful formulas and Lean declaration names, with accessible explanations. Distinguish established results from conjecture, exploratory computation and application hypotheses. Review obsolete status sentences and open-problem descriptions when later proofs resolve them without erasing historical context.

Do not include commit hashes, pull request references, numbered CI runs, build logs, failed proof attempts or operational development chronology in the README. Such provenance belongs in repository history, CI records or separate technical notes. Keep existing Palomar registry identifiers and links, since they identify independently registered mathematical statements. Report verification status and scope without operational identifiers.

### 6.5. Scientific significance and mathematical distinctiveness

[↑ Back to table of contents](../README.md#table-of-contents)

Before selecting a new target theorem in either research track, identify the scientific question it addresses, examine relevant results in the literature, and articulate the expected mathematical contribution beyond established general theorems and previously proved results.

When applying a general theorem to the Ammann–Beenker graph, investigate whether the application reveals a substantive geometric, spectral or dynamical consequence specific to the model, or a broader mathematically significant distinction. Identify the assumptions and limitations of the proposed contribution, and distinguish a new mathematical consequence from a new formalization or a direct application of known results. Treat anticipated contributions as research objectives, not established claims.

Formal verification establishes mathematical correctness within the formalized scope, but does not by itself establish novelty or scientific significance. Reassess the contribution as the research develops and compare the established results with the relevant literature under [C3 (§5.9)](research-roadmap.md#59-c3--independent-verification-and-scientific-assessment).
