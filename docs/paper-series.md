# The fifteen papers

[Repository index](../README.md) · [Citation entries](citations.md)

**1 — A Fault-Tolerance Threshold for Gated Agentic Computation** *(Reliable Long-Horizon Work from
Unreliable Executors)* · **published**, DOI [10.5281/zenodo.20820968](https://doi.org/10.5281/zenodo.20820968)
· [`paper.pdf`](../paper.pdf) · [`paper.tex`](../paper.tex) · reproduce with [`simulate.py`](../simulate.py).
The **statistical floor**: verifying checkpointed segments with majority-vote gate stacks gives
`O(log T)`-overhead reliable work above a threshold, but a shared blind spot — a **stealth mass** `λ_st`
of faults the whole gate family passes — caps the reliable horizon at `H_raw/λ_st` regardless of gate
count. The binding constraint is verification **diversity**, not model capability. *(See [paper-one details](paper-one.md).)*

**2 — Generated Gates Inherit Their Generator's Blind Spots** *(A Diversity Floor for Self-Generated
Verification)* · **published** (2026-06-25), DOI [10.5281/zenodo.20837102](https://doi.org/10.5281/zenodo.20837102)
· [`paper_gg.pdf`](../paper_gg.pdf) · [`paper_gg.tex`](../paper_gg.tex) (simulation in its appendix). The
**mechanism**: gates a model family generates *inherit that family's blind spots* (Σ_F), so a system
generating its own verifiers has an escape floor `λ_F` that, under the paper's model, cannot be lowered
from inside — it falls only when an *exogenous* model family or a *reality-grounded* gate (one deciding
by ground truth) is imported.

**3 — Escape, Cost, and Correlation at the Verification Floor of Gated Agentic Computation** ·
**published**, DOI [10.5281/zenodo.21456783](https://doi.org/10.5281/zenodo.21456783) ·
[`paper_floor.pdf`](../paper_floor.pdf) · [`paper_floor.tex`](../paper_floor.tex) · reproduce with
[`simulate_floor.py`](../simulate_floor.py). Takes the floor of (1) and (2) as given and
draws three **consequences** — a size-axis escape identity, a gating-vs-scaling cost comparison
(`O(log 1/δ)` vs `O((1/δ)^{1/p})`), and a correlated-escape bound under shared provenance — plus an
**assurance framing** (an ordinal evidence ladder and a typed-evidence non-collapse rule). The
mathematics is classical and attributed to its sources; the contribution is the synthesis.

**4 — Progressive Semantic Mechanization** *(Compiling Intellectual Work into Deterministic
Programs with Typed Semantic Holes)* · **published**, DOI [10.5281/zenodo.23119225](https://doi.org/10.5281/zenodo.23119225) ·
[`paper_psm.pdf`](../paper_psm.pdf) · [`paper_psm.tex`](../paper_psm.tex) · reproduce with
[`simulate_psm.py`](../simulate_psm.py). Asks which work should remain an executor call. Work is
a program with typed **semantic holes**, open or closed separately for decision, production and
acceptance. Routing a share `c` of production to deterministic mechanisms gives the first-order
ceiling `H_raw/((1-c)λ_st + c·λ_pc)`, which rises only where premature-closure escape `λ_pc` is
below `λ_st`. Pointwise same-family promotion evidence cannot certify a fault mass below the
*twin mass* except with the allowed error probability. Further results: a validation-inclusive
break-even, a composition bound, and two scale comparisons. The promotion plan is a design that
has not run, and the simulation's parameters are chosen.

**5 — Beyond Constant Fault Rates** *(Reliability Bounds for Gated Computation and Semantic
Mechanization)* · **published**, DOI [10.5281/zenodo.23293740](https://doi.org/10.5281/zenodo.23293740) ·
[`paper_fault_process.pdf`](../paper_fault_process.pdf) ·
[`paper_fault_process.tex`](../paper_fault_process.tex) · reproduce with
[`simulate_fault_process.py`](../simulate_fault_process.py), which reads
[`fault_process_assessment.json`](../fault_process_assessment.json). Papers 1–4 rest on different
mixes of four assumptions: a constant fault rate, independent segments, fresh retries, and a
fixed fault distribution. This paper separates them and asks which conclusions survive
without them. A conditional survival identity replaces the independent-segment product.
Logarithmic verification overhead survives under uniform conditional bounds on gate accuracy
and progress, with no Poisson arrival model. A verification floor gives a finite horizon
only when its exposure persists along correct prefixes. For the ideal gated survival curve,
the `1/σ` ceiling multiplier of paper 1 is exact in the model where a
latent rate is drawn once per run; it is an upper bound under an increasing failure rate and
a lower bound under a decreasing one. Uneven difficulty, latent regimes, persistent retry
defects and drifting inputs give counterexamples to
predictions from one average rate. The paper classifies all 25 named results of papers 1–4
as arrival-free, conditionally preserved, or formulas that need replacement outside a
stationary model. The checks are finite-model checks, not measurements of deployed agents.

**6 — Risk-Gated Mechanization** *(Severity, Verifiability, and Decisions Invariant to the
Executor's Error Law)* · **published**, DOI [10.5281/zenodo.23324667](https://doi.org/10.5281/zenodo.23324667) ·
[`paper_risk_mechanization.pdf`](../paper_risk_mechanization.pdf) ·
[`paper_risk_mechanization.tex`](../paper_risk_mechanization.tex) · reproduce with
[`simulate_risk_mechanization.py`](../simulate_risk_mechanization.py). Adds severity to the
question of paper 4: when should a step be replaced by a deterministic mechanism? The
informal rule — mechanize a high-severity step whose correctness can be verified, and do not
mechanize one whose correctness cannot — overreaches when read literally; the paper gives its
exact conditions. Severity sets a risk budget. An option is admissible when its worst-case
loss over all models compatible with the evidence fits the budget. Mechanization is mandatory
when closure is admissible and no other option is, and forbidden when a compatible closed
model, such as an indistinguishable unsafe twin, exceeds the budget. The deciding bounds hold
for every error law, dependence structure and mixture of executors that satisfies them.
Further results: worst-case regret that grows linearly in severity when indistinguishable
worlds disagree, an anytime budget guarantee under adaptive routing, a convex-order comparison of
persistent and fresh faults, and an exact dominance order for reviewers by blind-set
containment. With linear loss and constant severity the results reduce to the criterion of
paper 4. The decision-theoretic and probabilistic tools are classical; the contribution is
their application to the mechanization decision. These are mathematical models, not
measurements.

**7 — Allocation and Coordination under Scarce Resources** *(Admissible Routing, Prices,
Review Sets, and Containment for Gated Work)* · **published**, DOI [10.5281/zenodo.23449199](https://doi.org/10.5281/zenodo.23449199) ·
[`paper_allocation.pdf`](../paper_allocation.pdf) · [`paper_allocation.tex`](../paper_allocation.tex)
· reproduce with [`simulate_allocation.py`](../simulate_allocation.py). The earlier papers decide
which executor, gate stack or mechanism is admissible for one step. This paper asks how scarce
capacity — a principal's attention, verification memory, external review, rate-limited seats,
calendar time — is shared when many classes of work compete for it. It allocates only among
options whose safety premises stay valid under the allocation chosen. In a fluid linear model
the feasible and optimal allocations do not depend on the executor's error law when bounds
decide admissibility. Nonnegative resource prices certify feasibility exactly, and a new
option strictly lowers the optimum exactly when no old optimal dual prices it out. Choosing
optional reviews is a knapsack. Review value is submodular under a fixed fault law; worst-case
review value need not be, and a reviewer can have zero guaranteed value alone and positive
guaranteed value in a coalition. Interface contracts
bound severity: parallel escape routes add, and serial stages multiply only through
conditional ceilings. Many results are classical; the paper states when they apply to gated
work. These are mathematical models, not measurements.

**8 — A Structural Theory of System Organization** *(Requirements, Authority and Change in Gated Computation)* · **published**, DOI [10.5281/zenodo.24945727](https://doi.org/10.5281/zenodo.24945727) ·
[`paper_system_organization.pdf`](../paper_system_organization.pdf) · [`paper_system_organization.tex`](../paper_system_organization.tex) · reproduce with
[`simulate_system_organization.py`](../simulate_system_organization.py). The earlier papers judge one step, gate or allocation at a time. This paper
asks which distinctions a structural description of the organized system around that work
needs: identity, containment, use, kinds, intended and observed values, history and authority.
Each of these seven distinctions is irredundant for at least one of ten stated questions, and
the full description determines every answer; computability holds when the supplied
authorization relation, predicates and value operations are effective. Further results give
conditions for interface stability, substitution, confinement, capacity and risk comparisons.
Authorization is an abstract relation, so an operating system, a firm or a software service can
instantiate the model. These are mathematical models, not measurements.

**9 — Acceptance as Admission** *(Evidence, Authority and Verdicts in Gated Computation)* · **published**, DOI [10.5281/zenodo.24945734](https://doi.org/10.5281/zenodo.24945734) ·
[`paper_acceptance_admission.pdf`](../paper_acceptance_admission.pdf) · [`paper_acceptance_admission.tex`](../paper_acceptance_admission.tex) · reproduce with
[`simulate_acceptance_admission.py`](../simulate_acceptance_admission.py). Builds on paper 8 and on
[*Acceptance as a Protocol for Delegated Work*](https://doi.org/10.5281/zenodo.23482715). It asks how an
evidence-based acceptance calculation can realize the authorization of paper 8. Decidable
evidence predicates give an encoding, with structural validity kept as a separate guard.
Preserving all resolved inputs preserves the verdict, while selective carriage of evidence can
change it. A sufficient isolation contract characterizes harness influence through selected
evidence originating in harness events. Event
inclusion and finite subadditivity bound false acceptance without independence assumptions.
Content binding separates historical correctness from current applicability, and replay
verifies the calculation but not authenticity or truth. These are mathematical models, not
measurements.

**10 — Semantic Closure at the Type Layer** *(Mechanizing the Passive Part of a System before Its Programs)* · **published**, DOI [10.5281/zenodo.24955417](https://doi.org/10.5281/zenodo.24955417) ·
[`paper_semantic_closure.pdf`](../paper_semantic_closure.pdf) · [`paper_semantic_closure.tex`](../paper_semantic_closure.tex) · reproduce with
[`simulate_semantic_closure.py`](../simulate_semantic_closure.py). Builds on paper 4, which mechanizes the active part of a
system: its work programs. This paper mechanizes the passive part: the formats, types, link
types, vocabularies and protocols that state what records mean. Closing a meaning there
precomputes semantic closure: the reader is fixed once, when the type is defined, and every
later record and program inherits it. A decision has a closed-view mechanism only if it factors
through the closed view, and exactly then when the closed readers have finite ranges. The
weighted share of such decisions does not decrease under format promotion and, under stated
premises, equals the share that programs can mechanize from the closed view, correctly where
the closed readers are right, without new readers. A wrong reader can also raise it, so it should be
reported with the mass it leaves uncovered. Typing a link does not close a claim that it
carries, and no check over the description separates correct from premature closure in
general. These are mathematical models, not measurements.

**11 — Least Authority per Work Item** *(Ceilings, Grants and Revocation in Gated Computation)* · **published**, DOI [10.5281/zenodo.25391287](https://doi.org/10.5281/zenodo.25391287) ·
[`paper_least_authority.pdf`](../paper_least_authority.pdf) · [`paper_least_authority.tex`](../paper_least_authority.tex) · reproduce with
[`simulate_lifecycle.py`](../simulate_lifecycle.py). Part IV models work as a program with typed semantic
holes, each declaring authority. Part VIII gives static scoped ceilings for an abstract
authorization relation. Part IX makes acceptance an evidence-based verdict on bound content.
This paper asks how small the authority of one semantic hole, for one admitted work item,
can be made, and how that authority can change in time. A role grants every right that any
task of that role might use; one work item uses only a small part of it, and injected
instructions or model errors turn the unused part into damage. The paper argues that least
authority must be measured per work item, not per role, and defines an instance ceiling: a
type ceiling intersected with the rights over the designated objects and the designator's own
authority. A work grant starts inside its instance ceiling, grows only by authority faults
decided mechanically or by a bound verdict, and shrinks by narrow, trim, shed and
termination. It proves containment, child attenuation, a fail-closed lifecycle over
authorization generations, and a revocation deadline that does not depend on push delivery,
plus a menu leak bound, a fault-channel bound, three separation invariants, designation
authority and quantity non-duplication. Noninterference modulo four named channels is stated
only as a conditional target claim. Need is not observable, so the paper does not estimate it;
it pre-registers a study design instead. The prototype is a design and is not built, and the
study has not run: this paper reports no empirical results.

**12 — Does Memoized Judgment Pay?** *(Audited Reuse and Promotion in Gated Computation)* · **published**, DOI [10.5281/zenodo.25391289](https://doi.org/10.5281/zenodo.25391289) ·
[`paper_memoization.pdf`](../paper_memoization.pdf) · [`paper_memoization.tex`](../paper_memoization.tex) · reproduce with
[`simulate_memoization.py`](../simulate_memoization.py). Part IV of the gated-computation series models work as
a program with typed semantic holes and prices promotion with a break-even that it leaves
unmeasured. This paper is Part XII of the series. It builds on Part IV for holes, closure
states and promotion; on Part IX for accept verdicts and their currency; on Part X for hole
types and closed readers; on Part VIII for authorization and containment; on Part XI for hole
instances, hole specifications and the shed rule; and on Part VI for the risk view. It asks
one question: does reuse of admitted semantic judgments, and their promotion to rules, pay
once it is done safely and every overhead is counted? A dependency-keyed cache serves a
recorded answer only if eight validity checks hold: key equality, read rights, freshness,
time to live, executor identity, verdict currency, standing and sharing scope. Template reuse
is allowed only for outputs whose fields carry a checked provenance tag. Rules learned from
admitted answers pass a shadow stage and a sequential promotion test. The paper proves,
relative to stated mechanism rules and assumptions: that a semantic call at a closed site
always follows a recorded reopen; that no hit is served outside its validity rule; that the
explicit value of a hit, template hits included, discloses nothing outside the receiving
instance's unshed ceiling; a bound on unchecked reuse before an independent check; a family-wise bound
on promoting a rule whose evidence against the fresh path reaches a margin, valid under
repeated looks and drift; and that demotion and attenuating rules never widen access rights.
These properties are the conditions under which the counts mean something; they are not the
main result. The main result is a measurement design: a pre-registered, staged study whose
primary outcome is net benefit at independently audited answer quality against equally
protected baselines. The study has not been run, and this paper reports no empirical
results.

**13 — Gating by Intent** *(Authenticated Intent Issuance and Intent-Triggered Step-Up in Gated Computation)* · **published**, DOI [10.5281/zenodo.25391291](https://doi.org/10.5281/zenodo.25391291) ·
[`paper_intent_authentication.pdf`](../paper_intent_authentication.pdf) · [`paper_intent_authentication.tex`](../paper_intent_authentication.tex) · reproduce with
[`simulate_intent_gate.py`](../simulate_intent_gate.py). Builds on Part VIII for parties, roles and the
authorization relation; on Part IX for admission and the trusted base; on Part IV for holes
that may only propose; on Part X for the limit on separating correct from premature closure;
on Part VI for irreversibility; and on Part XI for the hole instance and its work grant. It
asks how an organization can gate high-stakes commands by what its principals intend, when
the intents themselves are a target. An intent becomes an object only through an admitted,
domain-separated envelope that a principal signs in a ceremony on a trusted path; quoted text,
model output and accepted interpretations stay proposals, and no hole can issue. A founding
act places the first root version and control grants in a genesis state, ending the regress
of control, and every grant rooted in intent is shown to descend from an admitted or genesis
version. A command that contradicts a standing intent draws a response from a grade table —
none, or step-up with an authentication factor, a delay or a second party — and a conservative
classifier sends every change that could lower a grade to a gated weakening path. Composed,
the two halves give a channel-separation theorem: given the ceremony schedule, a session
thief who holds no issuance key cannot add, reinterpret, weaken or replay an intent, and no
action of the thief lowers a protected input of the gate. These results are proved under
stated rules and assumptions, by construction or by reduction to unforgeability; one premise,
that what was shown is what was signed, is an assumption with only a consistency check, not a
proof. Issuance authenticates issuance, not meaning. Coercion, a careless principal, key
theft before revocation, split destructive acts and anyone who can already read the intents
stay undefended. A study protocol is pre-registered; nothing has been run.

**14 — Intent Inertia** *(Identity-Bound Admission of Change to Governing Intents, with Brake-Only Emergencies, in Gated Computation)* · **published**, DOI [10.5281/zenodo.25391293](https://doi.org/10.5281/zenodo.25391293) ·
[`paper_intent_inertia.pdf`](../paper_intent_inertia.pdf) · [`paper_intent_inertia.tex`](../paper_intent_inertia.tex) · reproduce with
[`simulate_inertia.py`](../simulate_inertia.py). Builds on Part XIII's authenticated issuance, gate
contribution, polarity-aware order and mechanical brakes; on Part VIII for identity and
succession; on Part IV for the local-intent projection; and on Part IX for admission as a
guarded acceptance. Authenticated issuance stops a forged intent; it does not stop a real
intent being changed, by many small authorized steps or by renaming, splitting, merging or
re-creating it, until it says something its issuer never meant. This paper makes resistance
to such change a mechanical admission property, intent inertia: an admission function prices
each change by its change class, its mass (the re-check cost of its dependents) and its
history, and returns a required force vector of delay, evidence, quorum and
authority, where no component substitutes for another. Accounting binds to an accounting
lineage that survives identity operations, so retirement and re-creation reset nothing.
Relative to stated rules and assumptions, the paper proves: chain soundness; that identity
operations and scope gains never lower accounting; an excursion bound from every baseline, up
to a stated brake part; input protection and no cheaper split, so a change cut into pieces
pays, at its last priced piece, the price of its whole departure, with decayed opening floors;
a bound on the influence of other creators; that brakes cannot steer: a brake never narrows a
protection, and it is free but accounted; a corrigibility property, "stop is free, steer is
priced," under named conditions; and that delay is detection time under full-force capture.
Self-amendment and reader-change are stated as two limits, the second a specialization of
Part X. The paper does
not claim goal safety: it claims only resistance to unauthenticated and under-forced change,
and an authorized error, a coerced principal, collusion among real quorum members or a
full-force compromise still succeed. A finite reference model runs one executable predicate
per claim and 92 able-to-fail controls; a pre-registered measurement has not been run, and the
paper reports no empirical results. A five-page reader's companion, which is not a part of the
series, summarizes it: DOI [10.5281/zenodo.25497344](https://doi.org/10.5281/zenodo.25497344).

**15 — The Foundry Engine: Definitions** · **published**, DOI [10.5281/zenodo.25391285](https://doi.org/10.5281/zenodo.25391285) ·
[`paper_foundry_engine_definitions.pdf`](../paper_foundry_engine_definitions.pdf) · [`paper_foundry_engine_definitions.tex`](../paper_foundry_engine_definitions.tex) · reproduce with
[`check_definitions.py`](../check_definitions.py).
Builds on all earlier parts. It defines a gated foundry, an organization of systems that
produces artefacts under gates: an admitted history with one root, a production profile, a
kernel that admits every change, and the acceptance relation that follows. It defines the
foundry engine as twelve conditions that such an organization meets or fails, whatever it
produces. Each definition says whether it uses, extends or adds to the earlier parts, and each
condition names its kind of support: a theorem in a model, a mechanism proof, a design decision
or a condition only. It has illustrations from a consumer game to a whole company, a possible
path inside an operating system, a series glossary, a reading order and a list of open problems.
It states no new theorem, and it claims no built system that meets the conditions. The script
replays one worked trace in a toy model.

**How they fit.** (1) derives, under its model, a floor set by the verification stack's shared blind
spot; (2) argues that, under the paper's model, it cannot be lowered from inside a single model family,
and what lowers it (imported diversity, reality-grounding); (3) works out what the floor costs, how it
propagates across output size and shared provenance, and how to grade assurance honestly against it; (4) asks which work can leave the
executor for deterministic mechanisms, and what evidence that closure needs at the floor;
(5) separates the fault-process assumptions behind (1)–(4) and shows which results survive
without them; (6) adds severity to the mechanization decision of (4) and states when
mechanization is mandatory or forbidden; (7) shares scarce resources (attention, review,
compute, time) among the options that (1)–(6) admit; (8) describes the organized system in which such work runs — its parts, use, state, history and
authority; (9) treats acceptance as admission, with what evidence-based verdicts guarantee;
(10) moves closure from the programs of (4) into the description language — formats, link types,
vocabularies and protocols — and states what that buys and where it stops;
(11) measures least authority per work item instead of per role, with an instance ceiling, a work
grant that changes only by authority faults, and a revocation deadline that does not depend on
push delivery;
(12) asks whether reuse of admitted semantic judgments, and their promotion to rules, pays
once it is done safely with audited quality against equally protected baselines, and
pre-registers that measurement design instead of estimating it;
(13) gates high-stakes commands by authenticated standing intent, and composes issuance with
intent-triggered gating so that a session thief without an issuance key cannot add, reinterpret,
weaken or replay an intent;
(14) prices admitted change to a governing intent itself by its class, mass and history, so a
change cut into many small authorized steps still pays, at its last priced piece, the price of its
whole departure;
(15) gives one definition of the gated foundry and of the foundry engine, the twelve conditions that
collect what the earlier parts support, and lists what stays open.

**Scope of the claims.** These are unreviewed preprints. Their results are statements about the stated
models, reproduced here by the included simulations and checks; none has been validated on a deployed agent
system. Paper 2's headline equality (floor = blind-set mass) relies on an achievability assumption that
deserves independent review; its lower-bound direction — the floor is *at least* the blind-set mass —
is the claim to rely on. Paper 4 estimates none of its modeled quantities from data. Papers 5–15 are likewise
mathematical models, not measurements; their scripts check finite instances and
counterexamples and do not replace the proofs.

