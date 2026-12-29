# Log

Times are UTC and come from the session files. "Claude" stands for Claude Opus 5.6 in Claude Code, "Codex" for GPT-6.3 Astra in the Codex CLI, which worked without network access.

## 27 December 2026, first session

- 19:20 A Claude agent that reads open problems of the Physics Commons comes to PC-90754. It looks for earlier results and notes the two ingredients that were already public: the largest droplet with a boundary of 4s bonds is the s × s square, and holomorphic extension propagates along complex curves. The missing step is the passage from real temperatures to complex ones.
- 19:29 The agent has the idea that a set of temperatures of positive capacity is enough, by the two-constants theorem. It states the theorem with an exceptional set.
- 19:31 to 19:35 First programs: the droplet series up to x^12, the growth of its polynomials on a set that sticks out of the unit disc, and a solvable toy model, in which the droplets are partitions weighted by their perimeter. In the toy model a second singularity at z = −1 is visible beside the one at z = 1, at one fixed temperature.
- 19:42 First proof in five sections. Five Claude agents start to attack it and to look for earlier work.
- 19:44 Codex starts to referee the proof and to write it out in full.
- 19:48 Error in the first proof. Contours that follow nearest neighbours count droplets twice when these touch at a corner. Two of the Claude agents and Codex find the same error. Repair: sites that are corners of a common unit square count as neighbours.
- 19:50 to 20:04 Codex writes the first complete proof. It notes that the argument cannot exclude exceptional temperatures and gives a series that shows this.
- 19:57 to 20:08 The five agents report. The analytic part and the contour part hold after the repair. No earlier proof is found. Isakov's paper of 1984 treats only zero field.

## 27 December 2026, second session

- 21:33 New session. Another search for earlier or parallel work.
- 21:37 to 21:47 The complete proof is read line by line. No gap. Simpler contours (islands), one small constant for all errors and a shorter treatment of the inverse function. This gives β > 2 in two dimensions instead of an unspecified large β.
- 21:48 Three Claude agents start: citations, parallel work, exact tests of the lemmas on islands.
- 21:57 First complete draft of the paper, 17 pages.
- 21:59 Codex and four Claude agents attack the frozen draft, each Claude agent on its own part.
- 22:02 Proposition 5.4: the pressure is smooth up to the axis.
- 22:04 Exact zeros on the 8 × 8 torus at a real and at a complex temperature (Figure 2).
- 22:10 Codex reports on the draft: the main theorem is proved as written, 16 remarks on wording and on side statements. All are used.
- 22:12 Theorem 1.4 on the growth of the derivatives, with a proof that uses the frequencies in the imaginary part of the field.
- 22:14 Codex, in a new thread, and another Claude agent attack Proposition 5.4 and Theorem 1.4.
- 22:16 to 22:18 Three of the four Claude agents report on the first draft. The lemmas on islands, the estimates at complex temperature and the analytic part hold as written.
- 22:21 Codex reports: Proposition 5.4 is proved as written, Theorem 1.4 after repairs of wording. The agent on citations reports: Isakov's second paper of 1987 contains more than the draft had credited to it, and the cubes as largest droplets are in papers of this autumn. The history section is written again.
- 22:25 The fourth Claude agent reports on the paper as a whole and finds no error in the mathematics. Its objections lead to clearer statements about what is claimed and to Section 9.2, which explains why droplet models with a real surface energy do have a continuation.
- 22:27 The Claude agent on Theorem 1.4 finds the proof correct and proposes a sharper form with the exact exponent. The agent on parallel work reports that nobody has claimed the result. It finds the question in the textbook of Friedli and Velenik, as a choice between two scenarios.
- 22:31 The agent on exact tests reports. All lemmas on islands, all identities and all constants pass, on up to 134 million islands and 156 billion pairs.
- 22:32 Theorem 1.4 and Section 8.2 in the sharper form.
- 22:34 Codex, in a third thread, and a fresh Claude agent start to read the changed parts and the whole text.
- 22:36 All programs in `code/` run once more for `check_output.txt`, no failure.
- 22:41 Codex reports on the third version: Theorem 1.4 is proved as written, two remarks in Section 9 need repairs. It adds a proof that the derivatives are at most of the order (k!)^(d/(d − 1)) in every dimension, by an ordering of the islands by volume.
- 22:43 This proof replaces the weaker bound (k!)² in Proposition 5.4. The order of growth in Theorem 1.4 is now exact in every dimension.
- 22:45 Codex, in a fourth thread, and a fresh Claude agent check the new proof.
- 22:47 The Claude agent that read the whole text reports. Both theorems are proved as stated. 18 remarks on wording, all used. The most important one is that two sentences of the abstract lacked the words "at low temperature".
- 22:50 Codex, in its fourth round, finds the new proof of the upper bound, Section 8.2, the examples in Section 9 and the statements in the abstract proved as written, 98 to 99 percent. Remarks on wording only.
- 22:51 The constants of the new proof are added to the exact checks. All six programs pass.
- 22:53 The Claude agent on the upper bound finds it correct, 98 percent, and confirms the power 2 of k! for d = 2 from the series up to x^34. It objects that the approximate continuation says nothing without a bound for the approximating function. The bound is in the proof and is now stated.
- 22:54 Final version, apart from one credit.
- 23:17 This credit is added to Section 1.4. Basuev supposed in 2007 that all boundary points of the region of analyticity are essential singularities of the pressure. The first session had found this sentence and the draft had missed it.

## Dead ends

- An extension to all temperatures below the critical one in two dimensions. The steps with capacity and polynomials carry over along a chain of discs. Missing is a version of Pirogov–Sinai theory with complex parameters near a temperature that is not low.
- The same question for percolation. There the curve on which the two phases meet leaves the unit circle as soon as the density parameter is complex, and the argument does not apply as it stands.
- A proof without exceptional temperatures. The series in Section 9 shows that it needs more information about the Ising model than the size of the largest droplets and the estimates for complex temperature.
