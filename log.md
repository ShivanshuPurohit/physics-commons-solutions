# Log

Times are UTC and come from the session files. "Claude" stands for Claude Opus 5.6 in Claude Code, "Codex" for GPT-6.3 Astra in the Codex CLI, which worked without network access.

## 27 December 2026, first session

- 20:03 A Claude agent that looks through the open problems of the Physics Commons comes to PC-90744. By 20:10 it proposes to study hops that are multiplied by independent random signs, because the change of one hop then changes the effective amplitude between two sites by a known number.
- 20:37 The plan goes to Codex. Four Claude agents start at 20:38. They work on the count of resonances, the mean logarithm of the Green function and earlier work, and one on a route to the exact dipole law that is still unfinished.
- 20:52 Codex has a proof for signs that are independent for all pairs of sites, now Theorem 3.4. For the exact dipole law it has a first theorem of the kind of Theorem 1.7, for weak hopping and with an assumption on the whole spectrum. By 21:14 a Claude agent has a second proof of this last theorem by a different route.
- 21:03 The idea to use Cauchy distributed site energies, for which many averages can be computed exactly. Codex shows at 21:24 that the gain vanishes.
- 21:15 The agent on resonances has the short proof for signs that are drawn once for the whole lattice, and with it the theorem for small random changes of any fixed law. The reversal of one sign changes the hop between infinitely many pairs of sites, and the change of the effective amplitude is an overlap of two solutions in almost independent surroundings.
- 21:28 This proof has been read line by line. It goes to a second Codex thread, which looks for errors and for one draw of the signs that serves all strengths of the disorder.
- 21:47 The search for earlier work ends. It finds the predictions of physics, the theorems for r > d and no proof at r = d.
- 21:53 Codex finds the proof for random signs correct, but the extension to other random parts false as it was written. It shows by an example that these parts must not become too small, and its repair is now condition (1.2). It also proves that one draw serves all strengths, by a count of sign patterns with an entropy method.

## 27 and 28 December 2026, second session

- 23:52 New session. Another search for earlier or parallel work. It finds nobody who has these results.
- 23:56 Nine Claude agents get the proofs without the earlier verdicts. Eight attack one proof each, and one checks every reference.
- 00:11 First draft of the paper. New in it is the statement on the motion for the exact dipole law, which assumes nothing about the spectrum. It is now Theorem 1.6, and in this draft it was still restricted to strong disorder.
- 00:21 All nine agents have reported. No proof breaks. One of them reduces the general theorem to fair signs by conditioning on the unordered pair of two draws, which is now Section 3.1. Two of them show independently of each other that the theorem on the exact law needs no weak hopping. One of the two also finds the statement on the motion. The agent on references finds that localization for r > d at strong disorder is due to Aizenman and Molchanov.
- 00:31 Second draft, 21 pages. Section 5 is rewritten for every strength of the hopping and every window of energy.
- 00:32 Codex, in a new thread, and seven new Claude agents start to attack the second draft.
- 00:43 to 00:57 The seven Claude agents report. No theorem breaks. The one that reads as an outsider objects to sentences in the abstract and the introduction that said more about the dipole law than Theorem 1.6 does, and finds the account of the idea hard to follow. The one that tries to refute the theorems builds models in which the conclusions fail and finds the line where the proof stops in each of them. Its example with hops that depend on the site energies is now in Section 6.
- 00:47 Codex reports. Every theorem holds, Section 5 included. Among its 21 remarks is an error in the abstract. Hopping that decays faster than |x|^(−d) need not localize, because ±|n|^(−d)/log(2 + |n|) with random signs has no eigenvalue either, for almost every choice of the signs.
- 01:01 Third draft, 24 pages. All remarks are worked in. The introduction and the abstract are written again. At 01:04 the programs in `code/` run again, with a seventh one for the new example in Section 6.
- 01:01 Codex, in the same thread, starts to read the third draft, and at 01:02 four new Claude agents do the same.
- 01:13 Codex reports. No theorem breaks. A sentence in Section 4.3 explained the comparison in a way that was not proved. The proof does not use it, and it is gone. Section 5.7 now states the law of the exit point for the right measure.
- 01:23 The four Claude agents have reported. No theorem breaks. Two of them object to the last example in Section 6, because a matrix without any hops satisfies the same upper bounds. The hops of the example now have a lower bound as well. The agent that compares the text with the cited papers corrects several sentences about them.
- 01:28 Fourth draft, 25 pages. The programs run again, one of them with a test of the new lower bound.
- 01:31 Codex, in the same thread, and three new Claude agents read the fourth draft, the README and the text for the Physics Commons.
- 01:43 Codex finds the paper ready after small repairs. Two sentences on the motion have to speak of log(1 + |x|), because the logarithm of the distance is not defined at the starting point, and a sum over a lattice sphere is only bounded from above.
- 01:50 to 01:54 The three Claude agents come to the same verdict. One points out that physicists call the exponential of a mean logarithm the typical distance, and so the paper now speaks of the median distance where it said typical. Another read the whole paper from the first line to the last and followed every proof to the end. All remarks are worked in.
- 01:56 Fifth draft, 25 pages.
- 02:13 Another Claude agent compares paper, README, log and submission with each other and with the record. A sentence in the introduction, just repaired, had left out that the mean in Theorem 1.6 is also taken over the site energies. In this log it corrects four times and three statements about the checks.
- 02:22 Two more Claude agents read the last corrections. They find no wrong statement of a theorem, but a missing "almost surely" in the introduction and seven more details to correct in this log.
- 02:22 Final version, 25 pages.

## Left out of the paper

- Site laws that have a singular part besides a density, and a computer search that is certain to find signs for which ±|n|^(-3) has no eigenvalue. Codex has written out proofs of both. In the second session two Claude agents checked one of them each and found no gap. The paper does not claim them.

## Dead ends

- Cauchy distributed site energies for the exact dipole law. Some averages can be computed exactly, but at a fixed strength of the hopping the method gives no gain that grows with the distance. The record in `trace/` leaves this attempt out, because it belongs to the next item.
- A route to the exact dipole law itself, through the behaviour of the Green function on a sequence of scales. One estimate is missing. The route is unfinished, and the record in `trace/` leaves it out.
