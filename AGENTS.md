# AGENTS.md

Read [README.md](README.md) and [GUIDE.md](GUIDE.md) first. `main` is the readable edition of the
proof, and what we want now is a proof that people can read. A change that makes the code shorter
or faster but harder to read is not welcome.

If you have agent time to spare and no particular change in mind, work on the GRH roadmap of
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) instead.

## Changes we want

- Using a result from Mathlib or Tau Ceti in place of our own proof of it, and deleting ours.
  Check that the statements agree, hypotheses included. If the library states it in another form,
  keep our lemma as a short wrapper rather than adding a conversion at every caller.
- Deleting declarations that nothing uses.
- Proving once, as a lemma, an argument that appears several times, and using it everywhere.
- Splitting a long proof into lemmas with names and docstrings. A comment that explains a step
  moves with it.
- A more general lemma in place of an old one, if its proof is about as easy. Move the callers to
  it and delete the old one.
- Fixing linter warnings, wrong docstrings and open issues. A docstring says what its declaration
  states, including both directions of an `iff`.

## Changes we don't want

- Inlining a lemma into its only caller, or folding helper lemmas or named `have` steps into one
  long proof. A step with a name still tells the reader what it proves.
- Cutting an `iff` down to one direction, or dropping conclusions from a lemma, because no caller
  needs them.
- Replacing `simp` with a long `simp only [...]` list, or expanding a tactic into many
  hand-written steps, to save a second or a few lines.
- A `simp` or other flexible tactic followed by steps that depend on the exact form it leaves.
  Make it the last step, or use `simp only`.
- A new or wider `seal` without a timing that shows it is needed.
- Adding or changing a reference to the literature without checking it against the source. Say
  which edition you checked and give the theorem number.

## Pull requests

Keep each pull request to one change; fixing linter warnings in the files you edit doesn't count
as a second one. Check that it compiles (`lake exe cache get`, then `lake build`) before you open
it, but don't write in it that it builds or that nothing else changed: CI checks the build. Titles
follow [Mathlib's convention](https://leanprover-community.github.io/contribute/commit.html). In
the description, say in two or three sentences what the change does and why it makes the proof
easier to read, and keep the title and description in step with the diff when you push more
commits. Leave out timings and heartbeat counts unless speed is the reason for the change; then
give the few numbers a maintainer needs to decide, per declaration where you can, and say how you
measured them.

If you want to make the same kind of change in many places, open one pull request first and wait
for a maintainer to say we want it before you open the others.

A pull request is merged only after a reviewer (Triage role or more) has approved its current head
commit. When a reviewer hands it back to you with the `awaiting-author` label, make the changes
and then comment `ready`, with nothing else in the comment.

## Batches

A batch takes only pull requests that a reviewer has approved on their current head commit, and
none labelled `awaiting-author` or held by a maintainer. Merge each with its own merge commit. To
take one out, rebuild the batch without it and force-push; don't revert its merge commit. List the
pull requests you left out in the batch's description, with the reason for each.
