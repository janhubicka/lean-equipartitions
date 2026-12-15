# Weighted multidimensional Hales–Jewett / Graham–Rothschild

A possible alternative organization of the proof in the paper. The manuscript
remains unchanged. The character-density corollary has a separate checked Lean
module. The direct weighted partition result for a fixed arity is checked
in [`WeightedProfiles.lean`](../../Equipartitions/WeightedProfiles.lean),
as is the simultaneous weighted word statement `weightedWords`. For
simultaneous arities the Lean proof uses repeated uniform profile embeddings
(`weightedFusion`); the one-tail proof below uses first-occurrence fusion
instead and has not been separately formalized.

## Arbitrary positive character densities

For any positive rational numbers `ρ(a)` with sum `1 − α`, the full
conclusion of Theorem 1 holds with constant counts `N ρ(a)`, still with
equal counts among the formal group symbols, and with arbitrary constant
prefix. No invariance of `ρ` under the group is necessary.

Clear denominators: give the variables total positive integer weight p and
give each a positive integer weight r(a). Put B = p + |A| and
T = p + Σ_a r(a). Apply Theorem 1 at density p/B with the given prefix,
at some length L. Repeat every evaluated word B times, then append
L(r(a)−1) copies of each letter a in a fixed order. Pull the coloring of
length TL back along this operation. The same operation on the resulting
variable word gives pL variable positions, each group symbol with
multiplicity pL/|G|, and r(a)L constant positions of type a. It preserves
the prefix and orbitwise monochromaticity.

The integer-weight and rational-weight formulations are formalized in
[`CharacterDensity.lean`](../../Equipartitions/HalesJewett/CharacterDensity.lean).
Strict positivity is necessary for arbitrary prefixes.

## Weighted word theorem

Let A be a finite nonempty alphabet, let s ≥ 1 and let r(i) > 0 be
integer weights for i < s, with sum T. Given a word x : s → A, its
weighted content at a is Σ_{x(i)=a} r(i). Its first-occurrence list is the
list of distinct letters in their order of appearance.

For every finite palette there is a length N divisible by T such that for
every coloring χ of A^N there is a rigid surjection P : N → s with

- |P⁻¹(i)| = N r(i)/T for every i;
- χ(x ∘ P) = χ(y ∘ P) whenever x,y : s → A have equal weighted
  contents and identical first-occurrence lists.

Here rigid means that the labels first occur in increasing order.

This is simultaneous in the coarsening profile and in the number of used
letters. In particular with A = k and x,y rigid surjections the
first-occurrence condition disappears. Hence both homogeneous and
prescribed-profile dual Ramsey follow immediately, without a second
splitting or cofinality argument. It also implies the ordered parameter-word
version by taking the parameter symbols (including group labels) as the
alphabet, as in the manuscript's concluding remark.

## Proof by first-occurrence fusion and one weighted completion

The case T = 1 is trivial; henceforth T ≥ 2.

**1. First-occurrence fusion.** Choose d ≥ s so that the ordinary finite
dual Ramsey theorem holds simultaneously for all k ≤ min(s,|A|), with a
palette indexed by pairs (b,m), where b is an ordered list of k distinct
letters from A and m is a positive integer vector of length k summing
to T. Specifically, any such vector colorings of the rigid surjections
d → k admit a common rigid E : d → s, on whose rigid k-class
coarsenings the respective vector color is constant. This is just finite
fusion: choose lengths successively by the ordinary dual Ramsey theorem,
then pull the colorings back through the witnesses in reverse order.
Once a color is constant on all k-class coarsenings it stays constant
under further coarsenings. The ordinary finite dual Ramsey theorem
itself is proved from ordinary Hales–Jewett by the first-occurrence
induction in Dual.lean. Thus no other Ramsey theorem is needed.

**2. One tail stabilization.** Put n = dT and m = n−d. Color a word
u ∈ (d^m)^N by the vector of χ(f ∘ u₀) for all f : d → A,
where u₀ reads coordinate zero of each of the N blocks. Use Theorem 1
with the coordinate action of S_m on d^m, variable density m/n,
and prescribed first d symbols (i,...,i), i < d. Read the resulting
formal word w as a map π : N → n:
a constant block contributes its zeroth letter, and λ_σ contributes
d + σ⁻¹(0). Each index below d is used N/n times because the
constant block frequencies are equal; each index at least d is also
used N/n times because the group symbols are equally frequent.
Thus π is uniform and fixes the first d positions.

If two words x,x' : n → A agree on their first d positions f, use no
letters outside the image of f, and have identical contents, lift
the tails by the same right inverse of f on its image. The lifted
tails differ by a coordinate permutation. The f-entry of the
vector coloring therefore yields χ(x ∘ π)=χ(x' ∘ π).

**3. Weighted completion.** For every rigid x : d → k define its
(b,m)-entry as χ on any length-n extension of b ∘ x using exactly
d m_j copies of b_j, composed with π. Such extensions exist because
m_j ≥ 1; Step 2 makes the entry independent of the extension.
Obtain E from Step 1. Extend E to a word v : n → s using exactly
d r(i) copies of i (possible since r(i) ≥ 1). Set P=v ∘ π.
It is rigid because its first d entries equal E, and it has the
required fiber sizes.

For any x : s → A, write x=b ∘ f where b is the first-occurrence
list and f : s → k is rigid. Let m_j=Σ_{f(i)=j} r(i).
The word x ∘ v begins with b ∘ f ∘ E and has d m_j copies of b_j.
Its color after composition with π is precisely the (b,m)-entry
of the color of f ∘ E. By Step 1 this depends only on b and m.
That proves the theorem.

## What has changed relative to the manuscript?

This establishes the word-level, weighted, simultaneous conclusion directly
with only one balancing operation, without first passing through the
homogeneous dual Ramsey theorem or splitting homogeneous classes into
prescribed rational profiles. One can present the whole argument as a
multidimensional theorem with ordinary HJ first-occurrence fusion and one
tail stabilization; no structural partite systems need be defined.

It does *not* eliminate the mathematical operation currently called the
Partite lemma: Step 2 is precisely its one-coordinate argument, integrated
into the proof. A plain rectangular product of HJ lines does not control
the ordered first occurrences needed for parameter-word substitution.
The stronger formulation should not be advertised as a wholly different
proof or a novel result without a comparison to the cited literature.
