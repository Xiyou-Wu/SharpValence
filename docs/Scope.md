# Mathematical scope

The [result index](Results.md) links the 27 numbered statements of the R2 manuscript to their Lean declarations. The text below clarifies the mathematical objects used by those declarations. Source links are relative to the repository root.

## Input and realization

The input is a finite collection of tetrahedra with prescribed face pairings. A quotient edge has one slot for each occurrence of a local edge. Self-gluing along distinct faces, repeated edge slots, mixed valences and nonorientability are allowed. The no-reversal property is derived from local manifold charts in [Review/Manifold.lean](../Review/Manifold.lean). [Review/Marked.lean](../Review/Marked.lean) treats an externally marked space.

The independent specification in [Review/Expected.lean](../Review/Expected.lean) tests a single length assignment on the given pairing. It includes ordinary truncated blocks, marked gluing, local metric charts, and angle sums. The earlier library uses the hyperbolic cosine of length. [CFMPA/Bridge.lean](../CFMPA/Bridge.lean) performs the conversion. Existence on the oriented cover, uniqueness there and descent give the nonorientable result. Uniqueness also applies to a second positive solution of the extended equations.

For Corollary 1.2, [the witness](Example175.md) is the pairing on 175 tetrahedra cited on line 76. The extended equations have a positive solution with a nonordinary slot. If a geometric solution existed, the uniqueness result of Proposition 2.1 would force the same lengths, contradicting ordinariness. The example verifies the stronger connected-boundary and strict-angle hypotheses. The release includes the finite data from CFMP-B v3 needed here. It makes no claim to a formalization of the companion paper as a whole.

## Covering, turns and marking

The proof of existence precedes the identification of the turns. Development from local hyperbolic charts supplies the wall covering. The marking is straightened in its homotopy class. [RawAcceptance.lean](../RawAcceptance.lean) combines the real angle change along the original bent paths with the strict bound. The proof allows continuous choices inside the truncation disks and does not construct a global sphere homeomorphism for all those choices at once.

The surface argument in Lemma 7.2 is proved separately. The degree is computed by signed preimages of a regular value off the edge images. Independence of that value is part of the proof. Euler characteristics use the triangulation on the source and a Dirichlet cell count on the target. A comparison with singular homology is outside this development. See [Review/VerifiedSurface.lean](../Review/VerifiedSurface.lean).

## Length, volume and classification

[Review/Verified.lean](../Review/Verified.lean) checks measured realization, length bounds, the volume expansion and the global variance estimate. The quotient measure is obtained from the marked blocks and the seams have zero mass. The regular ideal octahedron volume is computed by integration. Uniform constants precede the variable triangulation in the asymptotic statements. The proof of the coefficient 1/300 uses a comparison of truncated paths. The twofold integral identity is also available.

The family theorem uses actual homeomorphism and isometry types. The boundary genus is computed using mod-two classes and the Euler count. Orientation is checked on compatible regular charts, including charts across faces. The canonical decomposition criterion starts with a geometric triangulation satisfying the stated inequality. See [Review/VerifiedWords.lean](../Review/VerifiedWords.lean) and [CanonicalGeometry.lean](../CFMPA/Local/CanonicalGeometry.lean).

The project addresses the mathematical results in the paper. It does not formalize every background theorem cited in the bibliography. For example, the equal-valence-six discussion checks regular ideal blocks with compatible cusp decorations and closure equations without developing a general theory of noncompact metric completions. A successful kernel run certifies the Lean statements. The [result index](Results.md) and their types support comparison with the manuscript.
