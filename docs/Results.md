# From the paper to Lean

The numbers and TeX lines refer to the revision identified in the [README](../README.md). Each link opens a declaration in its source file. Some results use several declarations. The Lean types give the precise hypotheses.

Section 8 supplies the estimates in Theorem 1.3. See [`CFMPA.Quant.Physical.Tower.angular_lower`](../CFMPA/Cover/AngularLower.lean#L17), [`CFMPA.Quant.Physical.Cycle.cyclic_upper`](../Review/CyclicUpper.lean#L16) and [`CFMPA.uniform_lengths`](../CFMPA/Minimum.lean#L24).

| Result | Subject | TeX lines |
|---|---|---|
| [Theorem 1.1](#theorem-11) | Geometric realization and uniqueness of positive lengths | 64–66 |
| [Corollary 1.2](#corollary-12) | Sharpness with connected boundary and a strict angle structure | 72–77 |
| [Theorem 1.3](#theorem-13) | Strict angle bound, two-sided length bounds and uniform expansion | 82–95 |
| [Theorem 1.4](#theorem-14) | Volume expansion through degree four | 99–114 |
| [Theorem 1.5](#theorem-15) | Word families, classification, multiplicities and volume gaps | 133–152 |
| [Proposition 2.1](#proposition-21) | Rigidity and the minimum of the global energy | 218–220 |
| [Proposition 3.1](#proposition-31) | Exhaustion of the universal cover by truncated balls | 292–298 |
| [Proposition 4.1](#proposition-41) | Observer independence of lifted turns and winding around an edge | 447–453 |
| [Proposition 5.1](#proposition-51) | Disjoint angular and radial flows with grouped estimates | 551–573 |
| [Lemma 5.2](#lemma-52) | Realizing the three flows on the expanding spheres | 704–711 |
| [Lemma 5.3](#lemma-53) | The bilinear inequality after splitting | 841–846 |
| [Theorem 6.1](#theorem-61) | The strict bound on the absolute turn | 995–1000 |
| [Lemma 6.2](#lemma-62) | Angular and radial displacement estimates | 1118–1128 |
| [Proposition 6.3](#proposition-63) | The logarithmic annulus estimate | 1276–1290 |
| [Proposition 7.1](#proposition-71) | Positive turns and nondegenerate hyperideal blocks | 1651–1653 |
| [Lemma 7.2](#lemma-72) | Signed areas, winding numbers and the homeomorphism criterion | 1657–1665 |
| [Proposition 7.3](#proposition-73) | Straightening in the given marking | 1843–1845 |
| [Proposition 9.1](#proposition-91) | The volume comparison and its variance term | 2044–2052 |
| [Proposition 9.2](#proposition-92) | Convergent expansions to all orders and locality of coefficients | 2183–2196 |
| [Proposition 9.3](#proposition-93) | Regular volume bounds and minimality | 2277–2285 |
| [Theorem 10.1](#theorem-101) | The global variance bound with coefficient 1/300 | 2327–2334 |
| [Proposition 10.2](#proposition-102) | A sufficient condition for minimality | 2474–2480 |
| [Proposition 10.3](#proposition-103) | Uniform comparison of the volume defect with squared disagreement | 2491–2503 |
| [Proposition 11.1](#proposition-111) | Strict increase with the number of opposite pairs | 2552–2554 |
| [Proposition 12.1](#proposition-121) | The canonical decomposition criterion | 2664–2670 |
| [Lemma 12.2](#lemma-122) | The length estimate at minimum valence nine | 2694–2696 |
| [Corollary 12.3](#corollary-123) | Canonical realizations in the two stated cases | 2784–2786 |

## Theorem 1.1

**Geometric realization and uniqueness of positive lengths**  
TeX `thm:main`, lines 64–66

- [`CFMPA.Review.marked_main`](../Review/Marked.lean#L41)
- [`CFMPA.Review.manifold_main`](../Review/Manifold.lean#L73)
- [`accepted_topological`](../Tests/Acceptance.lean#L103)
- [`CFMPA.main`](../CFMPA/Main.lean#L33)
- [`CFMPA.Review.Verified.measured_quant`](../Review/Verified.lean#L18)

## Corollary 1.2

**Sharpness with connected boundary and a strict angle structure**  
TeX `cor:sharp`, lines 72–77

- [`CFMPA.Sharp.sharp_expanded`](../CFMPA/Sharp/Expanded.lean#L13)
- [`CFMPA.Review.Witness.example_175`](../Review/Witness175.lean#L16) · [Relation to CFMP-B v3](Example175.md)
- [`CFMPA.B175.sharp`](../CFMPA/B175/Final.lean#L35)
- [`CFMPA.B175.flat_solution`](../CFMPA/B175/Root.lean#L49)
- [`CFMPA.B175.example_bad`](../CFMPA/B175/Final.lean#L28)
- [`accepted_175`](../Tests/Acceptance.lean#L204)
- [`accepted_sharp`](../Tests/Acceptance.lean#L69)

## Theorem 1.3

**Strict angle bound, two-sided length bounds and uniform expansion**  
TeX `thm:quant`, lines 82–95

- [`CFMPA.Quant.quant`](../CFMPA/Quant/Lower.lean#L79)
- [`CFMPA.Quant.length_sharp`](../CFMPA/Quant/Lower.lean#L64)
- [`CFMPA.Quant.Physical.Tower.angular_lower`](../CFMPA/Cover/AngularLower.lean#L17)
- [`CFMPA.Quant.Physical.Cycle.cyclic_upper`](../Review/CyclicUpper.lean#L16)
- [`CFMPA.Quant.Physical.Tower.turnbound`](../Review/AnnulusFinal.lean#L14)
- [`CFMPA.uniform_lengths`](../CFMPA/Minimum.lean#L24)
- [`CFMPA.Local.asymptotic`](../CFMPA/Local/Asymptotic.lean#L52)
- [`accepted_quant`](../Tests/Acceptance.lean#L60)

## Theorem 1.4

**Volume expansion through degree four**  
TeX `thm:volume`, lines 99–114

- [`CFMPA.volume_asymptotic`](../CFMPA/Physical.lean#L38)
- [`CFMPA.physical_eq`](../CFMPA/Physical.lean#L20)
- [`CFMPA.Review.Volume.total_mass`](../Review/Measure.lean#L84)
- [`CFMPA.Review.Verified.volume_asymptotic`](../Review/Verified.lean#L43)

## Theorem 1.5

**Word families, classification, multiplicities and volume gaps**  
TeX `thm:pairs`, lines 133–152

- [`CFMPA.Family.thm_pairs`](../CFMPA/Family/Manuscript.lean#L53)
- [`CFMPA.Family.geometric_word`](../CFMPA/Family/Genus.lean#L58)
- [`CFMPA.family_volume`](../CFMPA/Physical.lean#L70)
- [`CFMPA.Family.V_window`](../CFMPA/Family/Pairs.lean#L18)
- [`CFMPA.Family.V_asymptotic`](../CFMPA/Family/Pairs.lean#L35)
- [`CFMPA.Complexity.word_minimal`](../CFMPA/Minimality.lean#L76)
- [`CFMPA.Kojima.word`](../CFMPA/Local/Canonical.lean#L98)
- [`CFMPA.Kojima.WordSpace.rigid`](../CFMPA/Local/Rigidity.lean#L83)
- [`CFMPA.Kojima.WordSpace.homeomorphic_iff`](../CFMPA/Local/Rigidity.lean#L126)
- [`CFMPA.Family.b_formula`](../CFMPA/Family/Homeo.lean#L55)
- [`CFMPA.Family.b_lower`](../CFMPA/Family/Homeo.lean#L60)
- [`CFMPA.Family.b_central`](../CFMPA/Family/Homeo.lean#L64)
- [`CFMPA.Family.b_order_formula`](../CFMPA/Family/Homeo.lean#L67)
- [`CFMPA.Family.Oriented.density_action`](../CFMPA/Family/OrientedAtlas.lean#L140)
- [`CFMPA.Review.Words.literal`](../Review/VerifiedWords.lean#L23)
- [`CFMPA.Review.Words.classification`](../Review/VerifiedWords.lean#L48)

## Proposition 2.1

**Rigidity and the minimum of the global energy**  
TeX `prop:obstruction`, lines 218–220

- [`CFMPA.proposition_two`](../CFMPA/Physical.lean#L31)
- [`CFMPA.Global.energy_hessian`](../CFMPA/SecondVariation.lean#L44)
- [`CFMPA.Global.strict_min`](../CFMPA/SecondVariation.lean#L57)
- [`CFMPA.Global.energy_deriv_within`](../CFMPA/Global/Gradient.lean#L65)
- [`CFMPA.local_strict`](../CFMPA/Main.lean#L17)
- [`CFMPA.Density.blockVolume_deriv`](../CFMPA/Global/Moving.lean#L54)
- [`CFMPA.Global.energy_C1`](../CFMPA/Hessian/Orthant.lean#L55)

## Proposition 3.1

**Exhaustion of the universal cover by truncated balls**  
TeX `prop:cover`, lines 292–298

- [`CFMPA.Cover.Charts.universal`](../CFMPA/Cover/Universal.lean#L75)
- [`CFMPA.Cover.Ring.cycle`](../CFMPA/Cover/Cycle.lean#L85)
- [`CFMPA.Cover.Layers.grow`](../CFMPA/Cover/Growth.lean#L52)
- [`CFMPA.Cover.Truncated.componentEquiv`](../CFMPA/Cover/Panels.lean#L112)
- [`CFMPA.Cover.Truncated.compact_eventually`](../CFMPA/Cover/Exhaust.lean#L105)
- [`CFMPA.Cover.Stellar.subdivision`](../CFMPA/Cover/Front.lean#L60)
- [`CFMPA.Cover.Truncated.layer_ball`](../CFMPA/Global/LayerBall.lean#L107)
- [`CFMPA.Cover.Truncated.different_components`](../CFMPA/Cover/Panels.lean#L124)
- [`CFMPA.Cover.Charts.chamber`](../CFMPA/Cover/Chamber.lean#L45)
- [`CFMPA.Cover.Charts.chamber_readings`](../CFMPA/Cover/Chamber.lean#L68)

## Proposition 4.1

**Observer independence of lifted turns and winding around an edge**  
TeX `turn:lift`, lines 447–453

- [`CFMPA.Quant.Physical.Tower.original_projection`](../CFMPA/Cover/Original.lean#L18)
- [`CFMPA.Quant.Physical.Tower.StableAt.compare`](../CFMPA/Cover/RawTurn.lean#L47)
- [`CFMPA.Quant.Axis.Poles.bent_turns`](../CFMPA/Global/BentTurn.lean#L52)
- [`CFMPA.Quant.Axis.Poles.turn_lift`](../CFMPA/Family/TurnLift.lean#L16)
- [`CFMPA.Quant.Axis.Poles.observer_homotopy`](../CFMPA/Family/ObserverHomotopy.lean#L76)
- [`CFMPA.Sharp.actual_winding`](../CFMPA/Sharp/Loop.lean#L75)
- [`CFMPA.Sharp.reverse_poles`](../CFMPA/Sharp/Turn.lean#L52)
- [`FinalTest.original_angle`](../RawAcceptance.lean#L52)

## Proposition 5.1

**Disjoint angular and radial flows with grouped estimates**  
TeX `prop:splitting`, lines 551–573

- [`CFMPA.Quant.Physical.Tower.splitting_at`](../CFMPA/Quant/SplittingStrong.lean#L72)
- [`CFMPA.Quant.Physical.Tower.Address.strong_splitting`](../CFMPA/Quant/SplittingStrong.lean#L60)
- [`CFMPA.Quant.Physical.Tower.Address.splitting`](../CFMPA/Cover/Splitting.lean#L106)
- [`CFMPA.Radial.grouped`](../CFMPA/RadialFinal.lean#L13)
- [`CFMPA.Quant.Physical.Tower.Address.disjoint`](../CFMPA/Cover/CenterFlow.lean#L65)

## Lemma 5.2

**Realizing the three flows on the expanding spheres**  
TeX `ch:real`, lines 704–711

- [`CFMPA.Radial.grouped`](../CFMPA/RadialFinal.lean#L13)
- [`CFMPA.Quant.Physical.Program.advance`](../CFMPA/Quant/Advance.lean#L50)
- [`CFMPA.Quant.Physical.seed_begin`](../CFMPA/Hessian/Spokes.lean#L207)
- [`CFMPA.Quant.Physical.Tower.disjoint`](../CFMPA/Quant/Tower.lean#L52)
- [`CFMPA.Quant.Physical.Example.valence_eight`](../CFMPA/Quant/ExampleEight.lean#L79)

## Lemma 5.3

**The bilinear inequality after splitting**  
TeX `lem:bilinear`, lines 841–846

- [`CFMPA.Quant.Rows.family_bilinear`](../CFMPA/Quant/Bilinear.lean#L83)
- [`CFMPA.Quant.Rows.bilinear`](../CFMPA/Quant/Bilinear.lean#L72)

## Theorem 6.1

**The strict bound on the absolute turn**  
TeX `thm:turnbound`, lines 995–1000

- [`CFMPA.Quant.Axis.Poles.turn_lift`](../CFMPA/Family/TurnLift.lean#L16)
- [`CFMPA.Descent.Marking.MetricTarget.target_winding`](../Review/TargetWinding.lean#L13)
- [`CFMPA.Quant.Physical.Tower.annulus_witness`](../Review/AnnulusWitness.lean#L15)
- [`CFMPA.Annulus.annulus`](../CFMPA/Annulus.lean#L14)
- [`CFMPA.Radial.seven_annulus`](../CFMPA/RadialMass.lean#L57)
- [`CFMPA.Annulus.HalfAngle.tight_bounds`](../CFMPA/Volume/Ceiling.lean#L55)
- [`CFMPA.Descent.Marking.chart_turns`](../Review/ChartTurns.lean#L14)
- [`FinalTest.original_angle`](../RawAcceptance.lean#L52)
- [`CFMPA.Quant.Physical.Tower.turnbound`](../Review/AnnulusFinal.lean#L14)

## Lemma 6.2

**Angular and radial displacement estimates**  
TeX `lem:displace`, lines 1118–1128

- [`CFMPA.Quant.Physical.Tower.annulus_witness`](../Review/AnnulusWitness.lean#L15)
- [`CFMPA.Quant.Axis.actual_displace`](../Review/Displace.lean#L96)
- [`CFMPA.Quant.displacement`](../CFMPA/Quant/Limit.lean#L118)

## Proposition 6.3

**The logarithmic annulus estimate**  
TeX `prop:annulus`, lines 1276–1290

- [`CFMPA.Annulus.annulus`](../CFMPA/Annulus.lean#L14)
- [`CFMPA.Annulus.Flow.grouped_sum`](../CFMPA/Volume/Grouped.lean#L31)
- [`CFMPA.Annulus.Flow.Travel.projection`](../CFMPA/AnnulusProjection.lean#L32)
- [`CFMPA.Annulus.cost`](../CFMPA/AnnulusCost.lean#L44)
- [`CFMPA.Quant.separation`](../CFMPA/Local/Separation.lean#L53)

## Proposition 7.1

**Positive turns and nondegenerate hyperideal blocks**  
TeX `turn:positive`, lines 1651–1653

- [`CFMPA.Descent.Marking.MetricTarget.target_winding`](../Review/TargetWinding.lean#L13)
- [`CFMPA.Descent.Marking.chart_turns`](../Review/ChartTurns.lean#L14)
- [`CFMPA.Descent.Marking.MetricTarget.target_turns`](../Review/TargetTurn.lean#L31)
- [`CFMPA.Sharp.actual_positive_turns`](../CFMPA/Sharp/Ring.lean#L57)
- [`CFMPA.Sharp.angle_of_branch`](../CFMPA/Sharp/Straight.lean#L229)

## Lemma 7.2

**Signed areas, winding numbers and the homeomorphism criterion**  
TeX `turn:surface`, lines 1657–1665

- [`CFMPA.Sharp.lemma72_actual`](../CFMPA/Family/SourceLemma.lean#L29)
- [`CFMPA.Sharp.lemma72`](../CFMPA/Sharp/SurfaceMap.lean#L17)
- [`CFMPA.Sharp.euler_center`](../CFMPA/Sharp/Metric.lean#L37)
- [`CFMPA.Dir.dirichlet_target`](../CFMPA/Sharp/DirArea.lean#L29)
- [`CFMPA.Dir.dirichlet_area`](../CFMPA/Sharp/DirArea.lean#L41)
- [`CFMPA.Dir.dir_measure`](../CFMPA/Local/DirMeasure.lean#L10)
- [`CFMPA.HalfPlane.triangle_area`](../CFMPA/Volume/HyperTriangle.lean#L42)
- [`CFMPA.Review.Surface.turn_area`](../Review/VerifiedSurface.lean#L14)
- [`CFMPA.Sharp.actualEuler_cells`](../CFMPA/Family/SourceEdges.lean#L93)

## Proposition 7.3

**Straightening in the given marking**  
TeX `turn:marking`, lines 1843–1845

- [`CFMPA.Descent.Marking.chart_straighten`](../CFMPA/ChartTarget.lean#L58)
- [`CFMPA.Descent.Marking.marked_rigidity`](../CFMPA/Descent/MarkedRigidity.lean#L42)
- [`CFMPA.Descent.Marking.unique_isometry`](../CFMPA/Descent/UniqueMarking.lean#L86)
- [`CFMPA.Descent.Marking.turn_marking`](../CFMPA/Descent/TurnMarking.lean#L68)

## Proposition 9.1

**The volume comparison and its variance term**  
TeX `vol:compare`, lines 2044–2052

- [`CFMPA.volume_variance`](../CFMPA/Distribution.lean#L44)
- [`CFMPA.variance_connected`](../CFMPA/Distribution.lean#L57)

## Proposition 9.2

**Convergent expansions to all orders and locality of coefficients**  
TeX `vol:all`, lines 2183–2196

- [`CFMPA.all_orders`](../CFMPA/Orders.lean#L7)
- [`CFMPA.Volume.Series.Expansion.volume_eq`](../CFMPA/Volume/All.lean#L43)
- [`CFMPA.Volume.Series.Expansion.length_abs`](../CFMPA/Volume/All.lean#L37)
- [`CFMPA.Volume.Series.Expansion.volume_abs`](../CFMPA/Volume/All.lean#L40)
- [`CFMPA.Volume.Series.w_lp`](../CFMPA/Volume/Lp.lean#L78)
- [`CFMPA.Volume.Series.Disc.closed_disc`](../CFMPA/Volume/ClosedDisc.lean#L63)
- [`CFMPA.Volume.Series.Disc.real_disc`](../CFMPA/Volume/RealDisc.lean#L64)
- [`CFMPA.Volume.Series.local_polynomial`](../Review/LocalPolynomial.lean#L21)

## Proposition 9.3

**Regular volume bounds and minimality**  
TeX `vol:min`, lines 2277–2285

- [`CFMPA.sandwich`](../CFMPA/Physical.lean#L55)
- [`CFMPA.Volume.geometric_upper`](../CFMPA/Global/Geometric.lean#L94)
- [`CFMPA.Complexity.competitor_bound`](../CFMPA/Minimality.lean#L19)
- [`CFMPA.Complexity.regular_criterion`](../CFMPA/Minimality.lean#L35)
- [`CFMPA.Complexity.eventual_minimal`](../CFMPA/Minimality.lean#L50)

## Theorem 10.1

**The global variance bound with coefficient 1/300**  
TeX `qua:main`, lines 2327–2334

- [`CFMPA.quantitative_volume`](../CFMPA/Physical.lean#L48)
- [`CFMPA.Volume.positive300`](../CFMPA/Volume/Positive.lean#L68)
- [`CFMPA.Volume.qua_integral`](../CFMPA/DoubleIntegral.lean#L100)
- [`CFMPA.Volume.mixed_adjacent`](../CFMPA/Volume/Mixed.lean#L67)
- [`CFMPA.Volume.mixed_opposite`](../CFMPA/Volume/Mixed.lean#L102)

## Proposition 10.2

**A sufficient condition for minimality**  
TeX `qua:min`, lines 2474–2480

- [`CFMPA.Complexity.variance_criterion`](../CFMPA/Minimality.lean#L41)
- [`CFMPA.Review.Verified.connected_volume`](../Review/Verified.lean#L57)

## Proposition 10.3

**Uniform comparison of the volume defect with squared disagreement**  
TeX `prop:disagreement`, lines 2491–2503

- [`CFMPA.disagreement_limit`](../CFMPA/Sequence.lean#L27)
- [`CFMPA.disagreement_full`](../CFMPA/Sequence.lean#L15)
- [`CFMPA.loss_eq`](../CFMPA/Distribution.lean#L76)
- [`CFMPA.Hessian.Closed.quadratic`](../CFMPA/Hessian/ClosedLoss.lean#L52)
- [`CFMPA.Hessian.Closed.integral`](../CFMPA/Hessian/ClosedLoss.lean#L86)

## Proposition 11.1

**Strict increase with the number of opposite pairs**  
TeX `ex:main`, lines 2552–2554

- [`CFMPA.Family.Two.ex_main`](../CFMPA/Distribution.lean#L84)
- [`CFMPA.Family.Two.increasing`](../CFMPA/Family/Two.lean#L68)

## Proposition 12.1

**The canonical decomposition criterion**  
TeX `prop:canonical`, lines 2664–2670

- [`CFMPA.Kojima.prop_canonical`](../CFMPA/Local/CanonicalGeometry.lean#L30)
- [`CFMPA.Kojima.geometric_metric`](../CFMPA/Local/CanonicalGeometry.lean#L18)
- [`CFMPA.Kojima.geometric_iff`](../CFMPA/Local/CanonicalGeometry.lean#L36)
- [`CFMPA.Kojima.cone_overlap`](../CFMPA/ConeOverlap.lean#L77)
- [`CFMPA.Development.developed`](../CFMPA/Sharp/Developed.lean#L43)

## Lemma 12.2

**The length estimate at minimum valence nine**  
TeX `lem:nine`, lines 2694–2696

- [`CFMPA.Nine.nine`](../CFMPA/Local/Nine.lean#L92)

## Corollary 12.3

**Canonical realizations in the two stated cases**  
TeX `cor:canonical`, lines 2784–2786

- [`CFMPA.Kojima.nine`](../CFMPA/Local/Canonical.lean#L80)
- [`CFMPA.Kojima.two`](../CFMPA/Local/Canonical.lean#L85)
- [`CFMPA.Kojima.corollary`](../CFMPA/Local/Corollary.lean#L52)
- [`CFMPA.Review.Words.six_cores`](../Review/SixWords.lean#L38)
