import Lake
open Lake DSL
package r73private where
  moreLeanArgs := #["-s", "65536"]
@[default_target]
lean_lib PrivateVerification where
  roots := #[`AnalysisBounds, `Band, `Bridge, `CanonicalGrouping, `CentralProgress, `CoeffProgress, `Conditional, `ConvolutionProgress, `CoreUnique, `DisjointProgress, `Distance, `EnvelopeBridgeProgress, `FiberEncode, `FullMomentThreshold, `GlobalGroupingProgress, `InterlaceInject, `InterlaceWeightProgress, `LargestGapProgress, `LocalSupportProgress, `MomentProgress, `NormalizationProgress, `NormalizedWindowProgress, `Overlap97, `OverlapProgress, `PipelineBridge, `PointMassProgress, `Public, `R73Sort, `StandardSupportProgress, `SupportGroupingProgress, `SupportPairProgress, `Tail, `Threshold, `VandermondeProgress]
