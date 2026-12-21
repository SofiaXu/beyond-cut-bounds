import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz

/-! # The upstream arithmetic wire obstruction

Assemble just the tensor inputs of the pinned
`OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems` (lines 78–161).
Each assembly step is an imported proof. The tensor obstruction uses complex
supplies and real integer lattices in prescribed bases.
-/

open OAI.NumberTheory.Transcendence.Tensor

namespace NATG

theorem robustPrice : RobustPrice := by
  have compress := @Diagonal.PatchImpliesCompression.assemblyStep
    (@Diagonal.HasPanelCert.assemblyStep Diagonal.HasNames.assemblyStep)
    Diagonal.HasOpenLift.assemblyStep Diagonal.SparseGenus.assemblyStep
    Diagonal.HasSeparator.assemblyStep
  have noCrossing := Diagonal.NoCrossing.assemblyStep
    Diagonal.Host.assemblyStep Diagonal.CrossingImpliesPatch.assemblyStep compress
    (@Diagonal.CompressionImpliesPhaseA.assemblyStep Diagonal.SparseGenus.assemblyStep
      (@Diagonal.HasMeso.assemblyStep Diagonal.Graded.Numeric.assemblyStep))
    Diagonal.Recut.assemblyStep
  exact @RobustPrice.assemblyStep
    (@Tropical.assemblyStepBlock WireGeometry.PriceGeometry.assemblyStep
      WireGeometry.MetricResults.assemblyStep noCrossing)

#print axioms robustPrice

end NATG
