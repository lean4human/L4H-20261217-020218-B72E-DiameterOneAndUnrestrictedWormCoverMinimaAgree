import Mathlib

open MeasureTheory

abbrev MoserPlane := EuclideanSpace ℝ (Fin 2)

def moserUnitInterval : Set ℝ := Set.Icc 0 1

/-- Length is the variation on the unit interval. The linear isometry may reverse orientation. -/
def moserCoversUnitArcs (K : Set MoserPlane) : Prop :=
  ∀ γ : ℝ → MoserPlane,
    ContinuousOn γ moserUnitInterval →
    eVariationOn γ moserUnitInterval = 1 →
    ∃ (e : MoserPlane ≃ₗᵢ[ℝ] MoserPlane) (a : MoserPlane),
      Set.MapsTo (fun t => e (γ t) + a) moserUnitInterval K

def moserDiameterOneConvexCover (K : Set MoserPlane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ moserCoversUnitArcs K ∧ Metric.diam K = 1

def moserMinimizesDiameterOneArea (K : Set MoserPlane) : Prop :=
  moserDiameterOneConvexCover K ∧
    ∀ L : Set MoserPlane, moserDiameterOneConvexCover L → volume K ≤ volume L

def moserConvexCover (K : Set MoserPlane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ moserCoversUnitArcs K

def moserMinimizesConvexCoverArea (K : Set MoserPlane) : Prop :=
  moserConvexCover K ∧
    ∀ L : Set MoserPlane, moserConvexCover L → volume K ≤ volume L

def wishpool_target_prop : Prop :=
  ∃ K L : Set MoserPlane, moserMinimizesDiameterOneArea K ∧
    moserMinimizesConvexCoverArea L ∧ volume K = volume L
