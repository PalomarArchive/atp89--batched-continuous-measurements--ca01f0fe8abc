/- Independent statement target for Comparator. Proof holes only in this file. -/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
@[expose] public section
open Set Filter Topology Metric
noncomputable section
namespace Batch

/-- Scalar coordinates in a single batch. -/
abbrev V (d : ℕ) := Fin d → ℝ

/-- Number of potential winners in a comparison tournament. -/
def slots : List ℕ → ℕ
  | [] => 1
  | d :: ds => (d+1) * slots ds

variable {X I : Type*} [MetricSpace X]

/-- At every reply the next query may be chosen afresh. A branch wins
when its surviving inputs all lie in a single prescribed set. -/
def Wins (U : I → Set X) : List ℕ → Set X → Prop
  | [], K => ∃ i, K ⊆ U i
  | d :: ds, K => ∃ f : X → V d, Continuous f ∧
      ∀ t, Wins U ds (K ∩ f ⁻¹' {t})

/-- The nonadaptive analogue. -/
def Fixed (U : I → Set X) (k : ℕ) (K : Set X) : Prop :=
  ∃ g : X → V k, Continuous g ∧ ∀ z, ∃ i, K ∩ g ⁻¹' {z} ⊆ U i

theorem slots_eq (ds : List ℕ) : slots ds = (ds.map (· + 1)).prod := by sorry

theorem compact_comparison [Nonempty I] {U : I → Set X} (ho : ∀ i, IsOpen (U i))
    (ds : List ℕ) {K : Set X} (hK : IsCompact K) (hw : Wins U ds K) :
    Fixed U (slots ds - 1) K := by sorry

theorem recovery {Y : Type*} [MetricSpace Y] [Nonempty Y]
    {K : Set X} (hK : IsCompact K) (S : X → Y) (hs : Continuous S)
    (ds : List ℕ) (r : ℝ)
    (ha : Wins (fun y => S ⁻¹' ball y r) ds K) :
    ∃ (f : X → V (slots ds - 1)) (decode : V (slots ds - 1) → Y),
      Continuous f ∧ ∀ x ∈ K, dist (S x) (decode (f x)) < r := by sorry

theorem tournament {U : I → Set X} (ds : List ℕ) {K : Set X}
    (a : Fin (slots ds) → X → ℝ) (ha : ∀ i, Continuous (a i))
    (ok : ∀ i, ∃ u, ∀ x ∈ K, 0 < a i x → x ∈ U u)
    (hit : ∀ x ∈ K, ∃ i, 0 < a i x) : Wins U ds K := by sorry

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

theorem sharp (ds : List ℕ) {m : ℕ} (hm : slots ds = m+1) :
    (∃ r < (1 : ℝ), Wins (fun p : E m => ball p r) ds (sphere 0 1)) ∧
    ∀ k < m, ¬ Fixed (fun p : E m => ball p 1) k (sphere 0 1) := by sorry

end Batch
end
end
