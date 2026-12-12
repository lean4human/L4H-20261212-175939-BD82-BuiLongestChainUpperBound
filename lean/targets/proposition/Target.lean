import Mathlib

open Filter Set Topology
open scoped BigOperators

/-- Evaluate a bracketing with the seed at each leaf and the tensor product at each node. -/
noncomputable def BuiLongestChain.evaluate {d : ℕ}
    (c : Fin d → Fin d → Fin d → ℝ) (s : Fin d → ℝ) :
    BinaryTree Unit → Fin d → ℝ
  | .nil => s
  | .node _ left right => fun k =>
    ∑ i : Fin d, ∑ j : Fin d,
      c k i j * BuiLongestChain.evaluate c s left i * BuiLongestChain.evaluate c s right j

def BuiLongestChain.coordinatesAt {d : ℕ}
    (c : Fin d → Fin d → Fin d → ℝ) (s : Fin d → ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ t : BinaryTree Unit, t.numLeaves = n ∧
    ∃ k : Fin d, BuiLongestChain.evaluate c s t k = x}

/-- An output coordinate points to each input coordinate on which it depends. -/
def BuiLongestChain.edge {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (k i : Fin d) : Prop :=
  ∃ j : Fin d, c k i j ≠ 0 ∨ c k j i ≠ 0

/-- A strict increase in the component order is reachability in the reverse direction,
with the two coordinates in distinct strongly connected components. -/
def BuiLongestChain.componentLT {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (i j : Fin d) : Prop :=
  Relation.ReflTransGen (BuiLongestChain.edge c) j i ∧
    ¬ Relation.ReflTransGen (BuiLongestChain.edge c) i j

/-- Choose a representative coordinate for each of the r + 1 components in the chain. -/
def BuiLongestChain.chainLengths {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) : Set ℕ :=
  {r | ∃ v : Fin (r + 1) → Fin d,
    ∀ i j : Fin (r + 1), i < j → BuiLongestChain.componentLT c (v i) (v j)}

/-- Bui's upper-bound conjecture in the introduction of arXiv:2110.15060v4. -/
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (c : Fin d → Fin d → Fin d → ℝ) (s : Fin d → ℝ),
    0 < d → (∀ i, 0 < s i) → (∀ k i j, 0 ≤ c k i j) →
    ∃ (g : ℕ → ℝ) (rate : ℝ) (R : ℕ),
      (∀ n : ℕ, 0 < n → IsGreatest (BuiLongestChain.coordinatesAt c s n) (g n)) ∧
      Tendsto (fun n : ℕ => Real.rpow (g n) (1 / (n : ℝ))) atTop (𝓝 rate) ∧
      IsGreatest (BuiLongestChain.chainLengths c) R ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
        g n ≤ C * (n : ℝ) ^ ((2 : ℕ) ^ R) * rate ^ n
