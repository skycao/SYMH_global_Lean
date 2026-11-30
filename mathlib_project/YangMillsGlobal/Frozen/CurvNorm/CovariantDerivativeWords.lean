/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Data.Fin.Basic

/-! # Enumeration of spatial derivative words -/

@[expose] public section

namespace YangMillsGlobal

/-- All ordered words of a given length, enumerated by their tail and then
by their outermost direction. -/
def covariantDerivativeWords : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | k + 1 => (covariantDerivativeWords k).flatMap (fun w => [0 :: w, 1 :: w])

end YangMillsGlobal

end
