module

public import Mathlib.Data.Fin.Basic

@[expose] public section

namespace YangMillsGlobal

/-- All ordered words of a given length, enumerated by their tail and then
by their outermost direction. -/
def covariantDerivativeWords : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | k + 1 => (covariantDerivativeWords k).flatMap (fun w => [0 :: w, 1 :: w])

end YangMillsGlobal

end
