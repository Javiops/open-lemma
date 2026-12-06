import Init

namespace ReferenceCases
-- Controlled extractor cases, not mathlib declarations.
axiom assumed : True
def seven : Nat := 7
def typeUniverse : Type 1 := Type
theorem base : True := True.intro
theorem usesBase : True := base
end ReferenceCases
