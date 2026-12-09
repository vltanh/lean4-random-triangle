module

public import RandomTriangle
public import RandomTriangle.Numerics.SectionAlgebra

/-! Re-export the library proofs for the declarations in `Palomar.Challenge`. -/

public section

namespace RandomTriangle.SectionAlgebra

/-- The rational rule at the nodes j/10 integrates monomials through degree ten. -/
theorem quadrature_rule_monomials : ∀ k : Fin 11,
    let weights : List Rat :=
      [16067, 106300, -48525, 272400, -260550, 427368,
        -260550, 272400, -48525, 106300, 16067]
    (weights.zipIdx.map (fun node => node.1 * ((node.2 : Rat) / 10) ^ k.val)).sum / 598752 =
      1 / ((k.val : Rat) + 1) := by
  simpa only [quadrature, weights] using quadrature_monomials

end RandomTriangle.SectionAlgebra
