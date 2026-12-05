module
public import VeilTest.Regression.ActionFiles.Review.TypedProperties
meta import VeilTest.Regression.ActionFiles.Review.TypedProperties

veil module TypedProperty
#gen_spec
#temporal_check [countValues] [capital] [matchFlag] [typedHole] interpreted { node := Fin 2 } { v := 0 }
example (e : Lentil.exec (State (FieldConcreteType (Fin 2)))) :
    wrap (node := Fin 2) (χ := FieldConcreteType (Fin 2)) (⟨0⟩ : Theory (Fin 2)) e 0 := by
  change ∀ x : Fin 2, x + 2 = x
  decide
end TypedProperty
