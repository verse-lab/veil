module

public import VeilTest.Regression.TemporalLemmaModel

public section

-- A public theorem imported into a Lean module may only expose its type.
example : type_of% (@TemporalLemmaModel.zeroInitially._proof) := by
  intros
  expose_names
  tstart hInit hNext hInv
  thave_veil_temporal_lemma h := TemporalLemmaModel.zeroInitially
  tassumption
