import FVM.Validations.IEEEFloat.Ref

/-!
# Validation of `IEEEFloat`

The library against a reference independent of it, an experiment whose results are recorded:
`Ref`, the reference tables that `scripts/gen.py`, a model of IEEE 754-2019 on exact rationals,
computes in every rounding mode and with the five flags, evaluated by `Harness`. A build checks
the recorded tables; `scripts/gen.py`'s docstring gives their format and how to regenerate them.
Everything is in the namespace `FVM.Validations.IEEEFloat`.
-/
