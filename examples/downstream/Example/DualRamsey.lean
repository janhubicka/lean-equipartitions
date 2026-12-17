import Equipartitions.Dual

open Equipartitions

-- The dual theorem is independently importable, including colors in higher
-- universes. No prescribed-density or partite theorem is needed here.
example : FiniteDualRamsey.{1} := finiteDualRamsey
