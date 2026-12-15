# Statement Fidelity Audit — `Behrend4cTorus`

This audit confirms that every Lean 4 theorem statement in `Behrend4cTorus` and `lean/Challenge.lean` faithfully encodes the intended mathematical statement in `paper/main.tex` without vacuous hypotheses, division-by-zero junk values, or hidden axioms.

- `Behrend4cNewRecord` uses pure `Int`-pair exact rationals `Q` with zero floating-point arithmetic and zero `Classical.choice`.
- `verify_behrend4c_record.py --controls` checks all 49,152 nodal inequalities, 1,340 continuum S-proxy breakpoints, and explicitly verifies rejection of 3 adversarial negative controls.
- `bregman_uniform_zero_hessian_trap` quantifies over every `h : Nat` (every odd cyclic group `Z/(2h+1)Z`) and every zero-sum `v : Nat -> Rat`.

## Palomar Challenge / Solution Target Alignment
All targets declared with `sorry` in `lean/Challenge.lean` are discharged cleanly in `lean/Solution.lean` with `-DwarningAsError=true` and zero `sorry`:
- `Challenge.new_behrend_4c_world_record`
- `Challenge.bregman_trap_and_reducible_torus`
