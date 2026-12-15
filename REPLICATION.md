# Independent Replication Protocol — `Behrend4cTorus`

## Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (zero Mathlib required!)
- Independent Rust kernel (optional, bundled with Lean 4.35.0 multi-kernel tools): `leanexport` + `nanoda_bin`
- Tectonic (for PDF rebuild): `tectonic -X compile paper/main.tex --outdir paper/build`

## 1. Build and Multi-Kernel Verify Lean 4 Proofs
```bash
lake build && lake env lean -DwarningAsError=true Behrend4cTorus/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh Behrend4cTorus
```
Expected result: exit code `0`, zero warnings, zero `sorry`, axioms strictly within:
`9/9 World-Record & Carry-Exclusion theorems use ZERO Classical.choice ([propext, Quot.sound]); all 17/17 theorems strictly within [propext, Classical.choice, Quot.sound]`.

## 2. Run Independent Non-Lean Oracle
```bash
python3 scripts/verify_behrend4c_record.py --controls
```

## 3. Verify Cryptographic Checksums
```bash
sha256sum -c CHECKSUMS.sha256
```
