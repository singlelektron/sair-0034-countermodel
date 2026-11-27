"""Replay the finite E13102 implication against the pinned ETP equation index."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen


REVISION = "02b063b67143a897f070803482691c820770501d"
INDEX_URL = f"https://raw.githubusercontent.com/teorth/equational_theories/{REVISION}/data/eq_size5.txt"
INDEX_SHA256 = "7fb9c0e85bee412baa7030bafec311c65a75502a2c25bdd0b94171b324585b1d"
MODULE = "MathMiner.Problems.SAIR0034Unconditional"
THEOREM = "MathMiner.SAIR0034.finiteModel_subsingleton"


def replay_equations(index):
    if hashlib.sha256(index).hexdigest() != INDEX_SHA256:
        raise SystemExit("ETP index SHA-256 does not match the pinned revision")
    laws = index.decode("utf-8").splitlines()
    for number in (13102, 33273, 2, 12294):
        print(f"E{number}: {laws[number - 1]}", flush=True)
    lean = f"""import {MODULE}
universe u
variable {{M : Type u}} [Finite M] (p : M → M → M)
local infixl:65 " ◇ " => p
theorem upstreamFiniteE2 (h : ∀ x y z : M, {laws[13102 - 1]}) :
    ∀ x y : M, {laws[2 - 1]} := ({THEOREM} p h).allEq

theorem upstreamDualFiniteE2 (h : ∀ x y z : M, {laws[33273 - 1]}) :
    ∀ x y : M, {laws[2 - 1]} := ({THEOREM} (fun a b ↦ p b a) h).allEq

theorem upstreamFiniteRow34 (h : ∀ x y z : M, {laws[13102 - 1]}) :
    ∀ x y z : M, {laws[12294 - 1]} := fun _ _ _ ↦ (upstreamFiniteE2 p h) _ _

example : ∀ x y : PEmpty.{{u + 1}}, x = y := by
  let op (x _ : PEmpty.{{u + 1}}) : PEmpty.{{u + 1}} := x.elim
  exact upstreamFiniteE2 op fun x _ _ ↦ x.elim

#print axioms {THEOREM}
#print axioms upstreamFiniteE2
#print axioms upstreamDualFiniteE2
#print axioms upstreamFiniteRow34
"""
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                   input=lean, text=True, check=True)


def check_export():
    with tempfile.TemporaryDirectory() as directory:
        proof = Path(directory) / "proof.ndjson"
        with proof.open("wb") as output:
            subprocess.run(["lake", "env", "leanexport", MODULE, "--", THEOREM],
                           stdout=output, check=True)
        config = proof.with_suffix(".json")
        config.write_text(json.dumps({
            "export_file_path": str(proof),
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "num_threads": 4,
            "nat_extension": True,
            "string_extension": True,
        }), encoding="utf-8")
        subprocess.run(["lake", "env", "nanoda_bin", str(config)], check=True)
        print("Nanoda accepted the exported theorem.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--equations", type=Path, help="Use a local copy of the pinned ETP index.")
    parser.add_argument("--nanoda", action="store_true", help="Also run the independent Rust checker.")
    args = parser.parse_args()
    if args.equations:
        index = args.equations.read_bytes()
    else:
        with urlopen(INDEX_URL, timeout=60) as response:
            index = response.read()
    subprocess.run(["lake", "build", MODULE], check=True)
    replay_equations(index)
    if args.nanoda:
        check_export()


if __name__ == "__main__":
    main()
