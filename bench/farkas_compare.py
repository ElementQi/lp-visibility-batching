"""Alternate two whole processes that produce exact infeasibility certificates."""
import argparse
import csv
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('soplex')
    parser.add_argument('candidate')
    parser.add_argument('models', type=Path)
    parser.add_argument('--reps', type=int, default=3)
    parser.add_argument('--timeout', type=float, default=30)
    args = parser.parse_args()
    output = csv.writer(sys.stdout)
    output.writerow(['model', 'rep', 'method', 'status', 'wall_ms'])
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp) / 'certificate'
        for index, model in enumerate(sorted(args.models.glob('*.mps'))):
            for rep in range(args.reps):
                for turn in range(2):
                    candidate = (index + rep + turn) % 2
                    cmd = ([args.candidate, str(model)] if candidate else
                           [args.soplex, '--readmode=1', '--solvemode=2', '-f0', '-o0',
                            '-v2', '-Y='+str(proof), str(model)])
                    proof.unlink(missing_ok=True)
                    start = time.perf_counter()
                    try:
                        with open(proof if candidate else Path(tmp)/'log', 'w') as log:
                            result = subprocess.run(cmd, stdout=log, stderr=subprocess.PIPE,
                                                    timeout=args.timeout)
                        ms = (time.perf_counter()-start)*1000
                        marker = 'model ' if candidate else 'Dual ray (name, value):'
                        success = (result.returncode == 0 and proof.exists()
                                   and proof.read_text().lstrip().startswith(marker))
                        status = 'infeasible' if success else 'unresolved'
                    except subprocess.TimeoutExpired:
                        ms = (time.perf_counter()-start)*1000
                        status = 'timeout'
                    output.writerow([model.stem, rep, 'repair' if candidate else 'soplex',
                                     status, round(ms, 3)])
                    sys.stdout.flush()


if __name__ == '__main__':
    main()
