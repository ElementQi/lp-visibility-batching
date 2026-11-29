"""Independent Fraction replay of exported row/box certificates for Netlib INFEAS."""
import argparse
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


def read_model(path):
    senses, matrix, rhs, bounds = {}, {}, {}, {}
    rhs_names, bound_names = set(), set()
    for line in path.read_text().splitlines():
        if not line or line.startswith('*'):
            continue
        if line[0] != ' ':
            section = line.split()[0]
            if section not in {'NAME', 'ROWS', 'COLUMNS', 'RHS', 'BOUNDS', 'ENDATA'}:
                raise ValueError(section)
            continue
        name = line[4:12].strip()
        pairs = [(line[14:22].strip(), line[24:36].strip()),
                 (line[39:47].strip(), line[49:61].strip())]
        if section == 'ROWS':
            sense = line[1:3].strip()
            if sense != 'N':
                senses[name] = sense
        elif section in ('COLUMNS', 'RHS'):
            if section == 'COLUMNS':
                column = matrix.setdefault(name, defaultdict(Fraction))
            else:
                if rhs_names and name not in rhs_names:
                    continue
                rhs_names.add(name)
            for row, value in pairs:
                if row in senses:
                    if section == 'COLUMNS':
                        column[row] += Fraction(value)
                    else:
                        rhs[row] = Fraction(value)
        elif section == 'BOUNDS':
            code = line[1:3].strip()
            if bound_names and name not in bound_names:
                continue
            bound_names.add(name)
            col, value = pairs[0]
            lo, hi = bounds.get(col, (0, None))
            if code in ('FX', 'LO'):
                lo = Fraction(value)
            if code in ('FX', 'UP'):
                hi = Fraction(value)
            if code == 'FR':
                lo = hi = None
            if code == 'PL':
                hi = None
            if code not in ('LO', 'UP', 'FR', 'PL', 'FX'):
                raise ValueError(code)
            bounds[col] = lo, hi
    row_limits = [(rhs.get(r, 0) if s in 'EG' else None,
                   rhs.get(r, 0) if s in 'EL' else None) for r, s in senses.items()]
    return senses, matrix, row_limits + [bounds.get(c, (0, None)) for c in matrix]


def verify(path, m, n, prices):
    rows, columns, limits = read_model(path)
    if (len(rows), len(columns)) != (m, n):
        raise ValueError((path, 'shape'))
    row_prices = {name: prices.get(i, 0) for i, name in enumerate(rows)}
    margin = Fraction()
    for i, price in prices.items():
        if not 0 <= i < m+n or not price:
            raise ValueError((path, i))
        end = limits[i][int(price < 0)]
        if end is None:
            raise ValueError((path, 'infinite endpoint', i))
        margin += end * price
    for j, col in enumerate(columns.values()):
        total = sum(row_prices[i] * a for i, a in col.items()) + prices.get(m+j, 0)
        if total:
            raise ValueError((path, 'stationarity', j))
    if margin <= 0:
        raise ValueError((path, 'margin', margin))
    return margin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proofs', type=Path)
    parser.add_argument('mps_dir', type=Path)
    args = parser.parse_args()
    certificates = {}
    for line in args.proofs.read_text().splitlines():
        if line.startswith('model '):
            _, name, m, n = line.split()
            if name in certificates:
                raise ValueError(name)
            prices = {}
            certificates[name] = int(m), int(n), prices
        else:
            i, p = line.split()
            if int(i) in prices:
                raise ValueError(i)
            prices[int(i)] = Fraction(p)
    if set(certificates) != {p.name for p in args.mps_dir.glob('*.mps')} or not certificates:
        raise ValueError('expected one certificate per MPS file in the input directory')
    for name, args_ in certificates.items():
        verify(args.mps_dir / name, *args_)
    print(f'{len(certificates)} exact decimal MPS certificates verified')


if __name__ == '__main__':
    main()
