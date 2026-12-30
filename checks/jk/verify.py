"""Run exact local calculations for the JK and one-factor HC articles.

Usage: python -B checks/jk/verify.py [--list] [group ...]
Each script runs in a fresh Python process with assertions enabled.
"""
from pathlib import Path
import argparse
import os
import subprocess
import sys

GROUPS = {'two': ('two.py',),
 'holes': ('holes/local.py', 'holes/marks.py'),
 'torus': ('torus.py',),
 'three': ('three/poles.py',
           'three/local.py',
           'three/cutoff.py',
           'paths/verify.py',
           'dimension/verify.py',
           'dimension/sphere_check.py'),
 'span': ('span/verify.py', 'span/bridge.py', 'span/selector.py'),
 'arcs': ('arcs/verify.py',),
 'contacts': ('contacts.py',),
 'poles': ('poles/verify.py',),
 'four': ('four/balanced.py', 'four/electrons.py', 'four/torsion.py'),
 'order': ('order/run.py',),
 'nine': ['kernel/check_nine.py'],
 'count': ['kernel/one_center.py',
           'kernel/bridge.py',
           'kernel/cut_h2.py',
           'kernel/many_counts.py',
           'kernel/many_exact.py',
           'kernel/many_cross.py',
           'kernel/many_extra.py',
           'kernel/many_ll.py',
           'kernel/many_mixed.py',
           'kernel/pair_exact.py',
           'kernel/wardcheck.py',
           'kernel/local_audit.py'],
 'switch': ['kernel/pair.py',
            'kernel/joint_centers.py',
            'kernel/recovery.py',
            'kernel/joint_singlet.py',
            'kernel/ward_read.py',
            'kernel/joint_decay.py',
            'kernel/joint_uniform.py',
            'kernel/verify_rows.py',
            'kernel/verify_ward.py',
            'kernel/verify_graph.py',
            'kernel/verify_z.py',
            'kernel/joint_kernel.py'],
 'extend': ['kernel/verify_extend.py'],
 'gate': ['kernel/verify_gate.py'],
 'boot': ['kernel/verify_boot.py'],
 'angle': ['angle.py']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--list', action='store_true', help='show available groups')
    parser.add_argument('groups', nargs='*', help='default: all groups')
    args = parser.parse_args()
    if args.list:
        for group, targets in GROUPS.items():
            print(group, *targets)
        return
    unknown = set(args.groups) - set(GROUPS)
    if unknown:
        parser.error('unrecognized group(s): ' + ', '.join(sorted(unknown)))
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE', '0') not in ('0', ''):
        parser.error('Run without optimization to enable assertions')
    root = Path(__file__).resolve().parent
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONIOENCODING='utf-8',
               OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1')
    for group in args.groups or GROUPS:
        for target in GROUPS[group]:
            path = root / target
            print('RUN', target, flush=True)
            subprocess.run([sys.executable, '-B', '-u', str(path)], cwd=path.parent,
                           env=env, check=True)
            print('PASS', target, flush=True)


if __name__ == '__main__':
    main()
