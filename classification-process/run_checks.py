#!/usr/bin/env python3
"""Run the independent checks, using either the repository zip or a supplied path."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys

def main():
    directory = Path(__file__).resolve().parent
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('archive', nargs='?', type=Path,
                        default=directory.parent / 'Сводка текущих результатов' / 'Lie_char2_checks.zip')
    archive = parser.parse_args().archive.resolve()
    if not archive.is_file():
        parser.error(f'Cannot find {archive}. Supply Lie_char2_checks.zip as the argument.')
    commands = [
        ('check_form.py',), ('check_ade.py',), ('check_thin.py',),
        ('check_fourteen_symbolic.py',), ('check_fourteen.py',),
        ('verify_catalogue14.py', str(archive)), ('verify_catalogue30.py', str(archive)),
        ('check_sixteen.py',), ('check_sixteen_center.py',),
        ('verify_catalogue16.py', str(archive)), ('check_switch_and_projection.py',),
        ('check_twenty_eight.py',), ('check_sz.py',), ('check64.py',), ('check_sections.py',),
        ('check_exterior.py',), ('check_filtered120.py',),
        ('check_twists120.py',), ('check_extra248.py',),
        ('check_five248.py',), ('check_kernels2032.py',),
        ('check_four_no_doubling.py',),
        ('check_outer_square.py',),
        ('check_odd_exterior.py',),
        ('check_filtered31.py',),
        ('check_nil29.py',),
        ('check_two_brackets.py',),
        ('check_psl4_modules.py',), ('check_rank3_30.py',), ('check_sl4_cross.py',),
        ('check_image31.py',), ('check_lift31.py',),
        ('check_special31.py',),
        ('export_tables30_31.py',), ('verify_tables30_31.py',),
        ('check_global_four.py',),
        ('check_global_switch.py',),
        ('check_global_growth.py',),
        ('check_global_counts.py',),
        ('check_scalar63.py',),
        ('check_class63.py',),
        ('check_classify63.py',),
        ('check_orientation255.py',),
        ('check_quadratic_graph.py',),
        ('check_lists.py',),
    ]
    for command in commands:
        print(f'\n*** {command[0]} ***', flush=True)
        subprocess.run([sys.executable, '-E', '-B', *command], cwd=directory, check=True)
    print(f'\n{len(commands)} checks passed.')

if __name__ == '__main__':
    main()
