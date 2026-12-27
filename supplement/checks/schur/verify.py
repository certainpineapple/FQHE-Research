"""Rebuild every certificate from definitions. Use Python >= 3.10 with python-flint."""
import sys
from pathlib import Path
if not __debug__: raise RuntimeError("Assertions must be enabled.")
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent/'.deps'))
import flint
import ideal_checks
import charge_checks
import blocks
import energy_checks
import growth_check
import pair_interpolation
import independent_checks
import block_certificates


def run():
    print('Python',sys.version.split()[0],'; python-flint',flint.__version__,flush=True)
    for module in (ideal_checks,charge_checks,blocks,energy_checks,growth_check,pair_interpolation,
                   independent_checks,block_certificates):
        print('\n###',module.__name__,flush=True)
        module.run()
    print('\nAll certificate modules passed.',flush=True)


if __name__=='__main__': run()
