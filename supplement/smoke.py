"""Selected finite arithmetic checks in disposable directories. Python 3.12+, stdlib."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copytree
import subprocess
import sys
from time import monotonic

TASKS = {
    "sphere": ("quick.py", "audit_direct.py"),
    "particle": ("verify_small.py", "chain.py", "edge9.py"),
    "support": ("edge.py",),
    "filtration": ("verify_saved.py",),
    "channels/cert": ("quick.py",),
    "boson": ("nine.py",),
}

def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    base = Path(__file__).resolve().parent / "checks"
    count = 0
    with TemporaryDirectory(prefix="fqhe-") as folder:
        for group, names in TASKS.items():
            dest = copytree(base / group, Path(folder) / group)
            for name in names:
                print(f"== {group}/{name}", flush=True)
                start = monotonic()
                subprocess.run([sys.executable, "-E", "-B", "-X", "utf8", name],
                               cwd=dest, check=True)
                print(f"PASS {group}/{name} ({monotonic()-start:.1f} s)", flush=True)
                count += 1
    print(f"{count} selected checks passed. Full matrix regeneration is separate.")

if __name__ == "__main__":
    main()
