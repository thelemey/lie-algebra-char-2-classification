"""Cross-check all four q=1 models of Note 277 with the same direct calculation."""
from rank277 import special,example
from model124 import export
from run279 import run
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

if __name__=="__main__":
    for tag in sys.argv[1:] or ["I","II","III","IV"]:
        assert tag in ("I","II","III","IV")
        M=special() if tag=="II" else example("plus" if tag=="III" else "minus",tag=="IV")
        with TemporaryDirectory() as d:
            f=Path(d)/("q1_"+tag+".txt")
            export(M,f)
            run(tag,str(f))
