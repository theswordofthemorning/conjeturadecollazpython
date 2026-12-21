"""Codex B. Sustituye sólo la evaluación recursiva repetida de G por su tabla."""
from pathlib import Path
from sys import argv
d = Path(argv[1])
p = d/'CodexBPrefijos.py'
s = p.read_text()
a = "from repartirRamas import Profunda\n"
b = """from repartirRamas import Profunda as Original
from functools import lru_cache

class Profunda(Original):
    @lru_cache(maxsize=None)
    def tabla_de(self, k):
        buf=Path(__file__).resolve().with_name("ganancia"+str(k)).read_bytes()
        assert len(buf)==2*3**k
        return memoryview(buf).cast('H')

    def ganancia(self,z,k):
        n=self.tabla_de(k)[z]
        if k==10:
            assert n==super().ganancia(z,k)
        return n
"""
assert s.count(a)==1
with (d/'CodexBRapida.py').open("x") as f:
    f.write(s.replace(a,b))
