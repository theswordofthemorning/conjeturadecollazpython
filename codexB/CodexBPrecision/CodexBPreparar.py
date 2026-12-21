"""Codex B. Eleva el tope de palabrasSigno solo en una copia local nueva."""
from pathlib import Path
from sys import argv
inicio, fin = map(Path, argv[1:])
fin.mkdir()
(fin/"directoAltura.cpp").write_bytes((inicio/"directoAltura.cpp").read_bytes())
s = (inicio/"palabrasSigno.cpp").read_text()
cambios = (("assert(k>=10&&k<=13);", "assert(k>=10&&k<=15);"),
           ("vector<Ruta> palabras[16];", "vector<Ruta> palabras[17];"))
for a, b in cambios:
    assert s.count(a) == 1
    s = s.replace(a, b)
(fin/"palabrasSigno.cpp").write_text(s)
