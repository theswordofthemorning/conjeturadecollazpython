"""Segundo cálculo de ventanas admisibles, cobertura y coste en B01."""
from argparse import ArgumentParser
from collections import defaultdict
import json
from pathlib import Path
import sqlite3

from verificar_itinerarios import tabla_raices

AQUI = Path(__file__).resolve().parent


def verificar(directorio, base):
    anteriores = [json.loads(x) for x in (AQUI/'testigos_continuaciones_20261214.jsonl').read_text().splitlines()]
    actuales = [json.loads(x) for x in (directorio/'testigos_terminal_20261215.jsonl').read_text().splitlines()]
    extras = {v[0]: v for v in actuales}
    assert len(extras) == len(actuales) == 661
    raices = list(tabla_raices())
    opciones = defaultdict(list)
    reservas = []
    peor = None
    for l, z, w, niveles in anteriores:
        p, _, _, gs = niveles[-1]
        assert z >= 1 << 32 and l >= 276206 and p <= 52
        s = 4743*l//20000
        inferior = ((25781*z) << (s-32)).bit_length()-1
        brecha = 10000*inferior-2371*(l+p+8)
        peor = min(peor or (brecha, l), (brecha, l))
        if l in extras:
            assert extras[l][:4] == [l,z,w,p]
            assert extras[l][-1][0][3] == gs[:3]
        for m in range(1, 4):
            cantidad = (25781*m*z << 132)+1
            separa = cantidad <= 1 << max(0, 65700-s)
            if separa:
                reservas.append((l+8+p, l))

            def cabe(L):
                entero, parte = divmod(L*593, 2500)
                return separa or cantidad << (32+s-entero) <= raices[parte] << 164

            lo, hi = l+7, l+9+p
            while lo+1 < hi:
                mitad = (lo+hi)//2
                if cabe(mitad):
                    hi = mitad
                else:
                    lo = mitad
            limites = [gs[m-1]]*3 if l not in extras else [k[3][m-1] for k in extras[l][-1]]
            for L in range(hi, min(l+8+p,315966)+1):
                opciones[L].append((l,m,[g >= 2**(L-l-8) for g in limites]))
    assert peor == (151054,276266) and max(reservas) == (276336,276276)
    assert set(opciones)==set(range(276214,315967))
    sin = {(a,b):set() for a in range(3) for b in range(1,4)}
    marcas = defaultdict(list)
    etiquetas = {}
    for L, lista in sorted(opciones.items()):
        for a,b in sin:
            if not any(test[a] and m<=b for l,m,test in lista):
                sin[a,b].add(L)
        if L not in sin[0,2]:
            continue
        l, pruebas = max((l, test) for l, m, test in lista if m==2)
        marcas[l].append(L)
        for a in range(3):
            dos, tres = L not in sin[a,2], L not in sin[a,3]
            etiquetas['abc_terminal_dos',a,L] = int(pruebas[a])+2*dos
            etiquetas['abc_terminal_sitios',a,L] = int(dos)+2*tres
    assert sin[0,3]=={279062,286196,295446} and sin[1,3]=={286196} and not sin[2,3]
    necesarias = {276266} | set(marcas)
    for L in sin[0,3]:
        for k in range(1,4):
            necesarias.add(max(l for l,m,test in opciones[L] if m==k))
    assert necesarias==set(extras) and all(marcas[l]==v[4] for l,v in extras.items())
    assert [len(v) for v in sin.values()]==[15331,908,3,14981,476,1,14733,337,0]
    codigos = {}
    for linea in (directorio/'clases_terminal_20261215.jsonl').read_text().splitlines():
        fila = json.loads(linea)
        assert fila['fecha']=='2026-12-15' and fila['indice']==2372 and fila['total']==908
        for voto, nombre in enumerate(('ninguna','formula','copa','ambas')):
            for L in fila[nombre]:
                k = fila['serie'],fila['plazo'],L
                assert k not in codigos
                codigos[k] = voto
    assert etiquetas == codigos
    unica = json.loads((directorio/'segunda_ventana_20261215.jsonl').read_text())
    l, z, w, p, usos, _, pruebas = unica
    assert (l, p, usos) == (286166, 46, [286196]) and l not in extras
    assert any(x==l and y==z and a==w and t[-1][0]==p for x,y,a,t in anteriores)
    assert any(x==l and m==3 for x,m,g in opciones[286196])
    assert pruebas[0][3][2] < 2**22 <= pruebas[1][3][2]
    assert (2**22+1).bit_length()-1 == (2**22).bit_length()-1 == 22
    assert (2**22-1).bit_length()-1 == 21
    if base:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            votos = {(s,a,int(L)):v for s,a,L,v in db.execute("""
                    SELECT serie,plazo,resto,formula+2*copa FROM fase3clases
                    WHERE fecha='2026-12-15' AND indice=2372
                    AND serie IN ('abc_terminal_dos','abc_terminal_sitios')""")}
            assert votos == codigos
    print('OK. Nueve coberturas, 5448 votos, 661 selecciones y límites de tamaño.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directorio', type=Path, required=True)
    parser.add_argument('--base', type=Path)
    args = parser.parse_args()
    verificar(args.directorio, args.base)
