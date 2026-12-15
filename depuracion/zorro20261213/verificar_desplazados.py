"""Control por último impar, dos tablas de iterados y proyección de las salidas."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import numpy as np

from control_cortes import desde_origenes
from control_salida_ocho import reuniones
from verificar_bloques import avanza, clasificar

AQUI = Path(__file__).resolve().parent


def revisar_origenes(radio, restos, salida):
    tabla = {}
    archivo = salida/'desplazados_20261215.jsonl'
    for r, linea in zip(restos,archivo.read_text().splitlines(),strict=True):
        n,x,w,lista = json.loads(linea)
        assert n == r and (x,w) == avanza(n,16)
        admitidos = [d for d in range(-radio,radio+1) if d and clasificar(n,16,x+d,w+2) == 2]
        assert admitidos == [d for d,_,_,_ in lista]
        for d,m,j,B in lista:
            y,v = avanza(m,j)
            assert 0 < m < n and y == x+d and v <= w+2
            assert 0 < B == 2**j*3**(w+2-v) <= 589824
            assert avanza(n+589824,16)[0]+d == avanza(m+B,j)[0]
        tabla[n] = admitidos
    print('Testigos revisados',sum(map(len,tabla.values())),flush=True)
    return tabla


def codigos():
    votos = np.zeros(1<<20,dtype=np.uint8)
    for k in range(1,9):
        for h,r in reuniones(k):
            i = (3**k*(r+1)%(1<<h))//2
            votos[i::1<<(h-1)] |= 1 << (k-1)
    esperado = json.loads((AQUI/'cruces_salida_20261215.json').read_text())['sha256']
    assert sha256(votos.tobytes()).hexdigest() == esperado
    return votos


def empaquetar(bits):
    return int.from_bytes(np.packbits(bits,bitorder='little'),'little')


def encuentros(h, radio):
    # Las dos mitades usan el cociente alto y la tabla de pesos de la parte baja.
    N = 1<<h
    y = np.arange(2*N-radio,3*N+radio,dtype=np.int64)
    u = np.zeros_like(y)
    escalas = np.array([3**i for i in range(h+1)],dtype=np.int64)
    for l in (h//2,h-h//2):
        tabla = np.array([avanza(n,l) for n in range(1<<l)],dtype=np.int64)
        restos = y%(1<<l)
        w = tabla[restos,1]
        u += w
        y = tabla[restos,0]+escalas[w]*(y>>l)
    salida = {}
    for d in range(1,radio+1):
        ok = (y[d:] == y[:-d]) & (u[d:] == u[:-d])
        salida[d] = empaquetar(ok[radio:radio+N])
        salida[-d] = empaquetar(ok[radio-d:radio-d+N])
    return salida


def anterior(h, restos, votos, niveles):
    # Repartir cada W sobre los X posibles con X+1=2^s·W/3^s.
    claves = set(niveles.values())
    cruces = {m:np.zeros(1<<h,dtype=np.uint32) for m in claves}
    W = np.arange(1,1<<21,2,dtype=np.int64)
    for s in range(1,h):
        j = (W*pow(3,-s,1<<h))%(1<<(h-s))
        for m in claves:
            exito = (votos&(m&((1<<s)-1))) != 0
            cuenta = np.bincount(j[exito],minlength=1<<(h-s))
            cruces[m][(1<<s)-1::1<<(s+1)] = cuenta[1::2] << (h-1-s)
    planos = {m:[(i,empaquetar((v>>i)&1)) for i in range(21)] for m,v in cruces.items()}
    planos = {m:[(i,v) for i,v in filas if v] for m,filas in planos.items()}
    base = {n%65536 for n in restos}
    tarea = {r+(a<<16) for r in base for a in range(8)}
    b = {r:0 for r in base}
    for n,resultado in desde_origenes(tarea,19).items():
        if any(resultado):
            b[n%65536] |= 1 << (avanza(n,16)[0]%8)
    bloque = {m:int.from_bytes(bytes([m])*(1<<(h-3)),'little') for m in set(b.values())}
    return planos,{r:bloque[b[r%65536]] for r in restos}


def verificar(h, registros, tabla, votos, niveles, especiales):
    radios = sorted(f['plazo'] for f in registros)
    mascaras = encuentros(h,max(radios))
    planos,previo = anterior(h,tabla,votos,niveles)
    cuenta = {d:[0,0,0] for d in radios}
    for r,lista in tabla.items():
        marca = 0
        orden = sorted(lista,key=abs,reverse=True)
        for d in radios:
            while orden and abs(orden[-1]) <= d:
                marca |= mascaras[orden.pop()]
            if not marca:
                continue
            # Se controla directamente la ausencia de solape en las seis
            # progresiones del corte 32 para los plazos de este lote.
            if r in especiales:
                x = avanza(especiales[r],16)[0]%65536
                assert x == 8185
                for i in range(x,1<<h,65536):
                    if (marca>>i)&1:
                        y = avanza(i,16)[0]
                        s = ((y+1)&-(y+1)).bit_length()-1
                        assert s == 0 or (s+2 <= h-16 and avanza(y,s)[0]%4 != 0)
            a = marca.bit_count()<<20
            b = (marca&previo[r]).bit_count()<<20
            libre = marca&~previo[r]
            c = sum((libre&plano).bit_count()<<i for i,plano in planos[niveles[r]])
            cuenta[d][0] += a
            cuenta[d][1] += b+c
            cuenta[d][2] += int(a > b+c)
    for f in registros:
        a,b,c = cuenta[f['plazo']]
        assert f['total'] == len(tabla)<<(20+h)
        assert Fraction(f['formula'],f['total']) == Fraction(101927363031,365072220160)
        assert f['copa'] == a and f['ambas'] == b
        print('Plazo, radio, padres con ganancia, nuevas unidades',h,f['plazo'],c,a-b,flush=True)


def ejecutar(salida, pendientes, radio, largos):
    restos = sorted(json.loads(pendientes.read_text()))
    tabla = revisar_origenes(radio,restos,salida)
    votos = codigos()
    niveles = {r:sum(1<<i for i,x in enumerate(v) if x is not None)
               for r,*v in map(json.loads,(AQUI/'vecinos_20261215.jsonl').read_text().splitlines())}
    especiales = {f[3]:f[8] for f in map(json.loads,(AQUI/'visitas_menos_uno_20261215.jsonl').read_text().splitlines())}
    assert len(especiales) == 6 and len(niveles) == 6800
    filas = list(map(json.loads,(salida/'cruce_desplazados_20261215.jsonl').read_text().splitlines()))
    assert set(largos) == {f['indice'] for f in filas}
    for h in largos:
        registros = [f for f in filas if f['indice'] == h]
        assert max(f['plazo'] for f in registros) == radio
        verificar(h,registros,tabla,votos,niveles,especiales)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    parser.add_argument('--radio',type=int,required=True)
    parser.add_argument('--largos',type=int,nargs='+',required=True)
    args = parser.parse_args()
    ejecutar(args.salida,args.pendientes,args.radio,args.largos)
