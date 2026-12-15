"""Control independiente. Recorrido directo de testigos y de todas las salidas."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sqlite3
import numpy as np

from verificar_rama_impar import proyeccion


def adelantar(x,j):
    for i in range(j):
        x = x//2 + (x+1 if x%2 else 0)
    return x


def posible(x,p,h,r):
    # Recorrer por cantidad de impares. Antes de cada uno se prueban, de
    # golpe, las mitades en sentido inverso. Se usa la pendiente máxima real.
    frontera = [(x,0)]
    for w in range(p+1):
        nueva = []
        for m,j in frontera:
            if m<r and 2**j*3**(p-w)<=9*2**h:
                return True
            if w<p:
                for l in range(h+4-(p-w)-j):
                    a,b = divmod((m<<(l+1))-1,3)
                    if not b:
                        nueva.append((a,j+l+1))
        frontera = nueva
        if not frontera:
            break
    return False


def controlar_vecinos(ruta,pendientes):
    datos = {}
    for fila in (ruta/'vecinos_20261215.jsonl').read_text().splitlines():
        r,*visitas = json.loads(fila)
        assert len(visitas)==8 and r not in datos
        datos[r] = visitas
        for k,v in enumerate(visitas,1):
            h = 16+k
            modulo = 9*2**h
            # Levantar desde el origen fijando un bit por vez.
            n = r
            for i in range(16,h):
                if proyeccion(n,i)%2==0:
                    n += 9*2**i
            y = proyeccion(n,h)
            assert y is not None and n<modulo
            u,e = divmod(y+1,3**k)
            assert not e and u>1
            dif = (proyeccion(n+modulo,h)-y)//3**k
            if v is None:
                p = 0
                while 3**p<dif:
                    p += 1
                assert dif==3**p and not posible(u-1,p,h,n)
            else:
                m,j,b = v
                assert 0<m<n and 0<b<=modulo and b%2**j==0
                assert adelantar(m,j)==u-1 and adelantar(m+b,j)==u-1+dif
                for s in (0,1,9):
                    a = 2**s
                    assert adelantar(n+modulo*a,16)+1 == 2**k*(adelantar(m+b*a,j)+1)
    assert sorted(datos)==sorted(json.loads(pendientes.read_text())) and len(datos)==6800
    lineas = (ruta/'clases_vecinos_20261215.jsonl').read_text().splitlines()
    assert len(lineas)==8
    for k,linea in enumerate(lineas,1):
        f = json.loads(linea)
        assert f['indice']==16 and f['plazo']==k and f['total']==len(datos)
        for a,grupo in enumerate(('ninguna','formula','copa','ambas')):
            marca = [r for r,l in datos.items() if bool(l[k-1])==bool(a&1) and any(l[:k])==bool(a&2)]
            assert sorted(marca)==f[grupo]
    return datos


def salidas(ruta):
    dato = json.loads((ruta/'cruces_salida_20261215.json').read_text())
    assert dato['plazo']==21
    votos = np.zeros(1<<20,dtype=np.uint8)
    for inicio in range(0,1<<20,1<<16):
        z = np.arange(inicio,inicio+(1<<16),dtype=np.int64)*2
        x = z.copy()
        a = np.zeros_like(x)
        for i in range(21):
            a += x%2
            x = np.where(x%2==0,x//2,(3*x+1)//2)
        for k in range(1,9):
            w = 3**k*(z+1)
            y = w-1
            b = np.full_like(x,k)
            for i in range(21):
                b += y%2
                y = np.where(y%2==0,y//2,(3*y+1)//2)
            seleccion = (x==y)&(a==b)
            votos[(w[seleccion]%(1<<21))//2] |= 1<<(k-1)
    assert sha256(votos.tobytes()).hexdigest()==dato['sha256']
    assert dict(dato['parejas'])=={i:c for i,c in enumerate(np.bincount(votos)) if c}
    return votos


def comprobar(datos,votos):
    freq = Counter(map(int,votos))
    # La multiplicación por tres empareja W=3 mod 4 con 3W=1 mod 4.
    for i in range(1,len(votos),2):
        assert int(votos[(3*i+1)%len(votos)]) == (2*int(votos[i])+1)%256
    exitos = 0
    for lista in datos.values():
        for w,c in freq.items():
            for k,v in enumerate(lista,1):
                if v and w&(1<<(k-1)):
                    exitos += c*(1<<(8-k))
                    break
    razon = Fraction(exitos,len(datos)*len(votos)*256)
    assert razon==Fraction(163522842931,1825361100800)
    print('Confirmados',len(datos),'padres,',len(votos),'restos impares y proporción',razon)


def base_datos(base,datos):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as conexion:
        filas = conexion.execute("SELECT plazo,CAST(resto AS INTEGER),formula,copa FROM fase3clases WHERE serie='abc_vecinos'").fetchall()
        assert len(filas)==8*len(datos)
        for k,r,f,c in filas:
            assert (f,c)==(bool(datos[r][k-1]),any(datos[r][:k]))
        print('SQLite',len(filas),'votos verificados')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directorio', type=Path, required=True)
    parser.add_argument('--pendientes', type=Path, required=True)
    parser.add_argument('--base', type=Path)
    opciones = parser.parse_args()
    datos = controlar_vecinos(opciones.directorio,opciones.pendientes)
    comprobar(datos,salidas(opciones.directorio))
    if opciones.base:
        base_datos(opciones.base,datos)
