"""Cruce de los visitantes a distancia entera con la cobertura previa en Ratón."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import json
import numpy as np

from control_bloques import visita
from control_cortes import corte, menor, pruebas
from control_pares_separados import padres
from control_salida_ocho import escribir
from verificar_salida_ocho import salidas

AQUI = Path(__file__).resolve().parent
PREVIA = Fraction(509636809011,1825361100800)
EXTRA = Fraction(3,891289600)


def reunir(largo, radio):
    # Un único sitio x en el corte 16. Se elige un representante positivo
    # también para las diferencias negativas y se controlan las pendientes.
    n = 1 << largo
    y = np.arange(n-radio,2*n+radio,dtype=np.int64)
    w = np.zeros(len(y),dtype=np.uint8)
    for _ in range(largo):
        w += (y&1).astype(np.uint8)
        y = (y>>1)+(y&1)*(y+1)
    marcas = {}
    for d in range(-radio,radio+1):
        if d:
            a,b = radio,radio+n
            t = (y[a:b] == y[a+d:b+d]) & (w[a:b] == w[a+d:b+d])
            assert not t[-1]
            marcas[d] = int.from_bytes(np.packbits(t),'little')
    return marcas


def vecinos(datos, radio, salida):
    tabla = {}
    assert min(x for r,x,w in datos) > radio
    with (salida/'desplazados_20261215.jsonl').open('w') as archivo:
        for r,x,w in datos:
            testigos = []
            for d in range(-radio,radio+1):
                if d:
                    v = visita(r,16,x+d,w+2)
                    if v:
                        testigos.append([d,*v])
            tabla[r] = [fila[0] for fila in testigos]
            escribir(archivo,[r,x,w,testigos])
    print('Padres y testigos',len(tabla),sum(map(len,tabla.values())),flush=True)
    return tabla


def binario(r):
    marcas = 0
    for a in range(8):
        z = r+(a<<16)
        y,p = corte(z,19)
        if any(pruebas(z,19,y,p,lambda v,u: menor(v,u,19))):
            marcas |= 1 << (corte(z,16)[0]%8)
    return marcas


def cubiertos(codigo, largo, etiquetas):
    # Para cada x mod 2^largo se fija s y W mod 2^(largo-s).
    # Se cuentan las salidas admitidas entre las 2^20 elecciones de W.
    # La posición de todos unos no admite reunión con 0<|d|<2^largo.
    q = np.zeros(1<<largo,dtype=np.uint32)
    for s in range(1,largo):
        mascara = codigo & ((1<<s)-1)
        if not mascara:
            continue
        aciertos = (etiquetas&mascara) != 0
        k = largo-s-1
        orden = ((3**s*(2*np.arange(1<<k)+1))%(1<<(k+1)))//2
        casos = aciertos.reshape((-1,1<<k)).sum(0,dtype=np.uint32)[orden]
        q[(1<<s)-1::(1<<(s+1))] = casos << k
    return q


def adicional(marca, largo):
    # El único prefijo de dieciséis letras para X−1 tiene x≡8185.
    # Si la extensión ya admite F por un desplazado se descuenta el
    # solape con las seis progresiones que cierran en el primer PP.
    assert largo >= 16
    monto = 0
    for x in range(8185,1<<largo,65536):
        if not marca & (1 << ((x//8)*8+7-x%8)):
            continue
        y = corte(x,16)[0]
        s = ((y+1)&-(y+1)).bit_length()-1
        assert s+2 <= largo-16
        if s and corte(y,s)[0]%4 == 0:
            monto += 1
    return monto


def medir(largo, radios, datos, tabla, etiquetas, padres_ocho, anteriores, seis, archivo):
    escala = 1 << 20
    total = len(datos) << (20+largo)
    previa = total*(PREVIA+EXTRA)
    assert previa.denominator == 1
    antiguas = {k:cubiertos(k,largo,etiquetas) for k in set(padres_ocho.values())}
    sitios = np.arange(1<<largo,dtype=np.uint8)%8
    ocupados = {m:int.from_bytes(np.packbits((m>>sitios)&1),'little')
                for m in set(anteriores.values())}
    coincidencias = reunir(largo, max(radios))
    print('Plazo, radio, reducción sola, solape previo, solape seis, nuevas, padres que ganan, unión',flush=True)
    for radio in radios:
        propia = comun = comun_seis = suma = ganan = 0
        for r,x,w in datos:
            marca = 0
            for d in tabla[r]:
                if abs(d) <= radio:
                    marca |= coincidencias[d]
            if not marca:
                continue
            propia += marca.bit_count()*escala
            libre = marca & ~ocupados[anteriores[r%65536]]
            comun += (marca ^ libre).bit_count()*escala
            if libre:
                mascara = np.unpackbits(np.frombuffer(libre.to_bytes(1<<(largo-3),'little'),np.uint8))
                ocho = int(np.sum(antiguas[padres_ocho[r]],where=mascara.view(np.bool_),dtype=np.uint64))
                antes = adicional(libre,largo)*escala if r in seis else 0
                comun += ocho
                comun_seis += antes
                nuevo = libre.bit_count()*escala-ocho-antes
                assert nuevo >= 0
                suma += nuevo
                ganan += int(nuevo > 0)
        assert suma == propia-comun-comun_seis
        unidos = Fraction(int(previa)+suma,total)
        print(largo,radio,propia,comun,comun_seis,suma,ganan,unidos,float(unidos),flush=True)
        escribir(archivo,dict(serie='cruce_desplazados',fecha='2026-12-15',indice=largo,
                 plazo=radio,total=total,formula=int(previa),copa=propia,ambas=comun+comun_seis))


def ejecutar(salida, largos, radios):
    datos = padres()
    tabla = vecinos(datos,max(radios),salida)
    anteriores = {r%65536:binario(r%65536) for r in {x%65536 for x,_,_ in datos}}
    assert sum(m.bit_count() for m in anteriores.values()) == 2446
    padres_ocho = {r:sum(1<<i for i,d in enumerate(f) if d)
                   for r,*f in map(json.loads,(AQUI/'vecinos_20261215.jsonl').read_text().splitlines())}
    seis = {json.loads(l)[3] for l in (AQUI/'visitas_menos_uno_20261215.jsonl').read_text().splitlines()}
    assert len(seis) == 6
    etiquetas = salidas(AQUI)
    with (salida/'cruce_desplazados_20261215.jsonl').open('w') as f:
        for largo in largos:
            medir(largo,radios,datos,tabla,etiquetas,padres_ocho,anteriores,seis,f)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--largos',type=int,nargs='+',required=True)
    parser.add_argument('--radios',type=int,nargs='+',required=True)
    args = parser.parse_args()
    assert 16 <= min(args.largos) <= max(args.largos) <= 21
    assert 1 <= min(args.radios) <= max(args.radios) <= 232
    ejecutar(args.salida,args.largos,args.radios)
