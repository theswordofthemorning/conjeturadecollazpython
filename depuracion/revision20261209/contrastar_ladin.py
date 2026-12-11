"""Contraste sin extrapolación de las tres medias con el suplemento público de Ladin."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
from subprocess import run
from zipfile import ZipFile


HUELLA = 'b739bc08924f605fe80fcca39c2cfb1ceba9ba33e06fe06d2b13c0ff09417833'
EXPONENTE = 8


def raiz_superior(x):
    escala = 10**12
    n = x.numerator*escala**2
    r = isqrt(n//x.denominator)
    return F(r + (r*r*x.denominator < n), escala)


def media_superior(media, rango, n):
    x = F(EXPONENTE*rango, n)
    return media+x+raiz_superior(x*x+2*x*media)


def intervalos(n, suma, vivos, n_piloto, previos, cuadrados, corte, prefactor):
    media = F(suma, n)
    p = F(vivos, n)
    varianza = media_superior(F(cuadrados, n_piloto), (corte-10)**2, n_piloto)
    error_media = raiz_superior(2*EXPONENTE*varianza/n) + F(2*EXPONENTE*corte, 3*n)
    p_inf = max(0, p-raiz_superior(2*EXPONENTE*p/n)-F(2*EXPONENTE, 3*n))
    p_sup = media_superior(p, 1, n)
    p_previo = media_superior(F(previos, n_piloto), 1, n_piloto)
    u = F(97, 100)**1024 * F(53, 3) + F(50, 3)*p_previo
    exceso_contador = 29*prefactor*F(28, 29)**corte
    inferior = media-error_media + 3*p_inf
    superior = media+error_media + exceso_contador + (28+F(169, 64))*p_sup + u/64
    return inferior, superior


def milesimas(inferior, superior):
    return inferior.numerator*1000//inferior.denominator, -((-superior.numerator*1000)//superior.denominator)


def analizar(archivo, lector):
    if sha256(archivo.read_bytes()).hexdigest() != HUELLA:
        raise ValueError('El ZIP no coincide con la versión cotejada del suplemento.')
    with ZipFile(archivo) as z:
        lotes = sorted(p for p in z.namelist() if '/T176_long_batches/' in p and p.endswith('.txt'))
        pilotos = sorted(p for p in z.namelist() if '/T176_pilot/' in p and p.endswith('.txt'))
        assert len(lotes) == len(pilotos) == 16
        filas = [list(map(int, z.read(p).split())) for p in lotes]
        assert all(len(fila) == 9 and fila[0] == 1250000 for fila in filas)
        n, suma, vivos = (sum(f[i] for f in filas) for i in (0, 4, 8))
        n_piloto = vivos_antes = cuadrados = cortas = 0
        grupos = {1: [0]*6, -1: [0]*6}
        for p in pilotos:
            datos = z.read(p)
            lote = int(Path(p).stem.split('_')[-1])
            resultado = run([lector, str(lote)], input=datos, capture_output=True, check=True)
            cabecera, *subgrupos = resultado.stdout.decode().splitlines()
            marca, recibido, cantidad, llegadas = cabecera.split()
            assert (marca, int(recibido), int(cantidad)) == ('lote', lote, 40000)
            cortas += int(llegadas)
            assert len(subgrupos) == 2
            for linea in subgrupos:
                signo, *valores = map(int, linea.split())
                assert len(valores) == 6
                grupos[signo] = [x+y for x, y in zip(grupos[signo], valores)]
            for linea in datos.splitlines():
                llegada, _, _, _, salidas = map(int, linea.split())
                assert salidas >= 0 and (llegada == -1 or 0 < llegada <= 10**7)
                n_piloto += 1
                vivos_antes += llegada == -1 or llegada > 10**7-1024
                cuadrados += (min(salidas, 800)-10)**2
    assert n == 20000000 and n_piloto == 640000
    print('suma, cadenas, supervivientes:', suma, n, vivos)
    print('piloto, supervivientes previos, cuadrados, llegadas hasta 32:',
          n_piloto, vivos_antes, cuadrados, cortas)
    print('signo, muestra, suma, cuadrados, vivos, previos, suma de tiempos de entrada')
    for signo, valores in grupos.items():
        print(signo, *valores)
    print('intervalos simultáneos de E[M] al 99%, milésimas enteras exteriores')
    print('0 1', *milesimas(*intervalos(n,suma,vivos,n_piloto,vivos_antes,cuadrados,800,4)))
    for signo, (n_grupo, suma_grupo, ss, v, previo, _) in grupos.items():
        intervalo = intervalos(n_grupo,suma_grupo,v,n_grupo,previo,ss,300,6)
        print(2, signo, *milesimas(*intervalo))
    # Hay seis colas por intervalo; e^8>2900. El tope de nivel de pairmc
    # tiene probabilidad conjunta <10^-6 por Azuma maximal.
    fallo = F(18, 2900)+4*n*F(28, 29)**800+F(1, 10**6)
    assert fallo < F(1, 100)


if __name__ == '__main__':
    analizador = ArgumentParser(description=__doc__)
    analizador.add_argument('suplemento', type=Path)
    analizador.add_argument('lector', type=Path, help='Ejecutable compilado desde leer_prefijos_ladin.cpp.')
    opciones = analizador.parse_args()
    analizar(opciones.suplemento, opciones.lector.resolve())
