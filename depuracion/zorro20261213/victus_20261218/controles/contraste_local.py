"""Cotejo independiente del ZIP con los perfiles archivados de los diez padres.
No escribe en el laboratorio. Ejecución sin -O en Python 3.10 o posterior.
"""
import argparse
import ast
import csv
import sys
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

getcontext().prec = 28
M = 589824
B = 2**14
K = 3**14
P = 8*B
R = 212383


def recorrer(x, pasos):
    """Devuelve punto final, peso y mínimo entre todos los tiempos."""
    minimo = x
    peso = 0
    for _ in range(pasos):
        if x % 2 == 1:
            x = 3*x + 1
            peso += 1
        x //= 2
        minimo = min(minimo, x)
    return x, peso, minimo


def decimal(c):
    return Decimal(c.numerator)/Decimal(c.denominator)


def filas(ruta):
    with ruta.open(encoding='utf-8', newline='') as archivo:
        return list(csv.reader(archivo))[1:]


def revisar(datos, laboratorio):
    sys.path.insert(0, str(laboratorio.resolve()))
    import control_diez_padres as lab
    pilotos = lab.leer(laboratorio)
    perfiles = (laboratorio/'evidencia_diez_padres.txt').read_text().splitlines()
    esperado = {int(l.split()[0]):l.split() for l in perfiles if l.split()[0].isdigit()}
    fuente = Path(__file__).with_name('Ramas.lean').read_text()
    ramas = ast.literal_eval(fuente.split('def lista : List Nat :=')[1].split('set_option')[0].strip())
    assert len(set(ramas)) == len(ramas) == 467
    perfil_t = (datos/'perfil_30.txt').read_text().strip()
    assert len(perfil_t) == B
    datos_t = {int(f[5]):(int(f[6]),int(f[7])) for f in filas(datos/'ramas_ipp.csv')}
    traspaso = {int(r):(int(q),int(t)) for r,q,t in filas(datos/'transferencia.csv')}
    comunes = [lab.letra(lab.resolver(*lab.caso_comun(i))) for i in range(B)]
    assert lab.huella(comunes) == '9fc01fb87cfec920'
    validos = []
    inversa = pow(531441, -1, P)
    print('Conteo independiente de identidades afines')
    for _,r,_,_ in pilotos:
        x,w,_ = recorrer(r,16)
        if w != 11 or x%3 != 2:
            assert r not in traspaso
            continue
        q0 = (x+1)//3
        assert 27*q0 < 25*r and traspaso[r] == (q0, (121664-q0)*inversa%P)
        assert 27*531441 < 25*M
        validos.append(r)
        for i in ramas:
            t = inversa*(i-q0)%P
            n = r+M*t
            y, peso, minimo = recorrer(n,30)
            assert peso == 20 and y%8 == 5
            m = (y-1)//4
            z, extra, menor = recorrer(y,3)
            assert 0 < m < n and m%2 == 1 and z == (3*m+1)//2 and extra == 1
            # 9*2^33 por 3^21/2^33 y 2*3^22 por 3/2 coinciden en 3^23.
            assert M*P == 9*2**33 and 2*3**22 < M*P
            if r == R:
                assert (n, m) == datos_t[t] and min(minimo, menor) == n
    assert len(validos) == len(traspaso) == 1570
    print(len(validos), 'padres compatibles,',len(validos)*len(ramas),'pares comprobados')
    print('r,huella_q,ganan,ganancia_pp,cobertura_30,cobertura_30_mas_IPP')
    for _,r,_,u in pilotos[:10]:
        q0 = traspaso[r][0]
        perfil = comunes.copy()
        for i,letra in enumerate(comunes):
            if letra == '.':
                continue
            caso = lab.caso_propio(i,r,q0)
            testigos = lab.resolver(*caso)
            lab.comprobar(testigos,*caso)
            perfil[i] = lab.letra(testigos)
        huella = lab.huella(perfil)
        assert huella == esperado[r][8]
        if r == R:
            assert ''.join(perfil[(q0+531441*t)%B] for t in range(B)) == perfil_t
        por_letra = Counter(perfil)
        s = (2*por_letra['-']+por_letra['<']+por_letra['>'])*u
        assert s == int(esperado[r][9])
        previo = 1-Fraction(s, 2*B*K)
        ganan = 0
        for i in ramas:
            t = (i-q0)*inversa%P
            y, _, _ = recorrer(r+M*t,30)
            assert y%8 == 5
            # En el patrón impar-par-par decide el derecho en tipo 1
            # y el izquierdo en tipo 2. Se comprueba la igualdad en el reloj.
            l, d = y//3, 3*y+y%3
            if y%3 == 1:
                assert recorrer(y,1)[0] == recorrer(d,1)[0]
                lado = '>'
            else:
                assert recorrer(y,3)[0] == recorrer(l,3)[0]
                lado = '<'
            ganan += perfil[i%B] not in ('.','=',lado)
        ganancia = Fraction(ganan*u, P*K)
        print(r,huella,ganan,*(f'{decimal(100*a):.10f}' for a in (ganancia,previo,previo+ganancia)),sep=',',flush=True)
        if r == R:
            assert ganancia == Fraction(1770675799,626913312768)
            cruce = {}
            for t in range(P):
                n = R+M*t
                y, w, minimo = recorrer(n,30)
                final, _, desde = recorrer(y,3)
                letra = perfil_t[t%B]
                if min(minimo,desde) < n or letra in ('.','='):
                    continue
                if letra == '-':
                    cruce[t] = 2
                    continue
                z = y
                if y%3 == 2:
                    # Si no se ve el primer par entre los dos primeros pasos,
                    # el bit decisivo queda libre y pesa la mitad.
                    if y%4 == 3:
                        cruce[t] = 1
                        continue
                    if z%2:
                        z = (3*z+1)//2
                    assert z%2 == 0
                    z //= 2
                lado = '>' if z%2 else '<'
                if letra != lado:
                    cruce[t] = 2
            assert set(datos_t) <= cruce.keys() and all(cruce[t]==2 for t in datos_t)
            pendiente = Fraction(sum(cruce.values())*u, 2*P*K)
            assert pendiente == Fraction(2407664095,39182082048)
            print('Corte 33 combinando piloto, descensos e IPP',decimal(100*(1-pendiente+ganancia)))
    assert 55115265241+62762119218*24539 > R
    assert (55115265241+62762119218*24539)%M == R
    for k in (0,1,25):
        n = 244399519 + 9663676416*2048*k
        m = 188335371+2*3**27*k
        assert m<n and recorrer(n,41)[:2] == (282503057+3**28*k,26)
        assert recorrer(m,1)[0] == 282503057+3**28*k
    print('Verificaciones completadas.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Ejecutar sin -O')
    p = argparse.ArgumentParser()
    p.add_argument('--paquete',type=Path,required=True)
    p.add_argument('--zorro',type=Path,required=True)
    args = p.parse_args()
    revisar(args.paquete.resolve()/'datos', args.zorro)
