"""Segunda suma exacta y comprobación hacia atrás de costes por tritos."""
from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction as F
from hashlib import sha256
from math import ceil
from pathlib import Path


def tabla(ruta):
    with ruta.open(encoding='utf-8') as f:
        yield from DictReader(f)


def recorrido(i,h):
    # Coeficientes condicionados al trito visto. Se empieza en el
    # horizonte con 3/precio². En un paso impar se promedian tres
    # restos, uno de los cuales (cero) no admite llegada.
    # Una sola escala admite todos los denominadores de ambos cálculos.
    base = (3**(h+1))*(4**(4+i+h))

    def calcular(pagar):
        actual = {}
        for l in range(h,-1,-1):
            nuevo = {}
            num = 2**(4+i+l)
            for r in range(l+1):
                den = 3**(2+r)
                if num<den:
                    break
                assert num!=den
                if l==h:
                    valor = 0 if pagar else 3*den**2*(base//num**2)
                    marcado=valor if num>=3*den else 0
                    nuevo[r]=(valor,valor,marcado,marcado)
                    continue
                claro,oscuro=0,0
                if 2*num<3*den:
                    if pagar and r>=14:
                        claro=oscuro=base
                else:
                    p,q,_,s=actual[r+1]
                    assert (p+q)%3==0 and (p+s)%3==0
                    claro=(p+q)//3
                    oscuro=(p+s)//3
                p,q,t,s=actual[r]
                # Estados ordenados por (limpio 1, limpio 2, malo 1, malo 2).
                # La transición por bit par de un resto 2 siempre da
                # un resto 1 malo. Un impar con nuevo resto 1 limpia.
                nuevo[r]=(q,t+claro,s if num>=3*den else 0,
                          t+oscuro if num>=3*den else 0)
            actual=nuevo
        return F(actual[0][0]+actual[0][1],3*base)
    return calcular(True),calcular(False)


def contrastar(ruta,b,h):
    # Los límites anteriores de Codex B se comparan como fracciones.
    original = (b/'CodexBRacionales.txt').read_text().splitlines()
    cota = {int(p):tuple(map(F,[f,c,s]))
            for p,f,c,s in (t.split() for t in original[2:])}
    base = F(original[0].split()[1])
    largo = F(original[1].split()[1])
    for nombre in ['base.txt','prefijos.txt','desde16.bin',*(f'col{i}.txt' for i in [1,4,5,7,8])]:
        clave = 'Cdf.bin' if nombre=='desde16.bin' else nombre[0].upper()+nombre[1:]
        archivo = 'CodexB'+clave
        esperado = next(l.split()[0] for l in (b/'CodexBHuellas.txt').read_text().splitlines()
                        if l.split()[1]==archivo)
        assert sha256((ruta/nombre).read_bytes()).hexdigest()==esperado
    filas = list(tabla(ruta/'largos.csv'))
    origen = (b/'CodexBLargas.txt').read_text().splitlines()
    assert len(filas)==len(origen)==137 and sum(F(t['importe']) for t in filas)==largo
    for f,t in zip(filas,origen):
        v=list(f.values())
        assert v[:6]==t.split()[:6]
        assert F(t.split()[6])==F(ceil(F(v[6])*10**21),10**12)
    pasos = list(tabla(ruta/'pasos.csv'))
    coste = []
    for i,t in enumerate(pasos):
        a,b0=recorrido(i,h)
        assert int(t['i'])==i and a==F(t['hasta']) and b0==F(t['resto'])
        assert F(t['coste'])==a+b0
        coste.append(a+b0)
    inter = {(int(f['g']),int(f['D'])):int(f['antes'])-int(f['despues'])
             for f in tabla(ruta/'interseccion.csv')}
    # Comprobación de la cola sumando desde el corte el término inicial
    # y las series geométricas exactas con razón 1/2 y 1/4.
    m=len(coste)
    p=F(9,2**(4+m))
    constante = F(143+m,4)+F(5,16)+F(2**15,3**17)
    cola = p*p/(1-F(1,4))+p*(2*constante+F(1,2))
    for f in tabla(ruta/'saldo.csv'):
        padre=int(f['padre'])
        a=(padre+1)//65536
        fraccion,corto,previa=cota[padre]
        assert F(f['anterior'])==previa and F(f['base'])==base and F(f['largo'])==largo
        assert F(f['corto'])==corto and F(f['cola'])==cola
        mejora = 0
        for l in (ruta/f'col{a}.txt').read_text().splitlines():
            _,g,d,n=map(int,l.split())
            mejora += inter.get((g,d),0)*n
        quita = (corto-F(mejora,(2**373)*(3**14)))
        assert quita==F(f['cruzado'])
        libre = (base-largo)*fraccion - quita - base*cola
        for t in tabla(ruta/'centros.csv'):
            if a==int(t['a']):
                impacto = F(int(t['gasto']),2**373) + int(t['ceros'])*(base-largo)
                libre -= coste[int(t['i'])]*impacto
        assert libre==F(f['libre']) and libre*10**7>1
        print('Padre',padre,'supera 100 por mil millones en la cota a toda precisión')
    print('Controles de columnas, mallas y recursión de tritos correctos.')


if __name__=='__main__':
    op=ArgumentParser(description=__doc__)
    op.add_argument('--datos',type=Path,required=True)
    op.add_argument('--referencia',type=Path,required=True)
    op.add_argument('--horizonte',type=int,required=True)
    args=op.parse_args()
    contrastar(args.datos,args.referencia,args.horizonte)
