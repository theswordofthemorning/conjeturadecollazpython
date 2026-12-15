"""Cierre hasta la visita de un paso y código de ventanas en base 81."""
from argparse import ArgumentParser
from collections import deque
from pathlib import Path

from control_franjas import construir, hijos, tapado
from control_reinicios import paso


INICIO = (2, 4, 44)
META = (0, 2, 59)
LARGO = 16


def sucesores(tabla, clave, banda):
    z,c,t = clave
    for j,d,l,r,a in hijos(z,c,*banda):
        if not tapado(tabla,j,d,l,r):
            destino = j,d,(41*(3**a*t+a)) % 81
            # Construir dos representantes con el bit y resto prescritos.
            x = 8100+t+81*((a-t) % 2)
            y = 3*x+c if z == 0 else (x+c)//3**(z-1)
            assert z == 0 or 3**(z-1)*y == x+c
            u,v = paso(x),paso(y)
            assert j == z+x%2-y%2
            assert destino == (j, v-3*u if j == 0 else 3**(j-1)*v-u, u%81)
            yield a,destino,(l,r)


def encerrar():
    tabla = construir()
    bandas = {INICIO:(1140,1141)}
    cola = deque([INICIO])
    while cola:
        k = cola.popleft()
        for _,t,(u,v) in sucesores(tabla,k,bandas[k]):
            if t == META:
                continue
            l,r = bandas.get(t,(4251,0))
            if u<l or r<v:
                bandas[t] = min(l,u),max(r,v)
                cola.append(t)
    grafo = {}
    for k,banda in bandas.items():
        assert k[0] <= 4 and k[1] and k != META
        grafo[k] = {}
        for a,t,(l,r) in sucesores(tabla,k,banda):
            if t == META:
                assert r <= 532
                print('Entrada en la marca',k,a,(l,r))
            else:
                assert bandas[t][0] <= l <= r <= bandas[t][1]
            grafo[k][a] = t
    distancia = {INICIO:0}
    cola = deque([INICIO])
    while cola:
        k = cola.popleft()
        for t in grafo[k].values():
            if t not in distancia:
                distancia[t] = distancia[k]+1
                if t != META:
                    cola.append(t)
    assert len(distancia) == len(bandas)+1
    print('Estados, pasos mínimos desde 21',len(bandas),distancia[META])
    return bandas,grafo,distancia


def codificar(grafo):
    cuentas = {k:[1] for k in grafo}
    for i in range(LARGO):
        for k,aristas in grafo.items():
            cuentas[k].append(sum(cuentas[t][i] for t in aristas.values() if t != META))
    for k,vector in cuentas.items():
        # Independiente de la suma desde el final. Levantar las cifras
        # en orden desde el inicio, con comprobación de cada destino.
        capa = [(k,k[2],k[2],81)]
        for i in range(LARGO):
            nueva = []
            for s,r,x,p in capa:
                for bit in (0,1):
                    v = x+bit*p
                    t = grafo[s].get(v%2)
                    if t in grafo:
                        assert paso(v) % 81 == t[2]
                        nueva.append((t,r+bit*(81<<i),paso(v),p*3**(v%2)))
            capa = nueva
        assert len(capa) == vector[-1] == len({r for _,r,_,_ in capa})
    modulo = 81<<LARGO
    total = sum(v[-1] for v in cuentas.values())
    assert total == 342929 and modulo == 5308416
    minimo = 1989627
    assert (total+21+LARGO)*modulo + 12*total*minimo < minimo*modulo
    assert 17*4 < 2*3*12 and 532*4*2 < 500*3*3
    print('Ventana, módulo, filas con sus residuos', LARGO,modulo,total)
    print('Margen del palomar en el resto mínimo',
          minimo*modulo-(total+21+LARGO)*modulo-12*total*minimo)
    return cuentas


def fuente(bandas,distancia,cuentas):
    lineas = [
        '/- Generado por control_uno_prefijo.py. Altura en unidades de n/500. -/',
        'import PrefijoVisita','namespace Franjas.Una',
        'def filas : List Casilla := [']
    lineas.append(',\n'.join(f'  ⟨{z},{c},{t},({l},{r}),{distancia[z,c,t]}⟩'
                 for (z,c,t),(l,r) in sorted(bandas.items()))+']')
    lineas.append('def tabla : Nat → Nat → Nat → Banda × Nat × List Nat')
    base = 0
    for (z,c,t),vector in sorted(cuentas.items()):
        lineas.append(f'  | {z}, {c}, {t} => ({bandas[z,c,t]}, {base}, {vector})')
        base += vector[-1]
    return '\n'.join(lineas+['  | _, _, _ => ((0,0), 0, [])','end Franjas.Una',''])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    args = parser.parse_args()
    bandas,grafo,distancia = encerrar()
    cuentas = codificar(grafo)
    args.salida.write_text(fuente(bandas,distancia,cuentas),encoding='utf-8')
