"""Codex B. Construir las columnas, extraer ejemplos y preparar las 28 filas de Lean."""
from collections import Counter
from csv import reader, writer
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256

PASO = 589824
PADRES = [65535,262143,327679,458751,524287]


def T(x):
    return (3*x+1)//2 if x%2 else x//2


def correr(n,x):
    p = 0
    for _ in range(n):
        p += x%2
        x = T(x)
    return x,p


def tabla_diez():
    # Se elevan las imágenes de T². Desde cada destino común se comprueba la inversión.
    ramas = {(9*x+5)//4: x%9 for x in range(3,36,4)}
    assert len(ramas)==9
    imagen = [(2,f,r,81) for r,f in ramas.items()]
    modulo = 3**12
    marcas = [0]*modulo
    for b in range(2,11):
        proxima = []
        for k,f,x,m in imagen:
            assert b==k and 0<x<m and modulo%m==0
            for i in range(x,modulo,m):
                marcas[i] |= 1<<f
            z = x if x%2==0 else x+m
            y = x if x%2 else x+m
            proxima.extend(((b+1,f,T(z),m),(b+1,f,T(y),3*m)))
        imagen = proxima
        if b==9:
            assert max(marcas)<511
    todas = [x for x,f in enumerate(marcas) if f==511]
    assert todas==list(range(8180,modulo,59049))
    tiempos = {1:9,2:3,3:10,4:7,5:7,6:10,7:8,8:2,0:8}
    for x in todas:
        arbol = [(x,0)]
        candidatos = []
        for k in range(1,11):
            arbol = [(v,e) for y,p in arbol for v,e in
                     ([(2*y,p),((2*y-1)//3,p+1)] if y%3==2 else [(2*y,p)])]
            if k>1:
                for v,p in arbol:
                    if v%4==3:
                        candidatos.append((v%9,k,v,p))
        septima = [fila for fila in candidatos if fila[0]==7]
        assert septima==[(7,8,(256*x-5)//9,2)]
        for f,d in tiempos.items():
            assert any(g==f and b==d and p<=8 and 9*v<=256*x-5 and
                       9*2**b<=256*3**p for g,b,v,p in candidatos)
    w = (256*8180-5)//9
    hallados = []
    max_d = 0
    for a in range(w+1,234769):
        assert 9*a<=256*(8180+59049)-5
        x,j = a,0
        while x not in (1,8180):
            x = T(x)
            j += 1
            assert j<=10000
        if x==8180:
            hallados.append((a,j))
        max_d = max(max_d,j)
    assert len(hallados)==1 and hallados[0][0]==234768
    print('Frosio, primera solución sin límite de J',hallados[0],'pasos máximos revisados',max_d)


def cotas():
    # Para q≤25 una pendiente insuficiente limita el tamaño posible de x.
    for t in (0,1,2,3,4,5):
        limite = -1
        for q in range(1,26):
            for k in range(t+q+1):
                p = t+q-k
                a,b = 3**p,2**q*3**t
                if a<b:
                    limite = max(limite,(a*(2**k-1)-b)//(b-a))
        assert limite<65535
        print('Máximo x al perder en pendiente',t,limite)
    # Revisión de los enteros pequeños en J=0 hasta el tope 22.
    M = max((3**p*(2**(q-p)-1)-2**q)//(2**q-3**p)
            for q in range(2,23) for p in range(q+1) if 3**p<2**q)
    assert M==804
    maximo = [0]*9
    for z in range(1,M+1):
        if z%9 not in (1,7):
            continue
        bits = 0
        for y in range(3,z,4):
            u = T(y)
            for i in range(2,18 if z%9==1 else 23):
                u = T(u)
                if u==z:
                    bits |= 1<<(y%9)
        maximo[z%9] = max(maximo[z%9],bits.bit_count())
    assert max(maximo)<9
    print('Excepciones de tamaño, hasta',M,'máximo de ramas en 1 y 7',maximo[1],maximo[7])


def cargar(ruta):
    with ruta.open() as f:
        return [tuple(map(int,r)) for r in reader(f)]


def testigos(x,dx,j,q):
    z,p = correr(j,x)
    assert j==p
    dz = dx//(2**j)*3**j
    assert dx%2**j==0
    caminos = [(z,0)]
    datos = {}
    for d in range(1,j+q+1):
        sigue = []
        for u,m in caminos:
            sigue.append((2*u,m))
            if u%3==2:
                sigue.append(((2*u-1)//3,m+1))
        caminos = sigue
        if d<2:
            continue
        for y,p in sorted(caminos):
            if y%4!=3 or y>=x or dz%3**p:
                continue
            dy = (dz//3**p)<<d
            if dy>=dx or dy%36:
                continue
            datos.setdefault(y%9,(y,dy,d,p))
    assert len(datos)==9 and max(t[2] for t in datos.values())==j+q
    for f,(y,dy,d,p) in datos.items():
        assert 0<y<x and 0<dy<dx and y%9==f and dy%36==0
        assert dy%(1<<d)==0 and y%4==3
        for h in (0,1,2,100000003):
            assert correr(d,y+h*dy)==(z+dz*h,p)
            assert correr(j,x+h*dx)==(z+dz*h,j)
    return datos


def generar(carpeta,padres,destino):
    datos = [int(l.split()[0]) for l in padres.read_text().splitlines()]
    assert len(set(datos))==len(datos)==6800 and all(r%4==3 for r in datos)
    clases = Counter(r%9 for r in datos)
    assert clases=={k:1360 for k in (0,1,3,6,7)}
    grupo = {r%9:r for r in datos if r%65536==65535}
    assert sorted(grupo.values())==PADRES
    print('Padres por clase y módulo 4 igual a 3',sorted(clases.items()))
    print('Huella de la lista',sha256(padres.read_bytes()).hexdigest())
    series = []
    for j in range(6):
        a = cargar(carpeta/f'directa{j}')
        b = cargar(carpeta/f'firma{j}')
        assert a==b and all(t[0]==j for t in a)
        if j>1:
            assert [t[1:] for t in a]==[t[1:] for t in series[1]]
        series.append(a)
    assert len(series[0])==9 and len(series[1])==19
    entradas = []
    vistos = []
    filas = []
    for j,r,q,b,x0 in series[0]+series[1]:
        assert x0%9==r and x0<3**b
        p = grupo[r]
        m = 3**(b-2)
        t = (x0-p)//9*pow(65536,-1,m)%m
        x = p+PASO*t
        dx = PASO*m
        assert x%3**b==x0 and dx==65536*3**b
        assert all(j1!=j or p1!=p or (t1-t)%min(m,m1) for j1,p1,t1,m1 in vistos)
        vistos.append((j,p,t,m))
        entradas.append([j,r,q,p,b,x0,b-2,t,x,dx])
        w = testigos(x,dx,j,q)
        for f in range(9):
            y,dy,d,u = w[f]
            filas.append([j,p,b-2,t,f or 9,y,dy,d,u])
    with (destino/'CodexBColumnas9.csv').open('x',newline='') as f:
        tabla = writer(f,lineterminator='\n')
        tabla.writerow('j residuo q padre tritos_x resto_x tritos_t resto_t x0 paso_x'.split())
        tabla.writerows(entradas)
    with (destino/'CodexBTestigos9.csv').open('x',newline='') as f:
        tabla = writer(f,lineterminator='\n')
        tabla.writerow('j padre tritos_t resto_t rama y0 paso_y d impares'.split())
        tabla.writerows(filas)
    assert len(filas)==252
    for seq in sorted(set((j,p,q,b) for j,_,q,p,_,_,b,*_ in entradas)):
        j,p,q,b = seq
        print('J, padre, sobrecoste, tritos y restos de t',j,p,q,b,
              sorted(t for j1,_,_,p1,_,_,_,t,*_ in entradas if (j,p)==(j1,p1)))


if __name__ == '__main__':
    op = ArgumentParser(description=__doc__)
    op.add_argument('datos',type=Path)
    op.add_argument('padres',type=Path)
    op.add_argument('salida',type=Path)
    if not __debug__:
        op.error('Se requieren comprobaciones.')
    a = op.parse_args()
    tabla_diez()
    cotas()
    generar(a.datos,a.padres,a.salida)
