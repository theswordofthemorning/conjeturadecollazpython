"""Umbral para el tamaño de la visitante en la primera fecha de J=4 o J=5."""
from functools import lru_cache

MARGENES = {'abc_tamano_cuatro':(5,6),'abc_tamano_cinco':(5,6)}
CORTES = (7500,8000,8250,8500,8552,8553,8600,8669,8670,8750,8787,8788,8805,
          8806,8907,8908,8926,8927,8965,9000,9500,9621,9622,9900,10000)


@lru_cache(None)
def ganancias(t):
    # Máximo de 3^a/2^j por presupuesto. Sólo se leen cinco cifras ternarias.
    capa = [(t,0)]
    mejor = 1,1
    lista = []
    for j in range(1,6):
        capa = [(2*x,a) for x,a in capa]+[((2*x-1)//3,a+1) for x,a in capa if x%3==2]
        numerador = 3**max(a for x,a in capa)
        if numerador*mejor[1]>mejor[0]<<j:
            mejor = numerador,1<<j
        if j in (1,4,5):
            lista.append(mejor)
    return lista


def corte(i,p,g,r):
    # El cociente entre los coeficientes es una condición necesaria.
    # El coste sobre r controla a la vez el término constante.
    d,w = g
    valor,base = 10000*3**p*w,d<<i
    if valor>=10000*base:
        return 10001
    minimo = r if i<=72 else 6000000000000000000
    k = valor//base+1
    if valor%base==0 or valor*3*minimo>=k*base*(3*minimo-i):
        raise ValueError(('Sin separación entera',i,p,g,k))
    return k


def proyectar(datos,serie):
    # Reutilizar la población de fase3firmas. La fecha de cinco puede
    # preceder a la hoja. Al alcanzarla, su umbral ya queda determinado.
    cuatro = serie=='abc_tamano_cuatro'
    nodos = {}

    @lru_cache(None)
    def desde(k,t,p,fecha,f,c,resto,x):
        i,a,b,n,u,_,v = datos[k-1]
        if not fecha and i>21:
            g = ganancias(t)
            d,w = g[1 if cuatro else 2]
            if 3**p*w<d<<i:
                fecha = i
                f = corte(i,p,g[0 if cuatro else 1],resto)
                c = corte(i,p,(d,w),resto)
        if n:
            if fecha!=(u if cuatro else v) or not 0<c<=min(8965,f):
                raise ValueError(('Fecha o margen incompatible',i,t,p,fecha,u,v,f,c))
            fila = (i,0,0,n,i,f,c)
        else:
            ramas = []
            for bit,nodo in enumerate((a,b)):
                r = (3**bit*t+bit)*122%243
                R = X = 0
                if not fecha and i<72:
                    cifra = bit^(x%2)
                    R = resto+(cifra<<i)
                    X = (3**bit*(x+cifra*3**p)+bit)//2
                ramas.append(desde(nodo,r,p+bit,fecha,f,c,R,X) if nodo else 0)
            fila = (i,*ramas,0,0,0,0)
        return nodos.setdefault(fila,len(nodos)+1)

    raiz = desde(len(datos),4537745%243,14,0,0,0,1989627,4537745)
    desde.cache_clear()
    if raiz!=len(nodos):
        raise ValueError('Falta la raíz de márgenes')
    return list(nodos)


def precision(nodos,campo):
    intervalos = [(0,0)]
    bits = dict.fromkeys(CORTES,0)
    for fila in nodos:
        i,a,b,s = fila[:4]
        if s:
            l = r = fila[campo]
        elif a and b:
            l = min(intervalos[a][0],intervalos[b][0])
            r = max(intervalos[a][1],intervalos[b][1])
        else:
            l,r = intervalos[a+b]
        intervalos.append((l,r))
        for corte in CORTES:
            if l<=corte<r:
                bits[corte] = max(bits[corte],i+1)
    return bits


def incorporar(fecha,h,datos,resumenes,movimientos,hojas):
    for serie in MARGENES:
        nodos = proyectar(datos,serie)
        grupos = list(hojas(nodos,margenes=True))
        total = sum(n for _,n,_ in grupos)
        pf,pc = precision(nodos,5),precision(nodos,6)
        inicial = CORTES[0]
        for k in CORTES:
            formula = copa = 0
            cambios = {}
            for r,n,fila in grupos:
                f,c = fila[5:]
                formula += n*(f<=k)
                copa += n*(c<=k)
                if k>inicial:
                    par = (f<=inicial)+2*(c<=inicial),(f<=k)+2*(c<=k)
                    cambios.setdefault(par,[0,str(r)])[0] += n
            resumenes.append((serie,fecha,h,k,h,total,formula,copa,formula,pf[k],pc[k],pc[k]))
            for par,dato in sorted(cambios.items()):
                movimientos.append((serie,fecha,h,inicial,k,*par,*dato))
