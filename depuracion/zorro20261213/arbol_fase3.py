"""Decisiones de Fase 3 en el árbol de paridades con subárboles idénticos compartidos."""
from datetime import date
import json

if __package__:
    from . import margenes_fase3 as margenes
else:
    import margenes_fase3 as margenes


# Posiciones de las fechas de visita dentro de cada hoja. El teorema
# presupuestos identifica la primera fecha de cinco y quince pasos.
ESCALA = {
    'abc_escala_cuatro': (4,5),
    'abc_escala_cinco': (5,6),
    'abc_escala_quince': (4,6),
}
# En el segundo árbol se detiene cada rama en la primera visita de cuatro.
FIRMAS = {
    'abc_quinto_4070': (4,5),
    'abc_quinto_4232': (5,6),
    'abc_quinto_total': (4,6),
}
MARGENES = margenes.MARGENES
ARBOLES = ESCALA | FIRMAS | MARGENES
COLUMNAS = ('fecha','indice','nodo','nivel','par','impar','sufijos','uno','cuatro','cinco')
ESQUEMA = """
CREATE TABLE fase3arbol (
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL,
    nodo INTEGER NOT NULL,
    nivel INTEGER NOT NULL CHECK(nivel BETWEEN 21 AND indice-4),
    par INTEGER NOT NULL CHECK(par>=0 AND par<nodo),
    impar INTEGER NOT NULL CHECK(impar>=0 AND impar<nodo),
    sufijos INTEGER NOT NULL CHECK(sufijos>=0),
    uno INTEGER NOT NULL,
    cuatro INTEGER NOT NULL,
    cinco INTEGER NOT NULL,
    PRIMARY KEY(fecha,indice,nodo),
    CHECK((par+impar>0 AND sufijos=0 AND uno=0 AND cuatro=0 AND cinco=0)
          OR (par=0 AND impar=0 AND sufijos>0 AND uno=nivel AND
              cuatro BETWEEN cinco AND indice-41 AND cuatro<=uno AND cinco>=22))
) STRICT;
"""


CAMPOS_FIRMA = COLUMNAS[:7]+('cuatro','parcial','cinco')
ESQUEMA += """
CREATE TABLE fase3firmas (
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL,
    nodo INTEGER NOT NULL,
    nivel INTEGER NOT NULL CHECK(nivel BETWEEN 21 AND indice-41),
    par INTEGER NOT NULL CHECK(par>=0 AND par<nodo),
    impar INTEGER NOT NULL CHECK(impar>=0 AND impar<nodo),
    sufijos INTEGER NOT NULL CHECK(sufijos>=0),
    cuatro INTEGER NOT NULL,
    parcial INTEGER NOT NULL,
    cinco INTEGER NOT NULL,
    PRIMARY KEY(fecha,indice,nodo),
    CHECK((par+impar>0 AND sufijos=0 AND cuatro=0 AND parcial=0 AND cinco=0)
          OR (par=0 AND impar=0 AND sufijos>0 AND cuatro=nivel
              AND parcial BETWEEN cinco AND cuatro AND cinco>=22))
) STRICT;
"""


def recorrer(nodos,margenes=False):
    # La raíz tiene el número mayor. Cada arista fija una paridad
    # izquierda adicional. Dos aristas al mismo hijo cuentan por separado.
    n = len(nodos)
    if not n or nodos[-1][0]!=21:
        raise ValueError('Falta la raíz en la fecha 21')
    multiplicidad = [0]*(n+1)
    multiplicidad[n] = 1
    for k in range(n,0,-1):
        i,a,b,s,u,v,w = nodos[k-1]
        if not multiplicidad[k]:
            raise ValueError('Nodo sin camino desde la raíz')
        if not s:
            if not a+b or u or v or w:
                raise ValueError('Interior sin hijos o con fechas terminales')
            for t in (a,b):
                if t:
                    if not 0<t<k or nodos[t-1][0]!=i+1:
                        raise ValueError('Arista inválida')
                    multiplicidad[t] += multiplicidad[k]
        elif margenes:
            if a or b or s<1 or u!=i or not 0<w<=v<=10001:
                raise ValueError('Hoja de márgenes incoherente')
        elif a or b or not 0<s or not 21<w<=v<=u==i:
            raise ValueError('Hoja incoherente')
    return multiplicidad


def hojas(nodos,margenes=False):
    multiplicidad = recorrer(nodos,margenes)
    vistos = set()

    def descender(k,r,x,A):
        if k in vistos:
            return
        vistos.add(k)
        i,a,b,s,*_ = nodos[k-1]
        if s:
            yield r,multiplicidad[k]*s,nodos[k-1]
            return
        for bit,t in enumerate((a,b)):
            if t:
                cifra = x%2 ^ bit
                y = x+cifra*A
                yield from descender(t,r+(cifra<<i),(3**bit*y+bit)//2,A*3**bit)

    yield from descender(len(nodos),1989627,4537745,3**14)


def precision(nodos,h,campo):
    # Un nodo mixto en nivel i necesita al menos i+1 cifras.
    intervalos = [(0,0)]
    bits = [0]*(h+1)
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
        for plazo in range(l,r):
            bits[plazo] = max(bits[plazo],i+1)
    return bits,intervalos[-1][1]


def incorporar(fecha,h,nodos,resumenes,movimientos,firmas=False):
    grupos = list(hojas(nodos))
    total = sum(k for _,k,_ in grupos)
    if total>=1<<63 or any(f[4]>h-4 or f[5]>h-41 or f[3]>1<<(h-f[0]) for _,_,f in grupos):
        raise ValueError('Cantidad o plazo fuera de rango')
    cortes = {26,28,66,85,112,164,h-42,h-41,h-5,h-4}
    limite = h-4
    if firmas:
        limite = max(f[4] for _,_,f in grupos)
        if limite>h-41:
            raise ValueError('Visita de cuatro fuera del plazo garantizado')
        cortes = {26,27,28,44,45,64,66,71,72,73,76,85,90,91,92,93,110,111,112,155,156,174,175}
    bits = {}
    for campo in (4,5,6):
        bits[campo],fin = precision(nodos,h,campo)
        cortes.update((fin-1,fin))
    for serie,(f,c) in (FIRMAS if firmas else ESCALA).items():
        plazos = cortes
        if serie=='abc_escala_cuatro':
            plazos = cortes | {84,88,102,103,168,169,172,186,187}
        for plazo in sorted(k for k in plazos if k<=limite):
            formula = copa = 0
            cambios = {}
            for r,n,fila in grupos:
                x,y = fila[f]<=plazo,fila[c]<=plazo
                formula += n*x
                copa += n*y
                if plazo>26:
                    par = ((fila[f]<=26)+2*(fila[c]<=26),x+2*y)
                    dato = cambios.setdefault(par,[0,str(r)])
                    dato[0] += n
            # La regla corta está incluida en la larga.
            resumenes.append((serie,fecha,h,plazo,h,total,formula,copa,formula,
                              bits[f][plazo],bits[c][plazo],bits[c][plazo]))
            for par,dato in sorted(cambios.items()):
                movimientos.append((serie,fecha,h,26,plazo,*par,*dato))


def preparar(archivo,config,resumenes,movimientos,firmas=False):
    filas = []
    for nombre in config.get('firmas' if firmas else 'arbol',[]):
        with (archivo.parent/nombre).open(encoding='utf-8') as datos:
            for linea in datos:
                grupo = json.loads(linea)
                fecha,h,nodos = grupo['fecha'],grupo['indice'],grupo['nodos']
                if (date.fromisoformat(fecha).isoformat()!=fecha or type(h) is not int
                        or not (80 if firmas else 165)<=h<=256 or any(len(f)!=7 or
                        any(type(x) is not int or x<0 for x in f) for f in nodos)):
                    raise ValueError('Árbol de primera fusión inválido')
                incorporar(fecha,h,nodos,resumenes,movimientos,firmas)
                if firmas:
                    margenes.incorporar(fecha,h,nodos,resumenes,movimientos,hojas)
                filas.extend((fecha,h,k,*fila) for k,fila in enumerate(nodos,1))
    return (CAMPOS_FIRMA if firmas else COLUMNAS),filas


def buscar(nodos,r):
    # Se solicita el resto terminal de la rama, con tantas cifras como su nivel.
    if r%(1<<21)!=1989627:
        return
    k,x = len(nodos),r
    for _ in range(21):
        x = x//2 if x%2==0 else (3*x+1)//2
    while k:
        fila = nodos[k-1]
        if fila[3]:
            if r<1<<fila[0]:
                yield r,fila[3],fila
            return
        k = fila[1+x%2]
        x = x//2 if x%2==0 else (3*x+1)//2


def leer(db,fecha,h,firmas=False):
    if firmas:
        return db.execute("""SELECT nivel,par,impar,sufijos,cuatro,parcial,cinco FROM fase3firmas
                             WHERE fecha=? AND indice=? ORDER BY nodo""",(fecha,h)).fetchall()
    return db.execute("""SELECT nivel,par,impar,sufijos,uno,cuatro,cinco FROM fase3arbol
                         WHERE fecha=? AND indice=? ORDER BY nodo""",(fecha,h)).fetchall()
