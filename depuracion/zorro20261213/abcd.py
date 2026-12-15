"""Bandas aritméticas, particiones emparejadas y tabla A/B/C/D de Fase 3."""
import base64
from collections import defaultdict
from datetime import date
import hashlib
import json
import zlib


BANDAS = {
    'abc_tritonas': (1, 2),
    'abc_empates': (4, 8),
    'abc_firmas': (4, 2),
    'abc_herencia': (12, 12),
}
BLOQUE = ('fecha', 'indice', 'plazo', 'primero', 'total', 'codigos')
LONGITUDES = frozenset(('abc_cola_itinerario', 'abc_fase_itinerario', 'abc_pasos_itinerario',
                         'abc_enlace_constante', 'abc_margen_constante',
                         'abc_sitios_continuacion', 'abc_margen_continuacion'))
MOVIMIENTO = ('serie', 'fecha', 'indice', 'inicial', 'plazo', 'antes', 'despues',
              'cantidad', 'primero')
ESQUEMA = """
CREATE TABLE fase3longitudes (
    serie TEXT NOT NULL,
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL,
    plazo INTEGER NOT NULL,
    primero INTEGER NOT NULL CHECK(primero>=0),
    total INTEGER NOT NULL CHECK(total BETWEEN 1 AND 3968),
    codigos TEXT NOT NULL CHECK(length(codigos)=total AND codigos NOT GLOB '*[^0-3]*'),
    PRIMARY KEY(serie,fecha,indice,plazo,primero),
    FOREIGN KEY(serie,fecha,indice,plazo) REFERENCES fase3variaciones(serie,fecha,indice,plazo)
) STRICT;
CREATE TABLE fase3bandas (
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL,
    plazo INTEGER NOT NULL,
    primero INTEGER NOT NULL CHECK(primero%12=8),
    total INTEGER NOT NULL CHECK(total BETWEEN 1 AND 3968),
    codigos TEXT NOT NULL CHECK(length(codigos)=total),
    PRIMARY KEY(fecha,indice,plazo,primero)
) STRICT;
CREATE TABLE fase3movimientos (
    serie TEXT NOT NULL,
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL,
    inicial INTEGER NOT NULL,
    plazo INTEGER NOT NULL CHECK(plazo>inicial),
    antes INTEGER NOT NULL CHECK(antes BETWEEN 0 AND 3),
    despues INTEGER NOT NULL CHECK(despues BETWEEN 0 AND 3),
    cantidad INTEGER NOT NULL CHECK(cantidad>0),
    primero TEXT NOT NULL,
    PRIMARY KEY(serie,fecha,indice,inicial,plazo,antes,despues),
    FOREIGN KEY(serie,fecha,indice,inicial) REFERENCES fase3variaciones(serie,fecha,indice,plazo),
    FOREIGN KEY(serie,fecha,indice,plazo) REFERENCES fase3variaciones(serie,fecha,indice,plazo)
) STRICT;
CREATE VIEW fase3abcd AS
    SELECT a.serie, a.fecha, a.indice, a.plazo AS inicial, b.plazo, a.total,
           a.formula AS A, b.formula AS B, a.total-a.huecos AS C, b.total-b.huecos AS D,
           a.huecos AS quedan_inicial, b.huecos AS quedan_final,
           b.ganancia-a.ganancia AS cambio,
           1.0*(a.total-a.huecos)/a.total AS cobertura_inicial,
           1.0*(b.total-b.huecos)/b.total AS cobertura_final
    FROM fase3variaciones a JOIN fase3variaciones b USING(serie,fecha,indice)
    WHERE a.serie GLOB 'abc_*' AND b.plazo>a.plazo AND a.plazo=(
        SELECT min(t.plazo) FROM fase3variaciones t
        WHERE (t.serie,t.fecha,t.indice)=(a.serie,a.fecha,a.indice));
"""


def precision_banda(codigos, mascara):
    # v₂(12)=2. Con d>2 cifras bajas, índices iguales módulo 2^(d-2)
    # son exactamente las parejas de sitios con el mismo resto.
    valores = codigos.translate(bytes(int(bool(i & mascara)) for i in range(256)))
    if valores.count(valores[0]) == len(valores):
        return 0
    d = 3
    while True:
        salto = 1 << (d-2)
        if valores[:-salto] == valores[salto:]:
            return d
        d += 1


def transiciones(clave, puntos):
    inicial = min(puntos)
    sitios, antes = puntos[inicial]
    if len(puntos) < 2:
        raise ValueError('Falta una segunda condición para A/B/C/D')
    for plazo in sorted(puntos)[1:]:
        mismos, despues = puntos[plazo]
        if mismos != sitios:
            raise ValueError(f'Cambia la población en {clave} al mover el reloj')
        # Un byte por pareja de decisiones. No hay acarreos entre octetos.
        parejas = (int.from_bytes(antes, 'little') |
                   (int.from_bytes(despues, 'little') << 2)).to_bytes(len(sitios), 'little')
        for i in range(16):
            n = parejas.count(i)
            if n:
                yield clave+(inicial, plazo, i % 4, i//4, n, str(sitios[parejas.index(i)]))


def leer_banda(fila, resumenes, bloques, grupos):
    h, fecha = fila['indice'], fila['fecha']
    if type(h) is not int or not 3 <= h <= 44 or date.fromisoformat(fecha).isoformat() != fecha:
        raise ValueError('Banda o fecha inválida')
    base = 1 << h
    xs = range(base+(8-base) % 12, 2*base, 12)
    datos = zlib.decompress(base64.b64decode(fila['datos'], validate=True))
    if (fila['primero'] != xs[0] or fila['total'] != len(xs) or len(datos) != 3*len(xs)
            or hashlib.sha256(datos).hexdigest() != fila['sha256'] or max(datos) >= 32):
        raise ValueError('La banda está incompleta o alterada')
    for i, extra in enumerate((0, 1, 4)):
        k = h+extra
        mascara = datos[i::3]
        texto = mascara.translate(bytes((v+65) % 256 for v in range(256))).decode('ascii')
        for j in range(0, len(xs), 3968):
            tramo = texto[j:j+3968]
            bloques.append((fecha, h, k, xs[j], len(tramo), tramo))
        # La firma se prolonga. Si hay firma en el corte efectivo la hay
        # también en K. Aquí no hubo firma en ningún K recortado.
        if any(mascara.count(v) for v in range(16, 32) if v & 4):
            raise ValueError('Se requiere medir la firma también en la fecha recortada')
        for serie, (filtro, extra) in BANDAS.items():
            clave = (serie, fecha, h)
            if serie == 'abc_herencia':
                previo = datos[::3].translate(bytes(2*bool(v & extra) for v in range(256)))
                actual = mascara.translate(bytes(int(bool(v & filtro)) for v in range(256)))
                codigos = (int.from_bytes(previo, 'little') |
                           int.from_bytes(actual, 'little')).to_bytes(len(xs), 'little')
            else:
                codigos = mascara.translate(bytes(bool(v & filtro)+2*bool(v & extra)
                                                 for v in range(256)))
            grupos[clave][k] = xs, codigos
            f, c, a = (codigos.count(v) for v in (1, 2, 3))
            cifras = tuple(precision_banda(codigos, m) for m in (1, 2, 3))
            resumenes.append(clave+(k, h+1, len(xs), f+a, c+a, a)+cifras)


def leer_longitudes(fila, resumenes, bloques, grupos):
    serie, fecha = fila['serie'], fila['fecha']
    if serie not in LONGITUDES or date.fromisoformat(fecha).isoformat() != fecha:
        raise ValueError('Serie de longitudes o fecha inválida')
    h, k, a, n = (fila[n] for n in ('indice', 'plazo', 'primero', 'total'))
    if any(type(x) is not int or x < 0 for x in (h, k, a, n)):
        raise ValueError('Se requieren índices y longitudes naturales')
    clave = (serie, fecha, h)
    datos = zlib.decompress(base64.b64decode(fila['datos'], validate=True))
    if (not n or len(datos) != n or max(datos) > 3 or k in grupos[clave]
            or hashlib.sha256(datos).hexdigest() != fila['sha256']):
        raise ValueError('Longitudes incompletas, duplicadas o alteradas')
    grupos[clave][k] = range(a, a+n), datos
    for j in range(0, n, 3968):
        texto = bytes(v+48 for v in datos[j:j+3968]).decode('ascii')
        bloques.append(clave+(k, a+j, len(texto), texto))
    # En un intervalo de paso uno, ser constante sobre cada resto de
    # d bits equivale a coincidir siempre que se avance 2^d posiciones.
    bits = (a+n-1).bit_length()
    cifras = []
    for m in (1, 2, 3):
        v = datos.translate(bytes(int(bool(i & m)) for i in range(256)))
        cifras.append(next(d for d in range(bits+1) if v[:-(1 << d)] == v[1 << d:]))
    f, c, ambas = (datos.count(i) for i in (1, 2, 3))
    resumenes.append(clave+(k, bits, n, f+ambas, c+ambas, ambas, *cifras))


def preparar(archivo, config, resumenes, detalles):
    grupos = defaultdict(dict)
    bloques, movimientos, intervalos = [], [], []
    for nombre in config.get('longitudes', []):
        with (archivo.parent/nombre).open(encoding='utf-8') as datos:
            for linea in datos:
                leer_longitudes(json.loads(linea), resumenes, intervalos, grupos)
    for nombre in config.get('bandas', []):
        with (archivo.parent/nombre).open(encoding='utf-8') as datos:
            for linea in datos:
                leer_banda(json.loads(linea), resumenes, bloques, grupos)
    for serie, fecha, indice, plazo, x, f, c in detalles:
        if serie.startswith('abc_'):
            sitios, codigos = grupos[serie, fecha, indice].setdefault(plazo, ([], bytearray()))
            sitios.append(int(x))
            codigos.append(f+2*c)
    for clave, puntos in grupos.items():
        movimientos.extend(transiciones(clave, puntos))
    return {'fase3bandas': (BLOQUE, bloques), 'fase3movimientos': (MOVIMIENTO, movimientos),
            'fase3longitudes': (('serie',)+BLOQUE, intervalos)}

PREFIJOS = {
    'abc_uno_cuatro': ('uno', 'cuatro'),
    'abc_cinco': ('cuatro', 'cinco'),
    'abc_cinco_forma': ('cuatro', 'forma'),
    'abc_cinco_doce': ('cinco', 'doce'),
}
CIFRAS = {'abc_quinto_cifras': ('cinco','aviso')}
CORTES_CIFRAS = (22,23,24,25,26,27,28,41,42,44,45,46,47,52,53,63,64,65,66)
CORTES = (26, 27, 28, 33, 35, 44, 45, 46, 47, 52, 63, 64, 65, 66)
PROYECCION = ('fecha', 'indice', 'resto', 'cantidad', 'uno', 'cuatro', 'cinco', 'doce', 'forma')
ESQUEMA += """
CREATE TABLE fase3prefijos (
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL CHECK(indice>=66),
    resto TEXT NOT NULL,
    cantidad INTEGER NOT NULL CHECK(cantidad>0),
    uno INTEGER NOT NULL CHECK(uno BETWEEN 1 AND 67),
    cuatro INTEGER NOT NULL CHECK(cuatro BETWEEN 1 AND uno),
    cinco INTEGER NOT NULL CHECK(cinco BETWEEN 1 AND cuatro),
    doce INTEGER NOT NULL CHECK(doce BETWEEN 1 AND cinco),
    forma INTEGER NOT NULL CHECK(forma BETWEEN cinco AND 67),
    aviso INTEGER NOT NULL CHECK(aviso BETWEEN 22 AND cinco),
    PRIMARY KEY(fecha,indice,resto)
) STRICT;
"""


def aviso_tres(r,cuatro):
    # La altura se contrasta en el prefijo fijo de 66 cifras.
    # El control independiente comprueba que no depende del levantamiento.
    x = r
    for i in range(1,cuatro):
        x = x//2 if x%2==0 else (3*x+1)//2
        if i>21 and x%27==20 and 500*x<=1013*r:
            return i
    return cuatro


def proyectados(archivo, config, resumenes, movimientos, precision):
    familias = defaultdict(dict)
    filas = []
    for nombre in config.get('prefijos', []):
        with (archivo.parent/nombre).open(encoding='utf-8') as datos:
            for linea in datos:
                f = json.loads(linea)
                fecha, h, r = f['fecha'], f['indice'], int(f['resto'])
                sitios = familias[fecha,h]
                if (set(f) != set(PROYECCION) or date.fromisoformat(fecha).isoformat() != fecha
                        or str(r) != f['resto'] or not 0 < r < 1 << 66 or r in sitios
                        or type(h) is not int or h < 66 or type(f['cantidad']) is not int
                        or not 0 < f['cantidad'] <= 1 << (h-66)
                        or any(type(f[k]) is not int for k in PROYECCION[4:])):
                    raise ValueError('Proyección de prefijos incorrecta')
                sitios[r] = f
                f['aviso'] = aviso_tres(r,f['cuatro'])
                filas.append(tuple(f[k] for k in PROYECCION)+(f['aviso'],))
    for (fecha,h), sitios in familias.items():
        ponderar(fecha,h,sitios,PREFIJOS,CORTES,66,precision,resumenes,movimientos)
        ponderar(fecha,h,sitios,CIFRAS,CORTES_CIFRAS,66,precision,resumenes,movimientos)
    return PROYECCION+('aviso',), filas


def ponderar(fecha,h,sitios,reglas,cortes,bits,precision,resumenes,movimientos):
    orden = sorted(sitios)
    total = sum(f['cantidad'] for f in sitios.values())
    for serie,(formula,copa) in reglas.items():
        clave = (serie,fecha,h)
        for plazo in cortes:
            clases = {}
            cambios = defaultdict(int)
            testigos = {}
            u = v = a = 0
            for r in orden:
                f = sitios[r]
                n = f['cantidad']
                x, y = f[formula] <= plazo, f[copa] <= plazo
                clases[r] = (x,y)
                u += n*x
                v += n*y
                a += n*(x and y)
                if plazo != cortes[0]:
                    i,j = inicial[r]
                    par = (i+2*j, x+2*y)
                    cambios[par] += n
                    testigos.setdefault(par, str(r))
            if plazo == cortes[0]:
                inicial = clases
            cifras = tuple(precision(clases,bits,evento) for evento in
                            (lambda x,y: x, lambda x,y: y, lambda x,y: x or y))
            resumenes.append(clave+(plazo,bits,total,u,v,a)+cifras)
            for par,n in sorted(cambios.items()):
                movimientos.append(clave+(cortes[0],plazo)+par+(n,testigos[par]))

RAMAS = {
    'abc_plazos_tres': ('uno','tres'),
    'abc_plazos_cuatro': ('uno','cuatro'),
    'abc_plazos_cinco': ('cuatro','cinco'),
    'abc_plazos_doce': ('cinco','doce'),
    'abc_demora_cuatro': ('demora','cuatro'),
    'abc_fisica_tres': ('f1','f3'),
    'abc_fisica_cuatro': ('cuatro','f4'),
    'abc_fisica_quince': ('f5','f15'),
    'abc_marca_final': ('marca','uno'),
}
ELEVACIONES = {
    'abc_elevacion': ('par','modulo'),
    'abc_salto': ('modulo','salto'),
    'abc_umbral': ('salto','exacto'),
}
PONDERADAS = PREFIJOS | RAMAS | ELEVACIONES | CIFRAS


def tabla_ponderada(serie):
    if serie in ELEVACIONES:
        return 'fase3elevaciones'
    return 'fase3ramas' if serie in RAMAS else 'fase3prefijos'



FISICAS = ('f1','f3','f4','f5','f15')
RAMA = ('fecha','indice','resto','cantidad','uno','tres','cuatro','cinco','doce','marca')
ESQUEMA += """
CREATE TABLE fase3elevaciones (
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL,
    resto TEXT NOT NULL,
    par INTEGER NOT NULL CHECK(par BETWEEN 0 AND 2),
    modulo INTEGER NOT NULL CHECK(modulo BETWEEN 0 AND par),
    salto INTEGER NOT NULL CHECK(salto BETWEEN 0 AND modulo),
    exacto INTEGER NOT NULL CHECK(exacto BETWEEN 0 AND salto),
    cantidad INTEGER GENERATED ALWAYS AS (1) VIRTUAL,
    PRIMARY KEY(fecha,indice,resto)
) STRICT;
CREATE TABLE fase3ramas (
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL,
    resto TEXT NOT NULL,
    cantidad INTEGER NOT NULL CHECK(cantidad>0),
    uno INTEGER NOT NULL CHECK(uno BETWEEN 1 AND marca),
    tres INTEGER NOT NULL CHECK(tres BETWEEN 1 AND uno),
    cuatro INTEGER NOT NULL CHECK(cuatro BETWEEN 1 AND tres),
    cinco INTEGER NOT NULL CHECK(cinco BETWEEN 1 AND cuatro),
    doce INTEGER NOT NULL CHECK(doce BETWEEN 1 AND cinco),
    marca INTEGER NOT NULL CHECK(marca=indice-4),
    f1 INTEGER NOT NULL CHECK(f1 BETWEEN 1 AND uno),
    f3 INTEGER NOT NULL CHECK(f3 BETWEEN 1 AND f1),
    f4 INTEGER NOT NULL CHECK(f4 BETWEEN 1 AND f3),
    f5 INTEGER NOT NULL CHECK(f5 BETWEEN 1 AND f4),
    f15 INTEGER NOT NULL CHECK(f15 BETWEEN 1 AND f5),
    demora INTEGER GENERATED ALWAYS AS (indice-41) VIRTUAL,
    PRIMARY KEY(fecha,indice,resto)
) STRICT;
"""


def precision_ramas(clases,bits,evento):
    positivas,negativas = [],[]
    for r,dato in clases.items():
        (positivas if evento(*dato) else negativas).append(r)
    if not positivas or not negativas:
        return 0
    if len(positivas) > len(negativas):
        positivas,negativas = negativas,positivas
    bajo,alto = 0,bits
    while alto > bajo+1:
        d = (bajo+alto)//2
        mascara = (1<<d)-1
        vistos = {r & mascara for r in positivas}
        if any((r & mascara) in vistos for r in negativas):
            bajo = d
        else:
            alto = d
    return alto


def ramas(archivo,config,resumenes,movimientos):
    familias = defaultdict(dict)
    filas = []
    fisicas = {}
    for nombre in config.get('fisicas', []):
        with (archivo.parent/nombre).open(encoding='utf-8') as datos:
            for linea in datos:
                grupo = json.loads(linea)
                fechas = grupo['fisicas']
                if (len(fechas)!=len(FISICAS) or any(type(i) is not int for i in fechas)
                        or fechas!=sorted(fechas,reverse=True) or not grupo['restos']):
                    raise ValueError('Grupo de visitas físicas inválido')
                for t in grupo['restos']:
                    clave = grupo['fecha'],grupo['indice'],t
                    if clave in fisicas:
                        raise ValueError('Prefijo físico repetido')
                    fisicas[clave] = tuple(fechas)
    for nombre in config.get('ramas', []):
        with (archivo.parent/nombre).open(encoding='utf-8') as datos:
            for linea in datos:
                f = json.loads(linea)
                fecha,h,r,d = f['fecha'],f['indice'],int(f['resto']),f['uno']
                sitios = familias[fecha,h]
                if (set(f) != set(RAMA) or date.fromisoformat(fecha).isoformat() != fecha
                        or type(h) is not int or not 69 <= h <= 256
                        or any(type(f[k]) is not int for k in RAMA[3:])
                        or not 1 <= f["cuatro"] <= h-41 or not 1 <= d <= h-4 or not 0 < r < 1<<d
                        or str(r) != f['resto'] or r in sitios
                        or not 0 < f['cantidad'] <= 1<<(h-d)):
                    raise ValueError('Rama o número de continuaciones inválido')
                fechas = fisicas.pop((fecha,h,f['resto']),None)
                if fechas is None or not 1<=fechas[-1]<=fechas[0]<=d:
                    raise ValueError('Faltan fechas físicas válidas para la rama')
                sitios[r] = dict(f,demora=h-41,**dict(zip(FISICAS,fechas)))
                filas.append(tuple(f[k] for k in RAMA)+fechas)
    if fisicas:
        raise ValueError('Hay visitas físicas sin rama correspondiente')
    for (fecha,h), sitios in familias.items():
        # Los prefijos con las mismas cifras bajas forman un intervalo.
        # Al ordenar las cadenas, un prefijo propio precede a sus hijos.
        palabras = sorted(format(r, f"0{f['uno']}b")[::-1] for r,f in sitios.items())
        if any(b.startswith(a) for a,b in zip(palabras,palabras[1:])):
            raise ValueError('Dos ramas terminales se solapan')
        cortes = {26, 27, 28, 66, 84, 85, 92, 93, 102, 103, h-61, h-60, h-42, h-41, h-5, h-4}
        for campo in ('uno','tres','cuatro','cinco','doce'):
            fin = max(f[campo] for f in sitios.values())
            cortes.update((fin-1,fin))
        plazos = sorted(k for k in cortes if 26 <= k <= h-4)
        ponderar(fecha,h,sitios,RAMAS,plazos,h,precision_ramas,resumenes,movimientos)
    return RAMA+FISICAS,filas

def elevaciones(archivo,config,resumenes,movimientos,ramas):
    campos = ('fecha','indice','resto','par','modulo','salto','exacto')
    terminales = {(f,h,int(r)) for f,h,r,n,i,*_ in ramas if i==h-4 and n==1}
    filas = []
    for nombre in config.get('elevaciones', []):
        with (archivo.parent/nombre).open(encoding='utf-8') as datos:
            for linea in datos:
                grupo = json.loads(linea)
                fecha,h = grupo['fecha'],grupo['indice']
                sitios = {}
                for resto,*valores in grupo['clases']:
                    x = int(resto)
                    clave = fecha,h,x%(1<<(h-4))
                    if (str(x)!=resto or not 0<x<1<<h or clave not in terminales
                            or len(valores)!=4 or any(type(v) is not int for v in valores)
                            or not 2>=valores[0]>=valores[1]>=valores[2]>=valores[3]>=0):
                        raise ValueError('Elevación de una clase terminal inválida')
                    terminales.remove(clave)
                    sitios[x] = dict(zip(campos[3:],valores),cantidad=1)
                    filas.append((fecha,h,resto,*valores))
                if not sitios or any(f==fecha and j==h for f,j,_ in terminales):
                    raise ValueError('Faltan las clases de la elevación')
                ponderar(fecha,h,sitios,ELEVACIONES,(0,1,2),h,precision_ramas,resumenes,movimientos)
    return campos, filas
