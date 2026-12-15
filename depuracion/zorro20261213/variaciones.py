"""Lee observaciones versionadas sin repetir censos ni importar experimentos."""
from datetime import date
import json
from pathlib import Path

if __package__:
    from . import abcd, arbol_fase3
else:
    import abcd, arbol_fase3


ESQUEMA = """
CREATE TABLE fase3series (
    serie TEXT PRIMARY KEY,
    familia TEXT NOT NULL,
    clave TEXT NOT NULL REFERENCES claves_actuales(clave),
    parametro TEXT NOT NULL,
    dominio TEXT NOT NULL,
    reloj TEXT NOT NULL,
    formula TEXT NOT NULL,
    copa TEXT NOT NULL,
    evidencia TEXT NOT NULL
) STRICT;
CREATE TABLE fase3variaciones (
    serie TEXT NOT NULL REFERENCES fase3series(serie),
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL CHECK(indice>=0),
    plazo INTEGER NOT NULL CHECK(plazo>=0),
    bits INTEGER NOT NULL CHECK(bits>=0),
    total INTEGER NOT NULL CHECK(total>0),
    formula INTEGER NOT NULL CHECK(formula BETWEEN 0 AND total),
    copa INTEGER NOT NULL CHECK(copa BETWEEN 0 AND total),
    ambas INTEGER NOT NULL CHECK(ambas BETWEEN 0 AND min(formula,copa)),
    bits_formula INTEGER NOT NULL CHECK(bits_formula BETWEEN 0 AND bits),
    bits_copa INTEGER NOT NULL CHECK(bits_copa BETWEEN 0 AND bits),
    bits_union INTEGER NOT NULL CHECK(bits_union BETWEEN 0 AND bits),
    ganancia INTEGER GENERATED ALWAYS AS (copa-ambas) VIRTUAL,
    huecos INTEGER GENERATED ALWAYS AS (total-formula-copa+ambas) VIRTUAL CHECK(huecos>=0),
    PRIMARY KEY(serie, fecha, indice, plazo)
) STRICT;
CREATE INDEX fase3_por_plazo ON fase3variaciones(serie, fecha, plazo, indice);
CREATE TABLE fase3clases (
    serie TEXT NOT NULL,
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL,
    plazo INTEGER NOT NULL,
    resto TEXT NOT NULL,
    formula INTEGER NOT NULL CHECK(formula IN (0,1)),
    copa INTEGER NOT NULL CHECK(copa IN (0,1)),
    PRIMARY KEY(serie, fecha, indice, plazo, resto),
    FOREIGN KEY(serie, fecha, indice, plazo)
        REFERENCES fase3variaciones(serie, fecha, indice, plazo)
) STRICT;
CREATE INDEX fase3_por_resto ON fase3clases(serie, resto, plazo, indice);
CREATE TABLE fase3precision (
    serie TEXT NOT NULL REFERENCES fase3series(serie),
    fecha TEXT NOT NULL,
    bits INTEGER NOT NULL CHECK(bits>=0),
    ternarias INTEGER NOT NULL CHECK(ternarias>=0),
    total INTEGER NOT NULL CHECK(total>0),
    descenso INTEGER NOT NULL CHECK(descenso>=0),
    descartada INTEGER NOT NULL CHECK(descartada>=0),
    seleccion INTEGER NOT NULL CHECK(seleccion>=0),
    solo_binaria INTEGER NOT NULL CHECK(solo_binaria>=0),
    solo_ternaria INTEGER NOT NULL CHECK(solo_ternaria>=0),
    ambas INTEGER NOT NULL CHECK(ambas>=0),
    indecisas INTEGER GENERATED ALWAYS AS (solo_binaria+solo_ternaria+ambas) VIRTUAL,
    PRIMARY KEY(serie, fecha, bits, ternarias),
    CHECK(descenso+descartada+seleccion+indecisas=total)
) STRICT;
CREATE TABLE fase3conteos (
    serie TEXT NOT NULL REFERENCES fase3series(serie),
    fecha TEXT NOT NULL,
    indice INTEGER NOT NULL CHECK(indice>=0),
    plazo INTEGER NOT NULL CHECK(plazo>=0),
    total INTEGER NOT NULL CHECK(total>0),
    formula INTEGER NOT NULL CHECK(formula BETWEEN 0 AND total),
    copa INTEGER NOT NULL CHECK(copa BETWEEN 0 AND total),
    ambas INTEGER NOT NULL CHECK(ambas BETWEEN 0 AND min(formula,copa)),
    ganancia INTEGER GENERATED ALWAYS AS (copa-ambas) VIRTUAL,
    huecos INTEGER GENERATED ALWAYS AS (total-formula-(copa-ambas)) VIRTUAL CHECK(huecos>=0),
    PRIMARY KEY(serie, fecha, indice, plazo)
) STRICT;
CREATE VIEW fase3tablero AS
    SELECT v.*, s.familia, s.parametro, s.clave,
           1.0*v.formula/total AS f, 1.0*v.copa/total AS c,
           1.0*(v.formula+v.copa)/total AS suma,
           1.0*(total-huecos)/total AS cobertura,
           1.0*ambas/total - (1.0*v.formula/total)*(1.0*v.copa/total) AS diferencia
    FROM fase3variaciones v JOIN fase3series s USING(serie);
"""

SERIE = ('serie', 'familia', 'clave', 'parametro', 'dominio', 'reloj', 'formula', 'copa', 'evidencia')
PUNTO = ('serie', 'fecha', 'indice', 'plazo')
CONTEO = PUNTO + ('total', 'formula', 'copa', 'ambas')
CAMPOS = PUNTO + ('bits', 'total')
MEDIDAS = ('formula', 'copa', 'ambas', 'bits_formula', 'bits_copa', 'bits_union')
PRECISION = ('serie', 'fecha', 'bits', 'ternarias', 'total', 'descenso', 'descartada',
             'seleccion', 'solo_binaria', 'solo_ternaria', 'ambas')
GRUPOS = {'ninguna': (0, 0), 'formula': (1, 0), 'copa': (0, 1), 'ambas': (1, 1)}


def precision(clases, bits, evento):
    """Mínimo de cifras bajas para decidir el evento en esta población."""
    positivas = [r for r, fc in clases.items() if evento(*fc)]
    negativas = [r for r, fc in clases.items() if not evento(*fc)]
    for d in range(bits+1):
        restos = {r % (1 << d) for r in positivas}
        if all(r % (1 << d) not in restos for r in negativas):
            return d
    raise ValueError('Hay dos decisiones para el mismo resto')


def desglosar(fila):
    if fila.keys() != set(CAMPOS) | GRUPOS.keys():
        raise ValueError('Campos de variación incorrectos')
    if date.fromisoformat(fila['fecha']).isoformat() != fila['fecha']:
        raise ValueError('Se requiere una fecha ISO')
    if any(type(fila[c]) is not int or fila[c] < 0 for c in CAMPOS[2:]):
        raise ValueError('Índice, plazo, bits y total deben ser naturales')
    bits = fila['bits']
    clases = {}
    for grupo, valores in GRUPOS.items():
        if not isinstance(fila[grupo], list):
            raise ValueError('Cada grupo debe ser una lista de restos')
        for r in fila[grupo]:
            if type(r) is not int or r < 0 or r.bit_length() > bits or r in clases:
                raise ValueError(f'Resto inválido o duplicado en {grupo}: {r}')
            clases[r] = valores
    if not clases or len(clases) != fila['total']:
        raise ValueError('El total difiere de la partición')
    ambas = len(fila['ambas'])
    conteos = (len(fila['formula'])+ambas, len(fila['copa'])+ambas, ambas)
    cifras = tuple(precision(clases, bits, evento) for evento in (
        lambda f, c: f, lambda f, c: c, lambda f, c: f or c))
    punto = tuple(fila[c] for c in PUNTO)
    resumen = punto + (bits, len(clases)) + conteos + cifras
    detalles = [punto + (str(r), *clases[r]) for r in sorted(clases)]
    return resumen, detalles


def leer_precision(fila):
    if fila.keys() != set(PRECISION):
        raise ValueError('Campos de precisión incorrectos')
    if date.fromisoformat(fila['fecha']).isoformat() != fila['fecha']:
        raise ValueError('Se requiere una fecha ISO')
    if any(type(fila[c]) is not int or not 0 <= fila[c] < 2**63 for c in PRECISION[2:]):
        raise ValueError('Se necesitan conteos y profundidades enteros no negativos')
    if not fila['total'] or fila['total'] != sum(fila[c] for c in PRECISION[5:]):
        raise ValueError('Las decisiones no suman el total')
    return tuple(fila[c] for c in PRECISION)


def leer_conteo(fila):
    if fila.keys() != set(CONTEO):
        raise ValueError('Campos de conteo incorrectos')
    if date.fromisoformat(fila['fecha']).isoformat() != fila['fecha']:
        raise ValueError('Se requiere una fecha ISO')
    if any(type(fila[c]) is not int or not 0 <= fila[c] < 2**63 for c in CONTEO[2:]):
        raise ValueError('El conteo requiere enteros no negativos de SQLite')
    total, f, c, a = (fila[k] for k in CONTEO[4:])
    if not total or a > min(f, c) or f+c-a > total:
        raise ValueError('Intersección y total incompatibles')
    return tuple(fila[c] for c in CONTEO)


def preparar_variaciones(archivo, raiz):
    config = json.loads(archivo.read_text(encoding='utf-8'))
    series, resumenes, detalles = [], [], []
    for serie in config['series']:
        if serie.keys() != set(SERIE) or not (Path(raiz) / serie['evidencia']).is_file():
            raise ValueError('Serie incompleta o sin fichero de evidencia')
        series.append(tuple(serie[c] for c in SERIE))
    for nombre in config['lotes']:
        ruta = archivo.parent / nombre
        for numero, linea in enumerate(ruta.read_text(encoding='utf-8').splitlines(), 1):
            try:
                resumen, grupos = desglosar(json.loads(linea))
            except (ValueError, TypeError, KeyError) as exc:
                raise ValueError(f'{ruta}, línea {numero}: {exc}') from exc
            resumenes.append(resumen)
            detalles.extend(grupos)
    precisiones = []
    for nombre in config.get('precision', []):
        ruta = archivo.parent / nombre
        for numero, linea in enumerate(ruta.read_text(encoding='utf-8').splitlines(), 1):
            try:
                precisiones.append(leer_precision(json.loads(linea)))
            except (ValueError, TypeError, KeyError) as exc:
                raise ValueError(f'{ruta}, línea {numero}: {exc}') from exc
    conteos = []
    for nombre in config.get('conteos', []):
        ruta = archivo.parent / nombre
        for numero, linea in enumerate(ruta.read_text(encoding='utf-8').splitlines(), 1):
            try:
                conteos.append(leer_conteo(json.loads(linea)))
            except (ValueError, TypeError, KeyError) as exc:
                raise ValueError(f'{ruta}, línea {numero}: {exc}') from exc
    extras = abcd.preparar(archivo, config, resumenes, detalles)
    extras['fase3prefijos'] = abcd.proyectados(
        archivo, config, resumenes, extras['fase3movimientos'][1], precision)
    extras['fase3ramas'] = abcd.ramas(archivo,config,resumenes,extras['fase3movimientos'][1])
    extras['fase3elevaciones'] = abcd.elevaciones(
        archivo,config,resumenes,extras['fase3movimientos'][1],extras['fase3ramas'][1])
    extras['fase3arbol'] = arbol_fase3.preparar(
        archivo,config,resumenes,extras['fase3movimientos'][1])
    extras['fase3firmas'] = arbol_fase3.preparar(
        archivo,config,resumenes,extras['fase3movimientos'][1],firmas=True)
    observadas = {v[0] for datos in (resumenes, precisiones, conteos) for v in datos}
    if {s[0] for s in series} != observadas:
        raise ValueError('Alguna serie carece de definición o de datos')
    return ESQUEMA+abcd.ESQUEMA+arbol_fase3.ESQUEMA, {
        'fase3series': (SERIE, series),
        'fase3variaciones': (CAMPOS+MEDIDAS, resumenes),
        'fase3clases': (PUNTO+('resto', 'formula', 'copa'), detalles),
        'fase3precision': (PRECISION, precisiones),
        'fase3conteos': (CONTEO, conteos),
        **extras,
    }
