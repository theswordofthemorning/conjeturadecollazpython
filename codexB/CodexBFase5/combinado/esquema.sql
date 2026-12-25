CREATE TABLE IF NOT EXISTS ataque_versiones (
    version TEXT PRIMARY KEY,
    registro TEXT NOT NULL,
    sha256 TEXT NOT NULL CHECK (length(sha256)=64),
    descripcion TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS ataque_suplemento (
    version TEXT NOT NULL REFERENCES ataque_versiones(version),
    id INTEGER NOT NULL,
    clave TEXT NOT NULL,
    enunciado TEXT NOT NULL,
    cuantificador TEXT NOT NULL,
    estado TEXT NOT NULL,
    fichero TEXT,
    fuente TEXT NOT NULL,
    notas TEXT,
    PRIMARY KEY(version, clave),
    UNIQUE(version, id)
);

-- La versión antigua de afirmaciones.db se conserva intacta. Cuando
-- se reconstruye toda la base, las altas ya existen en afirmaciones.
CREATE VIEW IF NOT EXISTS ataque_catalogo AS
    SELECT a.id, c.clave, a.enunciado, a.cuantificador, a.estado, a.fichero, a.fuente, a.notas
    FROM afirmaciones a LEFT JOIN claves_actuales c ON c.afirmacion_id = a.id
    UNION ALL
    SELECT s.id, s.clave, s.enunciado, s.cuantificador, s.estado, s.fichero, s.fuente, s.notas
    FROM ataque_suplemento s
    WHERE NOT EXISTS (SELECT 1 FROM claves_actuales c WHERE c.clave = s.clave)
      AND s.version = (SELECT max(s2.version) FROM ataque_suplemento s2 WHERE s2.clave = s.clave);

CREATE TABLE IF NOT EXISTS ataque_referencias (
    version TEXT NOT NULL REFERENCES ataque_versiones(version),
    clave TEXT NOT NULL,
    huella TEXT NOT NULL CHECK (length(huella)=64),
    PRIMARY KEY(version, clave)
);

CREATE TABLE IF NOT EXISTS ataque_metodos (
    version TEXT NOT NULL REFERENCES ataque_versiones(version),
    metodo INTEGER NOT NULL CHECK (metodo BETWEEN 1 AND 15),
    nombre TEXT NOT NULL,
    PRIMARY KEY(version, metodo)
);

CREATE TABLE IF NOT EXISTS ataque_lotes (
    version TEXT NOT NULL REFERENCES ataque_versiones(version),
    lote TEXT NOT NULL,
    poblacion TEXT NOT NULL,
    archivo TEXT NOT NULL,
    sha256 TEXT NOT NULL CHECK (length(sha256)=64),
    casos INTEGER NOT NULL CHECK(casos > 0),
    pruebas INTEGER NOT NULL CHECK(pruebas > 0),
    PRIMARY KEY(version, lote)
);

CREATE TABLE IF NOT EXISTS ataque_pruebas (
    version TEXT NOT NULL,
    lote TEXT NOT NULL,
    metodo INTEGER NOT NULL,
    prueba TEXT NOT NULL,
    mapa TEXT NOT NULL,
    dominio TEXT NOT NULL,
    parametros TEXT NOT NULL,
    ley TEXT NOT NULL,
    evidencia TEXT NOT NULL,
    ruta TEXT NOT NULL,
    PRIMARY KEY(version, lote, metodo, prueba),
    FOREIGN KEY(version, lote) REFERENCES ataque_lotes(version, lote),
    FOREIGN KEY(version, metodo) REFERENCES ataque_metodos(version, metodo)
);

CREATE TABLE IF NOT EXISTS ataque_enlaces (
    version TEXT NOT NULL,
    lote TEXT NOT NULL,
    metodo INTEGER NOT NULL,
    prueba TEXT NOT NULL,
    clave TEXT NOT NULL,
    uso TEXT NOT NULL,
    PRIMARY KEY(version, lote, metodo, prueba, clave),
    FOREIGN KEY(version, lote, metodo, prueba) REFERENCES ataque_pruebas(version, lote, metodo, prueba),
    FOREIGN KEY(version, clave) REFERENCES ataque_referencias(version, clave)
);

CREATE TABLE IF NOT EXISTS ataque_casos (
    version TEXT NOT NULL,
    lote TEXT NOT NULL,
    caso TEXT NOT NULL,
    padre INTEGER NOT NULL CHECK (padre > 0 AND padre < 589824),
    tipo TEXT NOT NULL CHECK (tipo IN ('padre','representante','superviviente')),
    indice INTEGER,
    origen INTEGER,
    CHECK ((tipo='padre' AND indice IS NULL AND origen IS NULL) OR
           (tipo<>'padre' AND indice IS NOT NULL AND origen IS NOT NULL
            AND indice>=0 AND origen=padre+589824*indice)),
    PRIMARY KEY(version, lote, caso),
    UNIQUE(version, lote, padre, tipo),
    FOREIGN KEY(version, lote) REFERENCES ataque_lotes(version, lote)
);

CREATE TABLE IF NOT EXISTS ataque_combinado (
    version TEXT NOT NULL,
    lote TEXT NOT NULL,
    caso TEXT NOT NULL,
    metodo INTEGER NOT NULL,
    prueba TEXT NOT NULL,
    veredicto TEXT NOT NULL,
    resultado TEXT NOT NULL CHECK(json_valid(resultado) AND json_type(resultado)='object'),
    PRIMARY KEY(version, lote, caso, metodo, prueba),
    FOREIGN KEY(version, lote, caso) REFERENCES ataque_casos(version,lote,caso),
    FOREIGN KEY(version, lote, metodo, prueba) REFERENCES ataque_pruebas(version,lote,metodo,prueba)
);
CREATE INDEX IF NOT EXISTS ataque_metodo_veredicto ON ataque_combinado(metodo,veredicto);
CREATE INDEX IF NOT EXISTS ataque_buscar_prueba ON ataque_combinado(version,lote,prueba,veredicto);

CREATE TABLE IF NOT EXISTS ataque_resultados (
    version TEXT NOT NULL REFERENCES ataque_versiones(version),
    resultado TEXT NOT NULL,
    enunciado TEXT NOT NULL,
    alcance TEXT NOT NULL,
    evidencia TEXT NOT NULL,
    ruta TEXT NOT NULL,
    PRIMARY KEY(version, resultado)
);

CREATE VIEW IF NOT EXISTS ataque_mediciones AS
    SELECT o.version, o.lote, o.caso, c.padre, c.tipo, c.indice, c.origen,
           o.metodo, m.nombre, o.prueba, o.veredicto, o.resultado,
           p.mapa, p.dominio, p.parametros, p.ley, p.evidencia, p.ruta
    FROM ataque_combinado o
    JOIN ataque_casos c USING(version,lote,caso)
    JOIN ataque_metodos m USING(version,metodo)
    JOIN ataque_pruebas p USING(version,lote,metodo,prueba);

CREATE VIEW IF NOT EXISTS ataque_reglas AS
    SELECT o.version, o.lote, c.padre, c.origen, j.key + 1 AS numero,
           json_extract(j.value,'$.D') AS bits, json_extract(j.value,'$.b') AS tritos,
           json_extract(j.value,'$.d') AS reloj_origen, json_extract(j.value,'$.k') AS reloj_socio,
           json_extract(j.value,'$.y') AS socio, json_extract(j.value,'$.paso_x') AS paso_x,
           json_extract(j.value,'$.paso_y') AS paso_y
    FROM ataque_combinado o
    JOIN ataque_casos c USING(version,lote,caso)
    JOIN json_each(o.resultado,'$.lista') j
    WHERE o.lote='minimos' AND o.metodo=9 AND o.prueba='reglas';

CREATE VIEW IF NOT EXISTS ataque_cruce AS
    SELECT s.version, s.padre, n.origen AS representante, s.origen AS superviviente,
           a.veredicto AS balance_inicial, b.veredicto AS balance_superviviente,
           json_extract(a.resultado,'$.ventaja') AS ahorro_inicial,
           json_extract(b.resultado,'$.ventaja') AS ahorro_superviviente,
           c.veredicto AS recibo, p.veredicto AS precio389, json_extract(p.resultado,'$.b') AS tritos389
    FROM ataque_casos s
    CROSS JOIN ataque_casos n ON n.version=s.version AND n.padre=s.padre
        AND n.lote='mapa' AND n.tipo='representante'
    CROSS JOIN ataque_combinado a ON a.version=n.version AND a.lote=n.lote AND a.caso=n.caso
        AND a.metodo=13 AND a.prueba='diferencia'
    CROSS JOIN ataque_combinado b ON b.version=s.version AND b.lote=s.lote AND b.caso=s.caso
        AND b.metodo=13 AND b.prueba='balance373'
    CROSS JOIN ataque_combinado c ON c.version=s.version AND c.lote=s.lote AND c.caso=s.caso
        AND c.metodo=7 AND c.prueba='recibo373'
    CROSS JOIN ataque_combinado p ON p.version=s.version AND p.lote=s.lote AND p.caso=s.caso
        AND p.metodo=14 AND p.prueba='precio389'
    WHERE s.lote='minimos' AND s.tipo='superviviente';

-- Una fila da X = x + 2^16 3^(2+tritos) (j + h v),
-- Y = y + 2^exp_y v, T^k Y = T^d X para todo v >= 0.
-- Los grandes se leen como texto decimal, sin cast a REAL.
CREATE VIEW IF NOT EXISTS ataque_identidades AS
    SELECT f.version, f.lote, c.padre, 50 AS tritos,
           json_extract(o.resultado,'$.t') AS t0, json_extract(o.resultado,'$.x') AS x,
           j.key AS j, 3 AS h, json_extract(f.resultado,'$.d') AS d,
           json_extract(f.resultado,'$.k') AS k, j.value AS y,
           json_extract(f.resultado,'$.exp_y') AS exp_y
    FROM ataque_casos c
    CROSS JOIN ataque_combinado o ON o.version=c.version AND o.lote=c.lote AND o.caso=c.caso
        AND o.metodo=1 AND o.prueba='plantilla'
    CROSS JOIN ataque_combinado f ON f.version=c.version AND f.lote=c.lote AND f.caso=c.caso
        AND f.metodo=14 AND f.prueba='tres_en_uno'
    CROSS JOIN json_each(f.resultado,'$.y') j
    WHERE c.lote='plantillas'
    UNION ALL
    SELECT f.version, f.lote, c.padre, 102,
           json_extract(o.resultado,'$.t'), json_extract(o.resultado,'$.x'),
           json_extract(j.value,'$[0]'), json_extract(j.value,'$[1]'), json_extract(f.resultado,'$.d'),
           json_extract(j.value,'$[2]'), json_extract(j.value,'$[3]'), json_extract(j.value,'$[2]')+15
    FROM ataque_casos c
    CROSS JOIN ataque_combinado o ON o.version=c.version AND o.lote=c.lote AND o.caso=c.caso
        AND o.metodo=1 AND o.prueba='elevacion104'
    CROSS JOIN ataque_combinado f ON f.version=c.version AND f.lote=c.lote AND f.caso=c.caso
        AND f.metodo=14 AND f.prueba='cinco_filas'
    CROSS JOIN json_each(f.resultado,'$.filas') j
    WHERE c.lote='cinco';

-- Aquí cada columna conserva la población de su propio lote.
-- La clave común es el padre. Los orígenes de los ensayos son distintos.
CREATE VIEW IF NOT EXISTS ataque_por_padre AS
    SELECT c.version, c.padre, json_extract(a.resultado,'$.x') AS superviviente,
           json_extract(a.resultado,'$.H') AS fecha_superviviente,
           json_extract(e.resultado,'$.e') AS excepcion_cinco,
           json_extract(e.resultado,'$.pendiente') AS pendiente14,
           s.veredicto AS umbral50, json_extract(s.resultado,'$.piso') AS piso50_x10a12,
           json_extract(b.resultado,'$.lista[0].b') AS tritos_primera_fila26,
           json_array_length(b.resultado,'$.lista') AS reglas_plano26
    FROM ataque_casos c
    CROSS JOIN ataque_combinado a ON a.version=c.version AND a.caso=c.caso
        AND a.lote='alturas' AND a.metodo=2 AND a.prueba='primer_precio'
    CROSS JOIN ataque_combinado e ON e.version=c.version AND e.caso=c.caso
        AND e.lote='cinco' AND e.metodo=13 AND e.prueba='excepcion'
    CROSS JOIN ataque_combinado s ON s.version=c.version AND s.caso=c.caso
        AND s.lote='descuento' AND s.metodo=7 AND s.prueba='saldo50'
    CROSS JOIN ataque_combinado b ON b.version=c.version AND b.caso=c.caso
        AND b.lote='diferencias' AND b.metodo=14 AND b.prueba='plano26'
    WHERE c.lote='cinco';
