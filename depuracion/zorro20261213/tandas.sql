-- Desde la raíz, con sqlite3 -readonly afirmaciones.db
-- Los objetos sólo existen durante esta conexión.
CREATE TEMP TABLE fichas (
    id TEXT PRIMARY KEY,
    ficha TEXT NOT NULL CHECK (
        coalesce(json_array_length(ficha,'$.casos'),0)>0 AND
        coalesce(json_array_length(ficha,'$.familias'),0)>0
    )
) STRICT;

INSERT INTO fichas
SELECT value->>'id', value
FROM json_each(CAST(readfile('depuracion/zorro20261213/tandas.json') AS TEXT));

CREATE TEMP VIEW tandas AS
SELECT id, ficha->>'fecha' AS fecha, ficha->>'metodo' AS metodo,
       ficha->>'mapa' AS mapa, ficha->>'unidad' AS unidad,
       ficha->>'dominio' AS dominio, ficha->>'meta' AS meta,
       ficha->>'criterio' AS criterio, ficha->>'decision' AS decision
FROM fichas;

CREATE TEMP VIEW casos AS
SELECT f.id, c.value->>'via' AS via, c.value->>'vinculo' AS vinculo,
       c.value->>'limite' AS limite, c.value->>'clave' AS clave,
       c.value->'encuentro' AS encuentro
FROM fichas f, json_each(f.ficha,'$.casos') c;

-- Los orígenes pueden ser enteros grandes o fórmulas sobre el mismo parámetro.
CREATE TEMP VIEW encuentros AS
SELECT id, via, mapa, unidad, encuentro->>'origen' AS origen,
       encuentro->>'visitante' AS visitante, encuentro->>'sitio' AS sitio,
       encuentro->>'pasos_origen' AS pasos_origen,
       encuentro->>'pasos_visitante' AS pasos_visitante
FROM casos JOIN tandas USING(id) WHERE encuentro IS NOT NULL;

CREATE TEMP VIEW tramos AS
SELECT c.id, c.via, t.mapa, p.key AS posicion, p.value->>'desde' AS desde,
       p.value->>'hasta' AS hasta, p.value->>'pasos' AS pasos,
       lag(p.value->>'hasta',1,c.encuentro->>'sitio') OVER
           (PARTITION BY c.id,c.via ORDER BY p.key) AS esperado
FROM casos c JOIN tandas t USING(id), json_each(c.encuentro,'$.tramos') p;

CREATE TEMP VIEW familias AS
SELECT f.id, c.value->>'familia' AS familia, c.value->>'alcance' AS alcance,
       c.value->>'enlace' AS enlace, c.value->>'falta' AS falta
FROM fichas f, json_each(f.ficha,'$.familias') c;

-- Una fila por tanda. Cada lista conserva sus propias asociaciones.
CREATE TEMP VIEW balance AS
SELECT t.id, t.mapa, t.unidad, t.dominio,
       (SELECT json_group_array(json_object(
            'via', via, 'vinculo', vinculo, 'limite', limite, 'clave', clave))
        FROM casos c WHERE c.id=t.id) AS mismo_origen,
       t.meta, t.criterio, t.decision,
       (SELECT json_group_array(json_object(
            'familia', familia, 'alcance', alcance, 'enlace', enlace, 'falta', falta))
        FROM familias f WHERE f.id=t.id) AS copa
FROM tandas t;

-- Sólo se cruzan cortes del mismo índice, fecha y serie. L es una longitud.
CREATE TEMP VIEW contrastes AS
WITH pares AS (
    SELECT f.id, c.value->>'serie' AS serie, c.value->>'fecha' AS fecha,
           c.value->>'indice' AS indice, c.value->>'longitud' AS longitud,
           c.value->>'inicial' AS inicial, c.value->>'final' AS final,
           c.value->>'antes' AS antes, c.value->>'despues' AS despues
    FROM fichas f, json_each(f.ficha,'$.contrastes') c
)
SELECT p.*, substr(a.codigos,p.longitud-a.primero+1,1) AS voto_inicial,
       substr(b.codigos,p.longitud-b.primero+1,1) AS voto_final
FROM pares p
LEFT JOIN fase3longitudes a ON (a.serie,a.fecha,a.indice,a.plazo) =
    (p.serie,p.fecha,p.indice,p.inicial) AND p.longitud BETWEEN a.primero AND a.primero+a.total-1
LEFT JOIN fase3longitudes b ON (b.serie,b.fecha,b.indice,b.plazo) =
    (p.serie,p.fecha,p.indice,p.final) AND p.longitud BETWEEN b.primero AND b.primero+b.total-1;

CREATE TEMP TABLE controles (prueba TEXT PRIMARY KEY, cumple INTEGER NOT NULL CHECK(cumple=1)) STRICT;
INSERT INTO controles VALUES
    ('balance', (SELECT count(*) FROM balance) = (SELECT count(*) FROM fichas)
        AND NOT EXISTS(SELECT 1 FROM balance b JOIN fichas f USING(id)
            WHERE json_array_length(b.mismo_origen) IS NOT json_array_length(f.ficha,'$.casos')
               OR json_array_length(b.copa) IS NOT json_array_length(f.ficha,'$.familias'))),
    ('fichas', EXISTS(SELECT 1 FROM tandas) AND NOT EXISTS(
        SELECT 1 FROM tandas WHERE min(length(fecha),length(metodo),length(mapa),
            length(unidad),length(dominio),length(meta),length(criterio),length(decision)) IS NOT TRUE
    )),
    ('casos', NOT EXISTS(SELECT 1 FROM casos c LEFT JOIN claves_actuales a USING(clave)
        WHERE a.clave IS NULL OR min(length(via),length(vinculo),length(limite)) IS NOT TRUE)
        AND NOT EXISTS(SELECT 1 FROM casos GROUP BY id,via HAVING count(*)>1)),
    ('encuentros', NOT EXISTS(SELECT 1 FROM encuentros
        WHERE min(length(origen),length(visitante),length(sitio),
                  length(pasos_origen),length(pasos_visitante)) IS NOT TRUE)),
    ('tramos', NOT EXISTS(SELECT 1 FROM tramos
        WHERE desde IS NOT esperado OR length(hasta) IS NOT TRUE
        OR typeof(pasos)<>'integer' OR pasos<=0)),
    ('familias', NOT EXISTS(SELECT 1 FROM familias
        WHERE min(length(familia),length(alcance),length(enlace),length(falta)) IS NOT TRUE)),
    ('contrastes', NOT EXISTS(SELECT 1 FROM contrastes
        WHERE voto_inicial IS NOT CAST(antes AS TEXT) OR voto_final IS NOT CAST(despues AS TEXT)
           OR voto_inicial IS NULL OR voto_final IS NULL));
