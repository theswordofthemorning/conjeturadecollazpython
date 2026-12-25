# Datos del ataque conjunto · 24 de diciembre de 2026

[Plan](../CodexBAtaqueMultiple.md) · [Cruce de métodos](../CodexBAvocetasCruceDeMetodos.md)
· [Cuántas reglas bastan](../CodexBAvocetasNumeroDeReglas.md)
· [Índice de Lean](../CodexBAvocetasIndice.md)

## Qué hay en la base

La versión **2026-12-24-b1** guarda **381819 observaciones** en
`ataque_combinado` de [afirmaciones.db](../../../afirmaciones.db).
Son 75072 casos de lote, 64 pruebas de los 15 métodos del plan,
42 enlaces con 13 claves del catálogo y 28 resultados resumidos.
Se usa el atajo \(T\) incluso tras el 1, con relojes desde cero.
El [manifiesto](registro.json) detalla mapa, población, parámetros,
ley, veredictos, límites de la evidencia y huellas SHA-256.

Los 6800 padres son \(r+589824t\) con \(t\ge0\).
Un caso P corresponde al padre, N al representante o S al superviviente,
según el tipo indicado en el lote. Cada lote define qué pregunta se le
hace al padre. Dos experimentos unidos por \(r\) pueden tratar
progresiones disjuntas. Una observación ausente significa que no
se registró esa prueba para ese caso.

| Lote | Casos | Observaciones | Qué se midió |
|---|---:|---:|---|
| inicial | 13600 | 150715 | Padres y representantes a plazos cortos, métodos 1 a 15 |
| mapa | 6800 | 47600 | Primeros encuentros directos y por red en representantes |
| minimos | 6800 | 67356 | Orígenes de la criba a 373 bits, esquinas y cortes |
| presion | 6800 | 20400 | Centros y cotas de densidad en cada padre |
| retrasos | 6800 | 13600 | Regla de fecha uno y exclusión de retraso hasta 618 |
| escalones | 7 | 8 | Ocho cambios dirigidos de origen |
| diferencias | 6800 | 20400 | Coste por diferencia de relojes y diez bits para bajar |
| alturas | 6800 | 13600 | Primer precio y control de vecinos |
| ternas | 265 | 530 | Primeros ejemplos con tres reglas necesarias |
| plantillas | 6800 | 20400 | Tres reglas en una clase de 50 tritos por padre |
| descuento | 6800 | 6810 | Cotas de 373 bits y 50 tritos, diez histogramas comunes |
| cinco | 6800 | 20400 | Cinco reglas en una clase de 102 tritos por padre |

Los archivos comprimidos se leen una línea a la vez. Cada línea es
`[caso, padre, tipo, [[método, prueba, veredicto, datos], …]]`.
Los enteros que exceden el rango de SQLite se conservan como texto
decimal. Para operar con ellos, leerlos en Python con `int`.
El [esquema](esquema.sql) separa el catálogo, los casos, las
observaciones, las interpretaciones y sus referencias.

## Consultas

Ejecutar sobre la base ya ampliada. La vista `ataque_catalogo`
reúne 3342 afirmaciones del registro del 20 de diciembre, 3134 con
clave. Si se parte de la base de 2893, las 449 restantes provienen de
`ataque_suplemento`. Al regenerar la base completa ya están en
la tabla principal y la vista evita duplicarlas. El recuento de
observaciones se mantiene separado del número de afirmaciones.

~~~sql
SELECT count(*), count(clave) FROM ataque_catalogo;

SELECT lote, count(*) AS filas
FROM ataque_combinado
WHERE version='2026-12-24-b1'
GROUP BY lote;

SELECT padre, tritos, t0, x, j, h, d, k, y, exp_y
FROM ataque_identidades
WHERE version='2026-12-24-b1' AND padre=262143
ORDER BY tritos, j;

SELECT excepcion_cinco, count(*) AS padres, sum(pendiente14) AS de_los_446
FROM ataque_por_padre WHERE version='2026-12-24-b1'
GROUP BY excepcion_cinco;

SELECT resultado, alcance, evidencia, ruta
FROM ataque_resultados WHERE version='2026-12-24-b1'
ORDER BY resultado;
~~~

La vista `ataque_identidades` da 54400 fórmulas. Para leer una
fila, escribir \(b=\) tritos y \(v\ge0\). Con \(q=j+hv\) se tiene
\[
 X=x+2^{16}3^{2+b}q=r+589824(t_0+3^bq),\quad
 Y=y+2^{\mathrm{exp\_y}}v,\quad 0<Y<X,\quad T^kY=T^dX .
\]
Cada \(b\) usa su propio \(t_0\). Véanse [tres](../CodexBAvocetasTresReglasNecesarias.md)
y [cinco](../CodexBAvocetasCincoReglasNecesarias.md).
El lote de 50 tritos sólo construye una progresión por padre.
[La cota de cobertura](../CodexBAvocetasCincuentaTritos.md) procede de
otro cálculo, conservado en el lote descuento y [el resumen](descuento.csv).
Para la media se usa la fila global del resumen y sus cotas agregadas.

`ataque_mediciones` reúne parámetros y resultados.
`ataque_cruce` compara los dos orígenes de cada padre.
`ataque_reglas` contiene las 7684 reglas de la
[primera frontera](../CodexBAvocetasFronteraFinita.md).
`ataque_por_padre` junta los controles de [los planos](../CodexBAvocetasPlanosQueVuelven.md),
la cifra excepcional y las cotas de cobertura. El campo
`piso50_x10a12` expresa el porcentaje truncado multiplicado
por \(10^{12}\).

## Verificar o reproducir

Desde la raíz del laboratorio, con Python 3.10 o posterior, SQLite con
funciones JSON y NumPy para las tablas de cobertura, se puede validar
la base existente sin escribir en ella.

~~~sh
d=codexB/CodexBFase5/combinado
python3 -I -B "$d/registro.py" --raiz "$PWD" --base afirmaciones.db --verificar
~~~

Para ampliar una base anterior se usa el mismo comando sin
`--verificar`. Se abre en modo de lectura y escritura sin crear
una base vacía. Una transacción añade sólo objetos con prefijo
`ataque_`, comprueba las filas y las referencias y revierte
si algo falla. La segunda carga verifica la versión existente.
Para una reconstrucción completa en otra ruta se utiliza
[guardarafirmaciones.py](../../../guardarafirmaciones.py) con
`--salida`. La [fuente histórica](https://github.com/theswordofthemorning/zootheorem/blob/5f9115ed1875d9e136e2c86932c63069ccef3781/verify/verify_strata.py)
requerida por el generador estuvo disponible en la copia temporal de
verificación, en la ruta relativa `../zootheorem/verify/verify_strata.py`.
Su SHA-256 fue
`e9c04ee9856acc19d25f40ec267d3ac3e78f6806fc38efa5ece27e74ab7100a6`.

El [control de bases](verificar_bases.py) acepta las tres rutas de
la comparación. Prueba una avería en un SQLite temporal, compara el
esquema y las filas anteriores, contrasta las tablas nuevas con la
generación completa, recorre las identidades desde las vistas y
comprueba la integridad y las claves ajenas.

~~~sh
python3 -I -B "$d/verificar_bases.py" --raiz "$PWD" \
    --antes "$base_anterior" --despues "$base_ampliada" --completa "$base_regenerada"
~~~

La [reproducción](reproducir.py) es independiente de SQLite. El modo
de contraste aplica los segundos programas a los datos versionados
y vuelve a calcular los ocho ejemplos pequeños. El modo completo
reconstruye los lotes en una carpeta nueva y compara las líneas
descomprimidas. Son controles costosos, en especial las exclusiones
a fecha libre, las diferencias y las tablas de 17 impares.
Se admite `--grupo primero` o `--grupo extension` para repetir
seis lotes por separado. La extensión toma sus insumos del primer grupo.

~~~sh
python3 -I -B "$d/reproducir.py" --raiz "$PWD" --modo contraste
python3 -I -B "$d/reproducir.py" --raiz "$PWD" --modo completa --salida "$carpeta_nueva"
~~~

El [recibo de Lean](../evidencia/CodexBCrucesFase5.txt) se puede
cotejar siguiendo [las instrucciones de la fase](../CodexBPruebas.md).
La clasificación a altura ternaria libre de los primeros supervivientes
usa además el récord externo especificado en la nota de la frontera.
La [suma sobre todas las fechas](../CodexBAvocetasTodasLasFechas.md)
combina lemas formales con un paso escrito a densidades. La ausencia
de una cota uniforme en un método no prueba indecidibilidad.

## Control local del 24 de diciembre

Los dos grupos de seis lotes se reprodujeron en directorios separados.
Coincidieron byte por byte los quince archivos comprimidos y el CSV
de cobertura. Las 27 tablas previas conservaron sus 4373609 filas.
Las diez tablas nuevas sumaron 457515 filas idénticas a las de una
reconstrucción completa. Se contrastaron también las 3342 filas de
la vista del catálogo y las 54400 identidades de las dos familias.
La prueba de clave inexistente revirtió la transacción sin modificar
el archivo temporal. La carga local y la copia de ensayo dieron el
mismo archivo y la segunda carga dejó los bytes intactos.

| SQLite local | SHA-256 |
|---|---|
| Antes | 80430de9a60469ffb2bc129fcf6dba566586f00db3802a7ff1d452a2c83aaf2b |
| Ampliada | 4b88efbc94c4d6d8e420f88c17a1346b461aac00cf8f45c96c6256c5918a5c3c |
