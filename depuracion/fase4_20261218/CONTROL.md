# Cómo revisar la fase 4

[Balance](BALANCE.md) · [Pruebas](SEGUNDA.md) · [Planilla](tandas.json) · [Tabla de métodos](METODOS.md)

Desde `depuracion/fase4_20261218/` en Linux, con Python 3 y g++ con
C++17. La consulta ordinaria no ejecuta experimentos.

```bash
python3 -B metodos.py --buscar "Tres Cimas"
python3 -B metodos.py --comprobar
python3 -B caja.py --objeto grupo --marcha 4
bash comprobar.sh planilla
bash comprobar.sh cuentas
```

La primera orden abre el índice corto. La segunda coteja los
identificadores de las piezas anteriores con el mapa versionado y
comprueba que [fichas.json](fichas.json) produce la tabla. El estado
de una tarjeta describe su conclusión principal. Para citar una
afirmación concreta hay que revisar su cuantificador, el documento y
el identificador del registro. La orden `--tabla` imprime una copia
actualizada sin tocar la que está guardada.

`planilla` vuelve a decidir con la historia anterior a cada tanda y
compara A307 a A326 por código, método y clave. También prueba los
extremos 0 y 5, una bajada por falta de identificación, un apoyo de
otra vía, recuentos no independientes y un retiro sin justificar.
Los datos negativos de prueba se construyen en memoria.

`cuentas` rehace las 16 tandas sin Lean del primer grupo y coteja las
salidas byte a byte en un temporal. [cortes.sh](control/cortes.sh)
toma las dos implementaciones de fase 3 con las cinco filas elegidas.
En la segunda comprobación de 16 se adapta a cinco el número de filas
que el verificador espera al final. En 30 se usan ambas bibliotecas
hasta su función principal y se filtran las terminaciones de la
segunda imitación. Los cálculos posteriores conservan [la misma
referencia](../zorro20261213/cruce20261218/evidencia/plazos.csv).
Las columnas de tiempo y memoria son una captura y no se regeneran.

## Lean independiente

Se usó Lean 4.35.0-rc2. `LEAN_PATH` debe contener las rutas absolutas
de Mathlib y sus dependencias de esa versión. Se puede aprovechar
la biblioteca preparada en el [control de fase 3](../zorro20261213/cruce20261218/CONTROL.md).
No hacen falta los objetos compilados de Banthia.

```bash
bash comprobar.sh lean
```

El procedimiento compila en un directorio vacío los cuatro originales
`Salidas`, `PuenteFases`, `Reinicios`, `TresCimas` y los cuatro módulos
de este ensayo. Compara los 16 resultados de `#print axioms` con
[la captura](evidencia/axiomas.txt) y rechaza `sorryAx` y la
reducción nativa como evidencia.

La primera prueba de la tanda 10 usaba `QuinceFases`. La versión
independiente expresa la imitación como igualdad de las paridades en
todos los índices anteriores a la salida y demuestra su equivalencia
con la divisibilidad. La [captura de coste](evidencia/coste.csv)
conserva las duraciones originales, anteriores a esta segunda revisión.
La compilación verifica fórmulas e implicaciones. Las densidades de
las progresiones, el argumento sobre denominadores y los recuentos
tienen las justificaciones separadas que figuran en sus fichas.

## Continuación hasta F4-44

El ensayo de veinte queda fijo. La [planilla](tandas.json) sigue
creciendo al final. Los controles de las altas posteriores se ejecutan
por separado desde el mismo directorio.

```bash
bash comprobar.sh nuevas
bash comprobar.sh descuentos
bash comprobar.sh precision
bash comprobar.sh corte
bash comprobar.sh lean
```

* `nuevas` contrasta los coeficientes, las visitas de los cuatro
  sitios y los bordes de la cita en la ciudad.
* `descuentos` verifica por dos rutas las 6800 filas en 30 de F4-28,
  las fechas de 30 a 93 y el descuento de F4-29.
* `precision` comprueba F4-30 a F4-37. Las dos implementaciones C++
  independientes coinciden en 11664 casillas y se verifica la unión
  en las mismas unidades.
* `corte` reconstruye las marcas de F4-39, los ocho ensayos con
  6800 orígenes cada uno, las separaciones con F4-31 y los dos
  desgloses de llegada. Se cotejan íntegros en el temporal y se
  conserva [su huella](evidencia/43.txt).
* `lean` comprueba ahora también `Contraofensiva` y `QuinceMenos` y
  las pruebas siguientes a las primeras veinte. Hasta aquí son
  49 consultas de axiomas de la fase 4. Se conservan [los nombres y
  las respuestas](evidencia/axiomas.txt). La compilación incluye la
  comprobación con `decide +kernel` de las cabeceras de los 6800 padres.

Si ya se calculó `m16.txt` de fase 3, se puede pasar la ruta absoluta
como segundo argumento a `descuentos` y `corte`. En ambos casos
[ciudad30.sh](control/ciudad30.sh) contrasta la huella antes de usarlo.
Si falta se recalcula la tabla de 16. No es necesario repetir el
censo completo de 30.

## Visita de un paso, F4-45 a F4-51

`bash comprobar.sh uniforme` recompone las franjas de pendientes, la
búsqueda de tablas y los dos recuentos por signo. Se usa la tabla
`43.csv` de `corte`. La comparación incluye todos los aciertos y los
casos vivos hasta el último plazo ensayado, con enteros.
`bash comprobar.sh lean` incluye desde `TablaAlta` hasta `SeisEstados`.
[Alcance del cálculo y de la formalización](VISITA_UNIFORME.md).

## Regresos, F4-52 a F4-56

La prueba de resistencia de [F4-52](evidencia/52.txt) se sigue a mano.
`bash comprobar.sh regresos` reproduce el ensayo de base fija, el doble
recuento con base variable y la [tabla de techos](evidencia/55.csv).
`bash comprobar.sh lean` termina con `Regresos`, `PalabrasBarrera` y
`PrimerCruce`. Los 26 módulos propios de esta fase tienen 75 consultas
en el [informe de axiomas](evidencia/axiomas.txt). [Regresos](REGRESOS.md)
distingue la regla formal, las tablas externas y la estimación escrita.
