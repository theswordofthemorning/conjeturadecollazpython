# Cómo reproducir las verificaciones de Codex B

[Inicio](README.md) · [Mapa](CodexBMapa.md) · [Índice para Astra](CodexBNotas.md)

Los archivos se agrupan bajo `codexB/CodexBFase5/`. Todas las rutas
de los comandos parten de esa carpeta en una copia completa del repositorio.
La comprobación no modifica las fuentes, el índice de Git, la base de
afirmaciones ni las tablas de fase 4. Los objetos de Lean y los ejecutables
temporales se crean fuera del repositorio.

## Controles de enteros y documentación

Los [censos de los dos tableros](CodexBAvocetasMapas.md#reproducción)
tienen un control acotado por separado. El [contraste de los plazos de
retorno](CodexBAvocetasTechoDelRetorno.md) incluye intervalos cuyo primer
regreso queda fuera de la muestra.

```sh
python3 -I -B control/CodexBControl.py
```

Usa Python 3 con la biblioteca estándar, Bash y g++ con C++17 para
los programas heredados. Compara la salida completa con los archivos
de `evidencia/` y comprueba los enlaces locales y las huellas de las
fuentes que figuran en el recibo. Con `--rapido` se omite la regeneración
de las tablas y los recorridos más costosos, incluido el barrido de
cuatro prefijos de Avocetas. Con `--solo tablas`, `--solo enlaces` o
`--solo recibo` se elige una parte. El control del recibo no sustituye
a recompilar.

| Programa en `control/` | Alcance | Salida registrada |
|---|---|---|
| [CodexBF4104.py](control/CodexBF4104.py) con `--certificado` | Repite el verificador de F4-104, comprueba las rutas de cada testigo y contrasta precios pequeños por palabras e inversión | [Cruces](evidencia/CodexBCruces.csv) |
| [CodexBFilas.py](control/CodexBFilas.py) | Mínimos por enumeración directa e inversión, sitios y relevos | [Filas](evidencia/CodexBFilas.csv) |
| El mismo con `--heredadas` | Rutas y pesos de cuatro citas archivadas, usando las exclusiones heredadas para la minimalidad | [Citas](evidencia/CodexBCitas.csv) |
| [CodexBTechos.py](control/CodexBTechos.py) | Unión de componentes y coste de los caminos hasta 125252, salida literal hasta 240 | [Techos](evidencia/CodexBTechos.csv) |
| [CodexBCadenas.py](control/CodexBCadenas.py) | Cadenas de L, cimas, vueltas y comparación con las salidas de T | [Cadenas](evidencia/CodexBCadenas.csv) |
| [CodexBPadres.py](control/CodexBPadres.py) con `--reserva` | Ejecuta los controles Python y C++ de F4-118 y F4-125. Comprueba la interfaz, los levantamientos y los ejemplos de 524287 | [Padres](evidencia/CodexBPadres.txt) |
| [CodexBEmpates.py](control/CodexBEmpates.py) | Primer empate inverso entre todas las longitudes hasta 16, dos métodos de descarte y control de recorridos | [Empates](evidencia/CodexBEmpates.csv) |
| [CodexBCopias.py](control/CodexBCopias.py) | Identifica las entradas de la cima del 27 que se pierden y con `--vuelta` extrae los exponentes de los diez nombres | [Cortes](evidencia/CodexBCopias.csv) y [vuelta](evidencia/CodexBVuelta27.csv) |
| [CodexBFranjas.py](control/CodexBFranjas.py) | Calcula las bajas por coste de reunión y contrasta los mínimos con el grafo dirigido y el test hasta el nivel 16 | [Franjas](evidencia/CodexBFranjas.csv) |
| [CodexBPrecio.py](control/CodexBPrecio.py) con `--comparar 600000` | Regla de las dos cimas y contraste con la unión de componentes | [Decisiones](evidencia/CodexBPrecio.csv) |
| [CodexBOrdenV.py](control/CodexBOrdenV.py) | Compara todos los árboles de altura hasta 65536 por inversión y por récords desde cada origen. Con `--caminos` traza tres entradas de 395 | [Orden](evidencia/CodexBOrdenV.csv) y [caminos](evidencia/CodexBPar395.csv) |
| [CodexBIgualdadV.py](control/CodexBIgualdadV.py) | Sumas racionales, control directo de las V, primal y dual. Usa `--detalle 76 8` y `--detalle 1024 10` para los certificados | [Niveles](evidencia/CodexBIgualdadV.csv), [trío](evidencia/CodexBTresHojas.csv) y [reparto](evidencia/CodexBRepartoV.csv) |
| [CodexBCriba.py](control/CodexBCriba.py) | Compara la salida estricta y la criba por precio. Contrasta la inversión íntegra con la poda | [Relevos](evidencia/CodexBCriba.csv) |
| [CodexBIntervalos.py](control/CodexBIntervalos.py) | Fechas de inicio y fin de cada marca y comprobación a cada plazo | [Intervalos](evidencia/CodexBIntervalos.csv) |
| [CodexBArcos.py](control/CodexBArcos.py) | Cobertura por dos posiciones y verificación de la ausencia. Regenera también los tres certificados indicados en [el óptimo](CodexBOptimo18.md) | [Arcos](evidencia/CodexBArcos.csv) |
| [CodexBVParalela.py](control/CodexBVParalela.py) | Reconstruye los enteros desde los dos relojes y comprueba el primer encuentro en el rectángulo entero | [Pares](evidencia/CodexBVParalela.csv) |
| [ReducirV](control/CodexBReducirV.py) | Progresiones, V y rango. Con `--comprobar` contrasta el lector con caminos individuales | [Resultados](evidencia/CodexBReducirV.txt) y [contraste](evidencia/CodexBContrasteReducir.txt) |
| [FilaConcreta](control/CodexBFilaConcreta.py) | Mismo índice en los 6800 padres y el intervalo. Con `--directa` recorre a cada viajero | [Dos filas](evidencia/CodexBFilaConcreta.txt) |
| [CopiaDeUnGrupo](control/CodexBCopiaDeUnGrupo.py) | R58. Copia, órdenes, aristas y ausencias en cuatro componentes de la red | [Ejemplos completos](evidencia/CodexBCopiaDeUnGrupo.txt) |
| [RecurrenciaDeUves](control/CodexBRecurrenciaDeUves.py) | R56. Pesos y recuentos en los dos extremos de una lista de 14 y 28 | [Contrastes y ejemplos](evidencia/CodexBRecurrenciaDeUves.txt) |
| [MasasDePatrones](control/CodexBMasasDePatrones.py) | R55. Cuatro causas disjuntas en un período por padre | [Recuento racional](evidencia/CodexBMasasDePatrones.txt) |
| [ContrasteDeMasas](control/CodexBContrasteDeMasas.py) | R55. Segunda cuenta con entradas de 28 completas y residuos en el sello | [Coincidencias](evidencia/CodexBContrasteDeMasas.txt) |
| [Patrones](control/CodexBPatrones.py) | R53. Los 39 modelos, los desplazamientos y los 270642 contrastes dirigidos | [Grupos y contrastes](evidencia/CodexBPatrones.txt) |
| [PeriodoPropio](control/CodexBPeriodoPropio.py) | R52. Los 6800 períodos, los 13 padres opuestos y 9562 cambios de veredicto | [Clasificación y pruebas enteras](evidencia/CodexBPeriodoPropio.txt) |
| [RedCorta](control/CodexBRedCorta.py) | R50 y R51. Veredictos, fórmulas para los compañeros menores, componentes extremas y período exacto | [Dos límites y dos dígitos](evidencia/CodexBRedCorta.txt) |
| [Catorce](control/CodexBCatorce.py) | R48 y R49. Compara las 1 224 000 aperturas, comprueba las 408 000 piezas cortas y lee listas en ambos sentidos | [Aperturas](evidencia/CodexBCatorce.txt) |
| [ListaCorta](control/CodexBListaCorta.py) | R45 a R47. Regla fija, atajos, cancelación de vueltas y lectura a partir de la última V | [Ejemplos](evidencia/CodexBListaCorta.txt) · [6800](evidencia/CodexBRecorridoCorto.txt) · [6800 con atajos](evidencia/CodexBRecorridoAtajos.txt) |
| [CadenaDeV](control/CodexBCadenaDeV.py) | Construye los índices en ambos sentidos. Con `--todos --clasico` recorre el ejemplo de los 6800 padres | [Listas](evidencia/CodexBCadenaDeV.txt) y [recorrido](evidencia/CodexBRecorrido6800.txt) |

Los programas usan enteros y fracciones exactas. Un ejemplo de una tabla solo
certifica sus propios parámetros, salvo que el argumento explique
cómo se cubre una clase entera. Las cotas para infinitos tamaños de
[la proporción](CodexBProporcion.md) no usan muestras.

## Qué se comprobó el 21 de diciembre

El [recibo conjunto](evidencia/CodexBAxiomas.txt) cubre los **317**
módulos de `lean/` con 1128 consultas de axiomas de Codex B. Incluye
la segunda comprobación con `leanchecker` de los 57 módulos que
figuraban antes en una [ampliación](evidencia/CodexBCompilacion.txt).
La ampliación se conserva como registro anterior. Los 59 módulos
del suplemento y los seis de la reserva elevan el total de consultas
con dependencias a 1389. El [enlace con Banthia](evidencia/CodexBDensidadComun.txt)
tiene su propia comprobación.

## Lean desde cero con Mathlib ya instalada en el portátil

El [verificador](control/CodexBVerificar.py) usa Lean 4.35.0-rc2,
Mathlib de esa instalación, `autoImplicit=false` y `leanchecker`.
En un equipo distinto, ajustar la carpeta que contiene la instalación
compatible de Mathlib. Se necesitan sus objetos ya construidos.
El ejemplo guarda los resultados en una carpeta nueva del sistema.

```sh
set -eu
carpeta_b="$PWD"
temporal="$(mktemp -d)"
cd "$HOME/trabajoB/mathlib"
lake env python3 -I -B "$carpeta_b/control/CodexBVerificar.py" \
  --guardar "$temporal/objetos" > "$temporal/recibo.txt"
cd "$carpeta_b"
tail -5 "$temporal/recibo.txt"
```

El verificador lee el [suplemento local de fase 4](../CodexBPaperF4/CodexBSupplementF4.zip)
y seis archivos de la [reserva](../../depuracion/fase4_20261218/lean/).
Elige por importaciones solo lo necesario. Para `FueraBordes` añade
en la **copia temporal** las importaciones `Mathlib.Tactic.IntervalCases`
y `Mathlib.Tactic.NormNum`. La selección recortada del suplemento carece
de esas tácticas en esa rama. La huella del recibo corresponde a la
copia con ambas importaciones. No se modifica la prueba de la reserva.

Se rechazan declaraciones de axiomas locales, huecos de prueba,
`native_decide` y cualquier dependencia declarada en las consultas
`#print axioms` fuera de `propext`, `Classical.choice` y `Quot.sound`.
Cada módulo nuevo se somete además a `leanchecker -v`. Las últimas
líneas del recibo separan el número de módulos y consultas por origen.
Una consulta puede revisar un lema auxiliar. Su total no es un número
de descubrimientos. Los resultados formales no dependen de los CSV.
Para [los 6800 padres](CodexBPadres.md) la hipótesis de reserva se
comprueba externamente, excepto los casos particulares indicados.

## Por dónde entrar en las pruebas

* [Nueves](lean/CodexBNueves.lean), [cota](lean/CodexBNuevesCota.lean)
  y [propiedad de todos los padres](lean/CodexBPadresNueves.lean)
  separan las resoluciones fija y variable.
* [Distancia](lean/CodexBDistancia.lean), [desfase](lean/CodexBDesfase.lean)
  y [bloque](lean/CodexBBloque.lean) llevan a
  [Garner directo](lean/CodexBGarnerDirecto.lean) y al
  [criterio de huecos](lean/CodexBHuecos.lean).
* [Reloj óptimo](lean/CodexBRelojOptimo.lean), [18 impares](lean/CodexBOptimo18.lean)
  y [la V elegida](lean/CodexBVDeOmar.lean) sustentan las
  [dos subfamilias paralelas](lean/CodexBVParalela.lean).

* `CodexBVisita` a `CodexBGrado` desarrollan la primera visita, las dos
  columnas de F y su árbol. [Correspondencia](lean/CodexBCorrespondencia.lean).
* `CodexBPrimerExceso`, `CodexBTechoFisico` y `CodexBFinito` construyen
  G. [Persistencia](lean/CodexBPermanencia.lean) y
  [ciclos](lean/CodexBVuelta.lean) separan las obstrucciones.
* [Enlace F y G](lean/CodexBEnlaceFG.lean) compara índices.
  [Cuatro](lean/CodexBCuatro.lean), [Lejos](lean/CodexBLejos.lean)
  y [PadresCaja](lean/CodexBPadresCaja.lean) dan las separaciones.
* [Rayo](lean/CodexBRayo.lean) clasifica L.
  [CierreCima](lean/CodexBCierreCima.lean) da la prueba finita.
  [ProgresionesL](lean/CodexBProgresionesL.lean) permite elegir la clase.
  [ProporcionL](lean/CodexBProporcionL.lean) da la cota entera global.
* [Fijo](lean/CodexBFijo.lean), [Relevo](lean/CodexBRelevo.lean) y
  [Paso](lean/CodexBPaso.lean) prueban la estabilidad de ganadores y
  las marcas. [Cruce](lean/CodexBCruce.lean) da la condición exacta
  sobre el máximo. [Salto](lean/CodexBSalto.lean) localiza el trito.
  [PruebaUnica](lean/CodexBPruebaUnica.lean) controla toda racha
  impar. [ParPersistente](lean/CodexBParPersistente.lean) identifica
  exactamente la pareja ganadora.

* [Copia](lean/CodexBCopia.lean), [ley de clase](lean/CodexBLeyClase.lean)
  y [límite](lean/CodexBLimiteL.lean) pasan de las progresiones a una
  segunda regla. [Dicotomía](lean/CodexBDicotomia.lean),
  [una copia en la clase de 1](lean/CodexBDiagonalUno.lean) y
  [reencuentro](lean/CodexBMismoNombre.lean) describen la posible fuga.
* [Vuelta27](lean/CodexBVuelta27.lean),
  [Separacion27](lean/CodexBSeparacion27.lean),
  [Cuenta27](lean/CodexBCuenta27.lean) y
  [Poda27](lean/CodexBPoda27.lean) separan árbol, vuelta y visitas.
* [Poda general](lean/CodexBPodaRecord.lean) y
  [primer récord](lean/CodexBPrimerRecord.lean) llevan al
  [algoritmo de dos cimas](lean/CodexBAlgoritmoPrecio.lean).
  El archivo define la función ejecutable y la identifica con el
  intercepto abstracto de las copias en cualquier natural.
* [V clásicas](lean/CodexBUvesDisjuntas.lean),
  [reencuentro](lean/CodexBReencuentroV.lean) y
  [mínimo combinado](lean/CodexBMenorContraejemplo.lean) siguen
  una pareja o un nombre fijo a través de techos crecientes.
* [Componentes](lean/CodexBListaCompleta.lean),
  [cambio de mínimo](lean/CodexBFronteraCiclo.lean),
  [camino sin techo](lean/CodexBCaminoReal.lean) y
  [camino con techo](lean/CodexBCorteReal.lean) conducen al
  [criterio de retorno de J](lean/CodexBCriterioJ.lean).

* [TresReglas](lean/CodexBTresReglas.lean), [DensidadTriple](lean/CodexBDensidadTriple.lean)
  y [LeyTriple](lean/CodexBLeyTriple.lean) comparan las secuencias enteras.
* [CribaPrecio](lean/CodexBCribaPrecio.lean), [ParejaPrecio](lean/CodexBParejaPrecio.lean),
  [PrimeroPrecio](lean/CodexBPrimeroPrecio.lean) y [EscalasPrecio](lean/CodexBEscalasPrecio.lean)
  identifican qué obstrucción detecta cada lista. [Cambio27](lean/CodexBCambio27.lean)
  separa los dos relevos.
* [CostoDesfase](lean/CodexBCostoDesfase.lean) y [CostoConjunto](lean/CodexBCostoConjunto.lean)
  suman los intervalos de salida. [MismaSalida](lean/CodexBMismaSalida.lean)
  y [MediaDesfase](lean/CodexBMediaDesfase.lean) dan la ley simultánea.


## Enlace con la ley de encuentro

La parte que selecciona [clases concretas](CodexBLeyClase.md#la-clase-de-cualquier-entero-positivo)
se compila aparte. Con el mismo `temporal` y `carpeta_b` del ejemplo
anterior, el archivo original de la revisión de Banthia se guarda fuera
del laboratorio. El paso largo es la compilación de los 1542 módulos
de los que depende la ley. Se usó un proceso de Lean a la vez.

```sh
rev="13d5a77337e26bec24e11c0b70c441deddf3a15c"
curl --location --fail --output "$temporal/revision.tar.gz" \
  "https://codeload.github.com/anotb/collatz-density-local/tar.gz/$rev"
cd "$HOME/trabajoB/mathlib"
lake env python3 -I -B "$carpeta_b/control/CodexBBanthia.py" \
  --archivo "$temporal/revision.tar.gz" --locales "$temporal/objetos" \
  --guardar "$temporal/externos" --trabajos 1 > "$temporal/enlace.txt"
cd "$carpeta_b"
tail -12 "$temporal/enlace.txt"
```

[El verificador externo](control/CodexBBanthia.py) coteja las 3020
huellas del [manifiesto de fase 3](../../depuracion/zorro20261213/cruce20261218/banthia/fuentes.sha256)
y también `LICENSE` y `NOTICE`. El programa compila las dependencias de
[MeetingLaw](https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Descent/Landings/MeetingLaw.lean#L38)
y guarda los objetos en el directorio temporal. Una vuelta interrumpida
puede reanudarse en el mismo equipo y directorio. Para el
[módulo de conexión](puente/CodexBClaseComun.lean) se comprueban
las consultas a axiomas y se ejecuta `leanchecker`. El
[recibo separado](evidencia/CodexBDensidadComun.txt) cubre ese enlace.
Las pruebas del directorio `lean/` siguen siendo independientes de la
descarga.


## Árboles y listas con el mismo reloj

* [Orden entero](lean/CodexBBrechaEntera.lean), [caracterización](lean/CodexBFielCopia.lean)
  y [cota de excepciones](lean/CodexBPocasV.lean) tratan todas las alturas.
* [Pérdidas](lean/CodexBPerdidasV.lean), [pies](lean/CodexBPiesPerdidos.lean),
  [recuperación](lean/CodexBRecuperaV.lean) y [capas](lean/CodexBCapasV.lean)
  siguen un mismo x.
* [Espectro](lean/CodexBEspectroV.lean) y [borde](lean/CodexBBordeV.lean)
  dan la lectura por precio inverso.
* [El ejemplo 395](lean/CodexBPar395.lean), [dos listas](lean/CodexBDobleMarca.lean),
  [un reloj](lean/CodexBRelojComun.lean) y [una V por franja](lean/CodexBFranjaComun.lean)
  separan los destinos incluso al fijar reloj, peso, bits y tritos.


## Cancelación, máximos y hojas

* [CancelarV](lean/CodexBCancelarV.lean), [CancelarTotal](lean/CodexBCancelarTotal.lean)
  y [Empaque](lean/CodexBEmpaque.lean) tratan la condición local y su límite.
* [ReglaV](lean/CodexBReglaV.lean), [ColaV](lean/CodexBColaV.lean) y
  [MedidaV](lean/CodexBMedidaV.lean) dan el control de las capas.
  [DefectoV](lean/CodexBDefectoV.lean) y [SumaSincrona](lean/CodexBSumaSincrona.lean)
  identifican los valores de la clase del 1.
* [IgualdadV](lean/CodexBIgualdadV.lean) prueba el criterio por diferencia,
  [DetectaHoja](lean/CodexBDetectaHoja.lean) una condición a plazo finito.
  [DualV](lean/CodexBDualV.lean) justifica la desigualdad de certificación.
  [TresHojas](lean/CodexBTresHojas.lean) coloca el trío en infinitos niveles.

## Avocetas

Para [R629–2160](CodexBAvocetasIndice.md) se compilaron 1532 módulos
nuevos con Lean 4.35.0-rc2 y se revisaron con LeanChecker. Las 5720
consultas nuevas `#print axioms` están incluidas en el recibo acumulado
de los cruces. Las comprobaciones de enlaces también contrastan el
índice generado con las cabeceras de los módulos.

El [cruce con los padres](combinado/README.md) añade en R2082–2160
79 módulos con 292 consultas. El recibo completo de cruces llega a
2827 módulos propios y 11532 consultas, con otros 46 auxiliares.
Las ausencias a fecha 16 de las dos colecciones de 6800 ejemplos
se contrastan fuera del núcleo. Las implicaciones de esas premisas
están en [R2144](cruces/CodexBAvocetasElPasoDeTodaSubreglaEnLosPadres.lean), [R2155](cruces/CodexBAvocetasUnaSolaExclusionParaLasCincoEnLosPadres.lean)
y [R2156](cruces/CodexBAvocetasLaCifraExcepcionalFijaLosDosRetrasos.lean).

En [R1059–1065](CodexBAvocetasTempranas.md) la estimación `Sumas` queda
explícita como hipótesis en Lean. Su deducción del teorema de Evertse
es escrita. La decisión de [R1073](CodexBAvocetasPerfiles.md)
para un peso dado no usa esa estimación.

```sh
python3 -I -B control/CodexBAvocetasIndice.py --comprobar
python3 -I -B control/CodexBControl.py --solo enlaces
python3 -I -B control/CodexBCrucesFase5.py --recibo
```

Para regenerar el índice se redirige la salida del generador sin
`--comprobar` a `CodexBAvocetasIndice.md`. Los cinco controles iniciales se
ejecutan también por separado, con los parámetros por defecto y sin
objetos de Lean. Para compararlos con la evidencia desde Bash se usa

```sh
set -eo pipefail
for nombre in Avocetas AvocetasConteos AvocetasDesfases AvocetasCuatro AvocetasDoce
do
    python3 -I -B "control/CodexB${nombre}.py" | cmp - "evidencia/CodexB${nombre}.txt"
done
```

| Control | Alcance por defecto | Evidencia |
|---|---|---|
| [Avocetas](control/CodexBAvocetas.py) | Plazos, copias, ciclos y señal de los extremos | [Tabla](evidencia/CodexBAvocetas.txt) |
| [Conteos](control/CodexBAvocetasConteos.py) | Certificados de residuos, árboles de ambos signos y adicionales | [Tabla](evidencia/CodexBAvocetasConteos.txt) |
| [Desfases](control/CodexBAvocetasDesfases.py) | Relojes tempranos, reconstrucción hasta desfase 18 y conteo por fases | [Tabla](evidencia/CodexBAvocetasDesfases.txt) |
| [Cuatro](control/CodexBAvocetasCuatro.py) | Intervalos hasta \(K=64\), residuos hasta 12, columnas literales hasta \(d=14\) y códigos hasta \(d=172\) | [Tabla](evidencia/CodexBAvocetasCuatro.txt) |
| [Doce](control/CodexBAvocetasDoce.py) | Dos pendientes desde \(K=65\) hasta 4096, llegadas por exponente y conteo de las doce familias | [Tabla](evidencia/CodexBAvocetasDoce.txt) |

El [método de búsqueda](CodexBAvocetasCuatro.md) distingue los lemas
formales de la ejecución del programa. Los nueve orígenes nuevos aparecen
desde \(K=65\). La [prueba escrita para pendientes distintas](CodexBAvocetasExponente.md)
usa un resultado externo y su conclusión entra como hipótesis en R830.

Los controles posteriores se pueden contrastar por separado con
`python3 -I -B control/CodexBAvocetasNombre.py | cmp - evidencia/CodexBAvocetasNombre.txt`,
sustituyendo `Nombre` por el nombre de la primera columna. El directo
de nueve bits reconstruye 65 536 bases y lleva varios minutos.

| Control | Alcance | Evidencia |
|---|---|---|
| [Pesos](control/CodexBAvocetasPesos.py) | Tabla de R848 y bordes | [Tabla](evidencia/CodexBAvocetasPesos.txt) |
| [Niveles](control/CodexBAvocetasNiveles.py) | Listas, plazos y propagación local | [Tabla](evidencia/CodexBAvocetasNiveles.txt) |
| [NivelUnico](control/CodexBAvocetasNivelUnico.py) | Incidencia de R889 por ventanas | [Tabla](evidencia/CodexBAvocetasNivelUnico.txt) |
| [NivelDirecto](control/CodexBAvocetasNivelDirecto.py) | Segunda eliminación, desde cero por sistema | [Tabla](evidencia/CodexBAvocetasNivelDirecto.txt) |
| [Borde](control/CodexBAvocetasBorde.py) | Tabla entera de R911 y 19 683 levantamientos | [Tabla](evidencia/CodexBAvocetasBorde.txt) |
| [Tolerancia](control/CodexBAvocetasTolerancia.py) | Plazos de R922 y contraste literal | [Tabla](evidencia/CodexBAvocetasTolerancia.txt) |
| [Siete](control/CodexBAvocetasSiete.py) | R944, R955 y las vueltas de R971–976 | [Tabla](evidencia/CodexBAvocetasSiete.txt) |
| [Parejas](control/CodexBAvocetasParejas.py) | Plazos de R966 y R986, partición y árboles | [Tabla](evidencia/CodexBAvocetasParejas.txt) |
| [Firmas](control/CodexBAvocetasFirmas.py) | Siete firmas, posiciones y parejas hasta altura 24 y bordes hasta 1024 | [Tabla](evidencia/CodexBAvocetasFirmas.txt) |
| [Rachas](control/CodexBAvocetasRachas.py) | Longitudes de 2 a 26, pesos, rotaciones y margen mínimo | [Tabla](evidencia/CodexBAvocetasRachas.txt) |
| [Veintitrés](control/CodexBAvocetasVeintitres.py) | Seis pares y seis alturas hasta 4374020 | [Tabla](evidencia/CodexBAvocetasVeintitres.txt) |
| [Tempranas](control/CodexBAvocetasTempranas.py) | Franjas hasta peso 35 y contraste por llegadas hasta 10 | [Tabla](evidencia/CodexBAvocetasTempranas.txt) |
| [Pendientes](control/CodexBAvocetasPendientes.cpp) | Descarte de pesos de 26 a cien millones | [Rangos y candidatas](evidencia/CodexBAvocetasPendientes.txt) |
| [Mínimos del reflejo](control/CodexBAvocetasMinimos.cpp) | Primer descenso o retorno hasta \(2^{32}\) | [Recorrido](evidencia/CodexBAvocetasMinimos.txt) |
| [Criba de mínimos](control/CodexBAvocetasMinimos.py) | Levantamiento de paridades hasta 32 bits y control directo hasta 19 | [Criba](evidencia/CodexBAvocetasMinimosCriba.txt) y [muestra](evidencia/CodexBAvocetasMinimosMuestra.txt) |

Los controles de las rachas usan estos parámetros desde esta carpeta.
El primero requiere NumPy. El segundo comprime las ventanas por firmas.
El tercero compara enteros completos incluso en las copias grandes.

```sh
python3 -I -B control/CodexBAvocetasFirmas.py --hasta 24 --literal 16 --bordes 25 31 32 63 64 127 128 255 256 511 512 1023 1024
python3 -I -B control/CodexBAvocetasRachas.py --hasta 26 --peso-maximo 11 --literal 16
python3 -I -B control/CodexBAvocetasVeintitres.py --literal 2 --saltos 10 100 1000
```

El [descarte de pesos](CodexBAvocetasCienMillones.md) se puede
revisar con [intervalos racionales](control/CodexBAvocetasPendientes.py)
sin repetir el barrido. La última opción añade el contraste por enteros
completos con `gmpy2`. [Salida con GMP](evidencia/CodexBAvocetasPendientesGMP.txt).
El último tramo del barrido necesita unos 1,6 GB
para la tabla. Se concatenan sólo salidas completas, en el orden indicado.

```sh
python3 -I -B control/CodexBAvocetasTempranas.py --hasta 35 --literal 10
python3 -I -B control/CodexBAvocetasPendientes.py evidencia/CodexBAvocetasPendientes.txt --hasta 100000000
python3 -I -B control/CodexBAvocetasPendientes.py evidencia/CodexBAvocetasPendientes.txt --hasta 100000000 --gmp
```

Para repetir desde cero con GCC y un directorio temporal nuevo se usa lo siguiente.

```sh
set -eu
tmp=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror control/CodexBAvocetasPendientes.cpp -o "$tmp/pendientes"
{
    "$tmp/pendientes" 26 50
    "$tmp/pendientes" 51 100000
    "$tmp/pendientes" 100001 1000000
    "$tmp/pendientes" 1000001 16777216
    "$tmp/pendientes" 16777217 100000000
} > "$tmp/pendientes.txt"
cmp "$tmp/pendientes.txt" evidencia/CodexBAvocetasPendientes.txt
```

En [R1123](CodexBAvocetasPeriodoComun.md) la comprobación de mínimos
hasta \(2^{32}\) queda como hipótesis explícita en Lean. Las dos
vías se pueden reproducir así. La segunda necesita NumPy. El núcleo
de Lean verifica directamente los controles hasta 256 y 512
para [R1124–1131](CodexBAvocetasOncePasos.md).

```sh
set -eu
tmp=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror control/CodexBAvocetasMinimos.cpp -o "$tmp/minimos"
"$tmp/minimos" 524288 20000 > "$tmp/muestra.txt"
python3 -I -B control/CodexBAvocetasMinimos.py --bits 19 --bloque 131072 --techo 20000 --literal > "$tmp/literal.txt"
cmp "$tmp/muestra.txt" "$tmp/literal.txt"
cmp "$tmp/muestra.txt" evidencia/CodexBAvocetasMinimosMuestra.txt
"$tmp/minimos" 4294967296 20000 > "$tmp/minimos.txt"
cmp "$tmp/minimos.txt" evidencia/CodexBAvocetasMinimos.txt
python3 -I -B control/CodexBAvocetasMinimos.py --bits 32 --bloque 131072 --techo 20000 > "$tmp/criba.txt"
cmp "$tmp/criba.txt" evidencia/CodexBAvocetasMinimosCriba.txt
```

R889–895 explicitan `Incidencia` como hipótesis en Lean. La verificación
de matrices es el tramo externo de [esta prueba](CodexBAvocetasNivelUnico.md).
La ruta de [R966](CodexBAvocetasParejasConErrores.md) y la de
[R986](CodexBAvocetasUnResto.md) no usan esa hipótesis. El verificador
de Parejas carga las funciones de Tolerancia sin lanzar su barrido.
Las comprobaciones de plazos son mediciones finitas. El recorrido
directo contrasta los plazos mínimos incluyendo el instante inicial.

## Cruces de Fase 5 y artículo I

La carpeta `cruces/` tiene un [control propio](control/CodexBCrucesFase5.py).
Se puede cotejar el [recibo](evidencia/CodexBCrucesFase5.txt) sin ejecutar Lean
desde la carpeta de este documento.

```sh
python3 -I -B control/CodexBCrucesFase5.py --recibo
```

Para repetir la compilación completa se usan los dos directorios de
objetos de los ejemplos anteriores. La sesión local reutilizó también
objetos de la edición del suplemento de Fase 4, tras verificar la
igualdad literal de las fuentes directas. El programa permite repetir
`--objetos` para esa situación.

```sh
cd "$HOME/trabajoB/mathlib"
lake env python3 -I -B "$carpeta_b/control/CodexBCrucesFase5.py" \
  --objetos "$temporal/objetos" --externos "$temporal/externos" \
  > "$temporal/cruces.txt"
cd "$carpeta_b"
cmp "$temporal/cruces.txt" evidencia/CodexBCrucesFase5.txt
```

* Ambas modalidades vuelven a calcular las tablas de [dos copias de V](control/CodexBCopiasV.py)
  y de [siete pasos impares](control/CodexBInversasSiete.py).
* Para [Frontera](../../depuracion/zorro20261213/victus2_20261218/lean/Frontera.lean)
  y [Series](../../depuracion/zorro20261213/victus2_20261218/lean/Series.lean)
  se cambian los nombres de los dos módulos temporales y la lista
  de importaciones. Se mantiene el cuerpo de las demostraciones.
* Para [GaoLiteral](../../depuracion/gao20260920/formal/GaoLiteral.lean)
  y sus dependencias, [la adaptación](control/CodexBGaoLocal.py) trabaja
  en memoria a partir del proyecto de Lean 4.32.2. Sustituye cuatro
  nombres retirados de las reglas del condicional y un nombre de conteo
  de conjuntos. Ajusta las tácticas en `Reloj` y `Lagartijas` y muestra los
  nombres completos de axiomas. Los enunciados se conservan. El recibo
  separa las huellas originales de las copias usadas para compilar.
* Cada módulo de este control se compila con `autoImplicit=false` y se
  revisa por separado con `leanchecker -v`. El recibo enumera las consultas
  de axiomas en orden de dependencia. Sus números cuentan comprobaciones.
  La cantidad de módulos auxiliares incluye los dos de Victus y los
  26 de la prueba del artículo I. Incluye también los nueve de la rama
  [C03](../../depuracion/zorro20261213/RamaFinal.lean). En esas copias
  se adaptan tres nombres del condicional y se añade una consulta de
  axiomas en `RamaCortes`. Se verifica la fuente de cada
  dependencia directa de las dos compilaciones previas. Para comprobar
  también los objetos previos, se ejecutan desde cero ambas secciones.

Los resultados de [R15](CodexBMitades.md) no usan la densidad de
Banthia ni la de Gao. [R16](CodexBDesfaseFranja.md) usa la de Banthia
a través del argumento de dos clases. El [reparto de los relojes](CodexBRepartoReloj.md)
emplea explícitamente ambas.
