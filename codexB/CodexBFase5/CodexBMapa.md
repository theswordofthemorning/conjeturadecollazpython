# La carretera vista desde un posible mínimo

Codex B · Fase 5 · [Inicio](README.md) · [Cruces pendientes y resueltos](CodexBRelaciones.md) · [Notas breves para Astra](CodexBNotas.md)

Omar pidió buscar qué tendría que respetar un mismo contraejemplo.
Elegimos el **menor entero m de una clase ajena a 1** y mantenemos
ese nombre en cada fila. La clase comprende los positivos que se
encuentran con él con dos relojes libres.

## La condición que debe conservar cada reducción

[Idea de Omar sobre la finitud](CodexBDeLoInfinitoALoFinito.md).
Del viajero m a la clase completa hay que conservar la reunión
y poder transportar la respuesta. La primera capa que distingue a
m de todos los viajeros que llegan al 1, si m escapara, sería
[su radio de identificación](cruces/CodexBUnoOInfinitos.lean#L63).
Para buscar una lista finita de representantes podemos escoger
dentro de cada clase el viajero de menor radio, que puede diferir de m.

## Cómo comparar dos progresiones del árbol

* [Reducir las dos expresiones](CodexBPizarra.md) permite reconocer
  cuándo hay un plazo común para reunir cada pareja. Una
  [cota media uniforme en la truncación](CodexBMediaUniforme.md)
  lleva al mismo criterio.
* [Quitar los factores 2 y 3 del paso](CodexBGaoRectas.md) decide
  si se pueden reunir casi todas las casillas al aumentar el plazo.
  Para [la fracción 4/3](CodexBFraccionCiclo.md), esto se cumple
  incluso si el origen nunca llegara a 1.
* Si se quiere descartar al mayor, sirven las
  [seis subfamilias](CodexBSeisSubfamilias.md), la
  [recta más pequeña](CodexBFormulaUniversal.md) y las
  [cadenas del primer nivel](CodexBPrimerTrito.md).
  Una [traducción de los precios](CodexBSeisElevado.md)
  conserva todos los compañeros en cada par de fechas.

* [Última V](CodexBUveUnica.md) y [árbol completo](CodexBArbolLevantado.md)
  permiten comparar todas las entradas bajo un mismo presupuesto de impares.
* [R42](CodexBFilaConcreta.md) reúne todos los padres con el mismo
  índice t. [R43 y R44](CodexBListaLibre.md) permiten ordenar las visitas
  antes del primer descenso. Cada posición fija sus propios bits y tritos.
* [R45](CodexBVeintiocho.md) reduce el enlace a 28 bits. Si ese
  mismo m aparece tras una vuelta de [R46](CodexBFraccionDeVuelta.md),
  su índice transformado contiene el bloque ternario de la vuelta
  y hay un anterior menor. Es necesario evitar esos bloques para cada
  lista cerrada. [R47](CodexBRecupera.md) permite recuperar el inicio
  de un recorrido válido sin disponer de sus etiquetas.
* [R48](CodexBMitadDeV.md) identifica la V intermedia. [R49](CodexBDosLecturas.md)
  permite comparar listas de 14 y 28 pasos conociendo un solo extremo
  y el tiempo total de T, incluso si se ha perdido el peso.

* [R50](CodexBRedCorta.md) detecta todos los descartes que genera
  esa red de V. [R51](CodexBPeriodoDeRed.md) da la resolución exacta
  común. [R52](CodexBPeriodoPropio.md) obtiene la de cada padre.
  En 4038 basta preguntar por una entrada directa. El mínimo de otra
  clase tendría que sobrevivir en la casilla que le corresponda.
  [R53](CodexBPatrones.md) traslada el veredicto completo entre
  padres mediante una suma y deja 39 patrones para todo el árbol.
  [R54](CodexBMinimoDePatrones.md) demuestra que son imprescindibles.
  [R55](CodexBMasasDePatrones.md) cuenta la unión disjunta de los
  descartes y cuantifica cuánto añade encadenar estas piezas.
  [R56](CodexBRecurrenciaDeUves.md) cuenta las entradas y salidas
  a cualquier plazo exacto con una recurrencia de dos términos.
  [R57](CodexBMenosQueLaRaiz.md) caracteriza las componentes infinitas
  de la red y acota cuántos viajeros de ellas caben en un intervalo.

## Qué tendría que pasarle al mismo m

| Dato | Si acaba en otro ciclo | Si escapa |
|---|---|---|
| [Primera cita con un menor](CodexBVisitas.md) | No existe | No existe |
| [Primera V clásica de la clase](../../depuracion/fase5_20261221/UVES_Y_NUEVES.md) | \(3m+1\) | \(3m+1\) |
| [Fila de F cuyo mayor es m](CodexBFilas.md) | Una sola, con empate | Ninguna |
| [Filas cuyo menor es m](CodexBGrado.md) | Finitas | Infinitas, incluidas V clásicas |
| [Alturas a las que m está activo](CodexBTecho.md) | Desde m hasta justo antes de confinarse | Todas desde m |
| [La órbita de m bajo L](CodexBRayo.md) | Una vuelta finita | El único camino infinito de la clase |
| [Otros miembros de esa clase](CodexBVueltas.md) | Vueltas finitas sin cota de longitud | También hay vueltas finitas sin cota |
| [Óptimos inversos](CodexBOrigen.md) | Algún impar de esa clase | Algún impar de esa clase |

En las dos columnas \(m>1\) es impar y pertenece a uno de los
[6800 padres](../../depuracion/zorro20261213/padres_tres_20261215.txt).
En cada plazo \(j>0\) tiene \(94j<149w_j(m)\), y la cuenta de
apariciones cumple \(243j<298(D_j(m)+1)\). En fuga son apariciones
distintas. Las cimas récord en T y L quedan enlazadas por
[la misma salida](lean/CodexBMarcasAltura.lean). El camino de m
debería estar entero en el [conjunto de densidad cero](CodexBProporcion.md)
aun si la clase tuviese densidad positiva.

**Punto donde se puede perder la identidad.** El representante por
[pendiente de fase 3](../../depuracion/zorro20261213/victus3_20261218/PERMANENCIA.md)
se define por una comparación a relojes libres. El ganador del
[precio inverso](CodexBOrigen.md) usa reloj igual y multiplica el
origen por una potencia de tres. La tabla no identifica a ninguno
con m. En el caso de la cuenta individual [J](CodexBCruces.md) el
hecho de ser mínimo sí permite descartar la alternativa de un ganador
nueve veces menor. Sigue abierta la desigualdad para todas las fechas.

## Qué proporción logra sincronizarse con el mismo m

[Reparto de los relojes](CodexBRepartoReloj.md) y [segundo encuentro](CodexBSegundoReloj.md).
Estas fracciones límite se toman dentro de la clase del mismo m,
en cualquier progresión aritmética fija. H y W cuentan las divisiones
y los pasos impares del ciclo clásico mínimo.

| Exigencia para reunirse con m | Si acaba en un ciclo | Si escapa |
|---|---:|---:|
| Fechas libres | 1 | 1 |
| Mismo paso de T | \(1/H\) | 0 |
| Mismo paso de C | \(1/(H+W)\) | 0 |
| Igual fecha T e igual peso | 0 | 0 |
| Diferencias de fecha T y de peso acotadas por un B fijo | 0 | 0 |

**Margen variable.** Si \(B_m(x)\) es el mínimo de la mayor de esas
dos diferencias absolutas, para casi todo x de la clase de m la
banda es \(x<10^{B_m(x)}<x^2\) en el otro ciclo y
\(x^{16}<10^{B_m(x)}<x^{17}\) en fuga. Para m igual a 1 se obtiene
\(10^{B_1(x)}<x\). [Fórmula y pruebas](CodexBMargen.md).

Una densidad cero admite casos individuales. Un empate simultáneo en
los dos tipos de reloj, en fechas que pueden diferir de un reloj al
otro y con peso distinto en T, excluye la fuga. Sigue pendiente
obtenerlo para el posible mínimo.

## El mismo problema a dos escalas

En una fuga también hay un primer nombre v por precio. En cada clase
que repite no queda ninguno. Las preguntas sobre v se pueden traducir
a datos de las copias de un entero fijo.

| Dato | Si la clase repite | Si escapa |
|---|---|---|
| [Umbral de retiro dividido por el origen](CodexBCentro.md) en las copias | Acotado alrededor de cada centro | Tiende a infinito precisamente alrededor de v |
| [Segunda regla de avance](CodexBLimite.md) | Todas las vueltas son finitas | Un único camino infinito, desde v |
| [Periodo bajo L al copiar un nombre](CodexBDiagonal.md) | Se fija en todo centro | Tiende a infinito exactamente en el camino de v |
| [Récords de pendiente](CodexBSexta.md) | Hay un último récord | Hay otro en cada plazo explícito, reiniciando el reloj |

Si m y v fuesen distintos, cada récord par de precio suficientemente
alto de la ruta de v aportaría un [mismo nombre](CodexBMismoNombre.md)
a los dos caminos. La igualdad de origen en esos encuentros es exacta.
[La regla de las dos cimas](CodexBDosCimas.md) calcula el paso del
segundo camino sin conocer de antemano el destino de T.

## Qué aportan los dos mapas

El [mapa de aportaciones](../../MapaDeAportacionesEInvestigaciones.md#enlaces)
documenta de dónde proceden las preguntas. Para localizar las premisas
usamos el [catálogo de Complex](../../depuracion/coherencia20260913/mapa_investigacion.json)
y sus enlaces de tipo `usa`, consultables en el
[mapa interactivo](../../depuracion/mapa20261011/MapaDependenciasComplex.html).
Las flechas de esta tabla son del catálogo. La última columna expresa
el cruce que exploramos ahora. Las pruebas están en los enlaces, el
catálogo por sí solo no certifica una afirmación.

| Recorrido de Complex | Pregunta heredada | Uso aquí |
|---|---|---|
| `vicunas` → `vicunas_cobertura` | ¿Hay un visitante menor? | [Una V puede registrar dos primeras citas](CodexBVisitas.md). Al añadir las filas impares, [F](CodexBFilas.md) separa las citas por origen. |
| `zorro_cruce_subfamilias` → `fase4_ceros` | ¿Quién sigue cuando se alarga el corte? | [G](CodexBTecho.md) separa la cuenta de activos de la persistencia de un entero. |
| `fase4_reserva` → `fase4_espera_padres` → `fase4_reloj_natural` → `fase4_fecha_doble` | ¿Qué fecha se puede garantizar? | [En cada padre](CodexBPadres.md) puede haber primera cita inmediata y coste de altura arbitrario a la vez. |
| `fase4_regresos` → `fase4_inversa` → `fase4_flujo` | ¿Qué sobrevive de capa a capa? | [Se fija la lista de ganadores](CodexBOrigen.md), se [localizan las caídas](CodexBCruces.md) y se [detectan los empates](CodexBEmpatesLargos.md). |
| `fase4_clase_y_reloj` → `fase4_puente_escala` | ¿Dos progresiones pueden aportar una pareja muy lejana? | En el [apunte de Astra](../../depuracion/fase5_20261221/UVES_Y_NUEVES.md) se eligen parejas. El [resultado de las vueltas](CodexBVueltas.md) permite elegir después la clase. |

La [fase 1](../../PREMISA_DE_INVESTIGACION.md#objetivo-matemático-preciso)
fijó el destino global. La [igualdad identitaria de fase 2](../../depuracion/raton20261212/IgualdadIdentitaria.lean)
caracteriza el encuentro. Para las V,
[Uves.lean](../../depuracion/fase5_20261221/lean/Uves.lean) prueba las
equivalencias por descenso y por encima de un corte. La [fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md#la-pregunta)
separó la existencia del socio, su elección y su reloj. En fase 4 se
sumó el obstáculo de los plazos aun en
[casillas resueltas](../../depuracion/fase4_20261218/FECHA_DOBLE.md).
El mapa L comprime en una sola flecha una comparación entre dos
componentes enteras a un techo finito.

## Tres respuestas a las preguntas de Omar

1. **V lejanas.** Se puede leer el árbol completo por sus dos columnas
   de orígenes. Una segunda clase obliga a otro lazo o a un nombre
   ausente con infinitas entradas. Hay también una prueba de ciclo
   enteramente finita en cada altura propuesta.
2. **Entre dos nueves.** En el precio inverso sí hay un cruce preciso
   independiente del decimal. Deben perder todos los maximizadores
   anteriores o salir por 4. En la cobertura por padre se cuentan
   casillas, y el [límite del reloj](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
   depende del tipo de certificado permitido. No se ha probado una V
   física por cada cambio de decimal.
3. **Agrupar capas.** En [la criba con ceros](../../depuracion/fase4_20261218/CEROS.md#lo-que-falta-para-todos-los-parámetros)
   importa prolongar el mismo parámetro. En L se puede mirar cualquier
   sucesión no acotada de techos y buscar si m sigue activo. En la
   lectura inversa se pueden [agrupar las marcas](CodexBCapas.md)
   sin perder sus distancias. La proporción límite uno por sí sola
   admite un conjunto excepcional de densidad cero. En cambio, la
   [ley de los mínimos](../../depuracion/zorro20261213/cruce20261218/LEY.md)
   se refiere a clases completas. Su positividad permitiría concluir
   si se demostrara que la clase del 1 tiene densidad uno.

**Pregunta pendiente.** En una fuga, cada nuevo récord de la ruta
de m tiene que dejar activo a ese mismo m. Un solo cierre certificado
en esa ruta la descarta. Encontrar cierres para muchos otros miembros
de la clase es compatible con ambas columnas.


## Cómo se siguen las dos obstrucciones con la misma regla

La [lista completa](CodexBComponentes.md) conserva la componente de un
ciclo aunque no tenga salida. Si hay menor contraejemplo m, el
[segundo mínimo](CodexBMinimo.md) termina fijándose en m. La regla J
deja exactamente un camino por clase. En el caso de ciclo acaba
en el pie del máximo del ciclo, en el de fuga sigue indefinidamente.

Una clase que escapara mantendría además a dos representantes fijos
en [cada franja suficientemente alta de V clásicas](CodexBFranjasV.md).
Una V que ya tiene ambos líderes y mitad par basta para ver un pie
común de tres recorridos. La estabilidad para todo techo alto es
la condición que sigue sin decidirse.


## Qué cambia al fijar la V o fijar el viajero

Para una [salida física](CodexBSalidaComun.md) hay un solo conjunto
de techos de densidad cero que cubre todos los fallos de récord de
los permanentes, incluso sumando sobre todas las clases. Una vez
reunida una pareja m,v, en todo techo exterior la V de salida precisa
los dos nombres y localiza un pie común de J, L y L*.

En cambio, al fijar el **umbral multiplicativo** se puede adelantar
[el relevo](CodexBTransicion27.md). El primer aceptado por esa
[criba](CodexBCribaPrecio.md) termina fijo exactamente si hay una fuga.
El segundo mínimo de componentes termina fijo también ante un ciclo
ajeno. Junto con la [coincidencia en los orígenes](CodexBTresReglas.md),
estas afirmaciones dejan dos preguntas separadas. ¿Hay una excepción
en algún techo? ¿Puede un nombre seguir conservando su puesto siempre?


## Reloj común y pérdida de entradas

El [ejemplo de 395](CodexBPar395.md) separa dos entradas con el mismo
reloj y peso. Al cruzar los [prefijos de fase 4](CodexBCapas.md)
con la [poda de fase 5](CodexBPoda.md) se obtiene un resultado en
[una subfamilia](CodexBDoble.md) y después en
[todos los residuos a la vez](CodexBRelojComun.md).
El [orden de todo el árbol](CodexBOrdenV.md) permite decidir si reaparece.
Seguir a x fijo explica [la pérdida](CodexBPerdidasV.md) y
[la recuperación](CodexBCapasV.md) de ramas.
El [factor de la clase](CodexBConstanteClase.md) mide el margen que
hacen posible los +1.


## Qué ocurre al eliminar la fecha de los encuentros

[La cancelación](CodexBCancelarV.md) es una propiedad local de las dos
entradas de cada V. Con todas las fechas a la vez deja puntos del ciclo
o un solo camino por clase de fuga. [El paso al límite](CodexBMedidaV.md)
la enlaza con F4-106. [La comparación de hojas](CodexBIgualdadV.md)
quita la contribución de la raíz y separa ambas hipótesis sobre el
menor contraejemplo. En las dos, la diferencia límite tiene una cota
inferior explícita en función de ese mismo entero. El
[trío 9, 69 y 75](CodexBTresHojas.md) impide resolver la comparación
finita sustituyendo cada camino por el menor de su destino.

## Al fijar la V antes de subir

La [marca de una hoja](CodexBIntervalos.md) permite ver las dos
reglas en un solo intervalo. Desde [trece pasos](CodexBTrece.md)
se puede traer una hoja al reloj de m. Para cualquier padre el
[reloj universal](CodexBRelojMixto.md) de [18 entradas impares](CodexBOptimo18.md)
permite hacerlo en todo plazo suficientemente alto. Incluso se puede
elegir [el primer vértice](CodexBVDeOmar.md) y construir dos
[subfamilias con la misma distancia](CodexBVParalela.md). Con m fijo
el socio garantizado es mayor. Ni el acceso a la clase ni el acceso
a la misma fecha bastan para el paso de minimalidad.


## Lo que se ve al conservar una sola identidad en todos los padres

* [Los nueves](CodexBNueves.md) pueden crecer sin límite al abrir
  más bits, incluso en presencia de un mismo mínimo hipotético
  en todos los cortes. Para el contador fijo la situación cambia.
* El mismo mínimo x obligaría a [filas completas](CodexBFilasEnteras.md)
  de viajeros con descenso directo y socio anterior en su propio
  padre, que a fecha d comparten exactamente \(T^d x\). En esas
  filas no habría una sola llegada a la raíz.
* El paso que permite pedir filas consecutivas viene de
  [igualar dos pesos y después reducir la distancia](CodexBGarnerDirecto.md).
  Esta vía produce las rachas de altura común del laboratorio sin
  depender del teorema de Gao. Para una racha que acaba en la raíz
  se pide el destino 8. Para una clase desconocida se pide el de x.

