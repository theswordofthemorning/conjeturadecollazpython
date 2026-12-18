# Victus3 · De un encuentro en la red a un padre entero

18 de diciembre de 2026 · [Paquete 1](../victus_20261218/INFORME.md) · [Paquete 2](../victus2_20261218/INFORME.md) · [Control local](comprobar.sh)

**Siguen abiertos los 6800 padres.** El de 212383 ocupa el lugar 2453 en la lista ordenada de las 6800 progresiones restantes, entre 589824 iniciales. El paso a 6799 exige dar a **cada** miembro de una de ellas un socio positivo menor en su misma clase. El socio puede depender del miembro. La versión que exige reunir a todo el padre de 212383 con su base ya [equivale a Collatz](../RED_BASE.md).

Usamos T en positivos, mitad para el par y (3x+1)/2 para el impar, incluso después de pasar por 1. Reunión significa alcanzar un sitio común a dos fechas independientes. Se escribe P(t)=212383+589824t para t entero ≥0, X(t)=T¹⁶(P(t))=574085+1594323t. Un voto de G59 corresponde a un índice t.

## Comparar el primer encuentro y su coste en pasos impares

La [masa de primeras visitas](PRIMERAS.md) permite aislar en [tres límites](DESFASE_IMPAR.md) la existencia de mínimos en el padre y distinguir los que entran en ciclos de los que escapan. En [1280 casos](CONTROL_PRIMERAS.md), ampliar el plazo del visitante cambia 322 respuestas. Para comparar los padres fijamos primero el mapa y los dos relojes.

* Para el mapa entre impares se certificó la [primera fecha](FECHA_IMPAR.md) por padre bajo el cupo allí definido. Para T y cada sitio de 1 a 16 se obtuvo el [mínimo de impares adicionales](ADELANTO_IMPAR.md) y todos los índices que lo alcanzan. El piloto da cuatro y sólo la clase t≡4 módulo 9.
* Con T, si dos impares adicionales no alcanzan, [un único candidato](REDONDEO_CUATRO.md) decide si cuatro bastan hasta el paso 62. Hasta el 32 se calcula sólo con n. En P la clase t≡4 sigue siendo la única que aporta fuera de dos hasta el paso 116 incluido.
* [Siete fórmulas](FORMULAS_CUATRO.md) certifican 4811 progresiones en 262 padres entre 17 y 30. En 248743 aparece un segundo resto a la fecha 26. La posibilidad de repartir así la tarea entre dos restos depende del padre.

## C · Qué medir para retirar el padre

En la [red de listas de 60 sitios desde X](MASA_G59.md) se puede dejar crecer el corte N y mirar el componente pendiente de mayor tamaño. **El padre se retira si y sólo si ese tamaño dividido por N tiene límite inferior cero.** La prueba escrita da el límite exacto en función de las densidades de clases y de una constante de la red. Permite medir los 6800 padres a partir de la misma red y separar ciclos de trayectorias sin repetición. Se usa la cobertura de unidades en 58, el descenso controlado y la densidad común en progresiones. En [Lean](lean/Corte.lean) se comprueba la descripción por trayectorias detenidas, la unicidad de la salida y la lista de posibles entradas tempranas.

### Qué parte del pendiente procede de cortar la red

En [Ley de grupos](LEY_GRUPOS.md) se obtiene el equivalente Cₐ N/g² para el número de componentes de al menos g votos cuyo mínimo visible cae en el padre a, con g→∞ en el rango indicado allí. Las 6800 constantes son positivas. Para los pendientes vale la del piloto. En la fracción de **votos** se toma primero el límite en N y después se estudia g grande. Aparecen dos términos,

    κ · masa de las clases de mínimo en P + 2 C₂₁₂₃₈₃/g + o(1/g).

El segundo aparece aun si se resuelve Collatz. Para retirar el padre hace falta anular el primero. Se desconoce si el mayor componente pendiente es o(N).

La [prueba de alturas](ALTURAS.md) muestra que cada padre ofrece subidas arbitrariamente grandes antes de reunirse con un menor. Usa una [ley de paridades inclinada](INCLINACION.md). Su población superviviente también describe la [fuente del mejor precio inverso](FUENTE_GANADORA.md). Los [primeros cruces](CILINDROS.md), la [estimación de la otra rama](RAMA_LATERAL.md) y el [peso de las entradas](PESO_FUENTE.md) permiten contar [grupos transitorios](FRAGMENTOS.md). Se usan [cifras adicionales](TRITS_EXTRA.md) al exigir el resto de la fuente, la [cuenta de entradas](ENTRADAS.md) y el [paso a intervalos de enteros](INTERVALO_GRUPOS.md). Los [controles](CONTROL_ALTURAS.md) delimitan los tramos con Lean y los cálculos exactos. Las pruebas de los límites son escritas y utilizan resultados analíticos externos.

El [ensayo de sensibilidad de Victus2](../victus2_20261218/INFORME.md) muestra por qué una prueba mediante marcas que ignore el paso de un entero pequeño fijo puede perder información decisiva.

## B · Qué cubre una identidad

El relevo conserva una pareja pendiente al corte N=2²⁰. En [Pareja.lean](lean/Pareja.lean) se comprueban tres identidades para todo v natural.

    T⁴⁰ X(911361+2⁴⁰v) = X(8670+3²¹v)
    T⁴⁰ P(911361+2²⁴v) = 5113986463+3²³v
    T⁹⁰ P(8670+2⁷⁴v)   = T(4323945631+2·3⁵⁸v)

La primera es una arista. Las dos últimas dan socios menores para dos subfamilias. En la segunda, v=0 da P(8670). En la tercera, los 90 pasos desde P corresponden a 74 desde X.

Ampliamos los [16 cortes de G59 a 18](evidencia/G59_extendido.csv). Ya en 2²³ aparece un valor de 48977602533400995467, superior al máximo sin signo de 64 bits. A 2²⁴ se obtiene lo siguiente.

| Magnitud | Valor |
|---|---:|
| Índices sin caída individual visible | 147015 |
| Índices sin caída ni inversa impar menor visible | 118676 |
| Componentes pendientes | 118653 |
| Votos en ellos | 118675 |
| Pares y tríos pendientes | 18 y 2 |
| Máximo tamaño pendiente | 3 |

Para cada uno de esos 118676 índices a se prolongó el ensayo individual hasta su primer sitio y=TʲX(a) que da una caída o una inversa impar menor. Resultó 60≤j≤327. Sea w el número de pasos impares hasta ese sitio y e=0 en caso de caída, e=1 en el de inversa. En t=a+2ʲv el nuevo sitio vale y+3^(13+w)v. El socio correspondiente crece en 2ᵉ3^(13+w−e) por unidad de v, menos que 589824·2ʲ. Su resto y paridad requeridos se conservan. Por tanto la desigualdad en v=0 basta. Las progresiones son disjuntas pues a<2²⁴ y j≥60. Se guardan [testigos de las aristas](evidencia/aristas.csv), [raíces de grupos](evidencia/raices.csv), [histograma](evidencia/histograma.csv), [huella y pesos](evidencia/ramas.txt).

Hay 29972 casos de inversa fuera del perfil binario. Al cruzarlos con la criba anterior del padre a 8192, la [ganancia neta](evidencia/ganancia.txt) es 2,84561·10⁻¹⁴² del padre. El [método de pendientes](PRECIOS.md) captura de una sola vez estas reglas y más. Las densidades que siguen son relativas a t en el padre, con redondeo.

| Ensayo al horizonte 8192 desde P | Densidad que queda sin certificar |
|---|---:|
| Perfil previo, IPP y descenso por pendiente | 2,65292451·10⁻¹²⁸ |
| Perfil y hasta tres impares inversos | 2,12783857·10⁻¹²⁸ |
| Perfil y hasta seis impares inversos | 1,96516537·10⁻¹²⁸ |

La [mejora de 25,924565 %](evidencia/revision.txt) se mide sobre la primera fila. Ninguno de estos restos cuenta contraejemplos. Para **todos los padres** con igual peso, comparando sólo caída por pendiente frente a permitir también tres pasos impares inversos, la [mejora del promedio](evidencia/padres8192.txt) es 20,71527 %. Mejoran las 53 clases de estados, entre 16,29478 % y 39,73481 % de cada resto. Entre ellos hay 160 padres con el mismo estado que 212383. El criterio de pendiente a 8192 está en Lean desde 2²⁶, y para el piloto también debajo de ese borde. Los conteos de densidad son externos.

## A · Por qué se necesitan fechas variables

El [argumento de plazo](PLAZO.md) y el de [fecha individual](ATOMOS.md) construyen en **cada padre** ejemplos tardíos aun con reloj libre para los socios. La frecuencia tiene el mismo orden que la supervivencia sin caída. Se da incluso un visitante único con dos, tres o cuatro pasos en la primera reunión. La prueba escrita combina la [selección de palabras](PUENTES.md), el [desfase de dos trayectorias](SESGO.md) y una cota previa de niveles. La [formalización parcial](CONTROL_PLAZO.md) verifica referencias enteras y transferencias.

Ejemplo de la [fecha 37](PILOTO37.md) en todo t=62+2²¹v del piloto. El socio es 33592851+1129718145924v. En esa progresión se acota entre 76,1359 % y 79,2729 % la frecuencia de que sea la primera reunión y sea único. La identidad de reunión vale en el **100 % de esta progresión**, que es 2⁻²¹ del padre. Ya está incluida en la comparación de pendientes.

## Qué distingue al piloto de los demás

En la [comparación de los diez](CIFRAS.md) se mantuvo el ensayo binario del corte 30 y se permitió **cualquier plazo** del visitante en el corte 16. Para todos los plazos, la proporción pendiente en 212383 es estrictamente menor que en cada uno de los otros nueve. Por separado, el paso 16 favorece a los otros nueve a partir de 24 cifras. El orden conjunto se demuestra con cotas de los caminos exclusivos de cada padre.

* [Clases por palabra](CLASES.md). Hasta nueve impares del visitante hay 1570 padres indistinguibles del piloto en la criba estricta. Con diez quedan veinte. Una identidad al paso 23 cubre una progresión en cada uno.
* [Cuatro formas](SIETE.md). Tras eliminar los solapes directos del paso 16 y hasta seis cifras del 30 aportan progresiones en 628 padres. Se comprueban en Lean las listas de 4175 visitantes y 728 prefijos de sincronización, además de las 355 parejas de congruencias del piloto.
* [Cruce fino](CRUCE30.md). Permitir 14 cifras de t en 30 y [24 en 16](CIFRAS.md#6-aplicación-distinta-al-cruce-fino-del-piloto) reduce a 1,94008804744·10⁻¹²⁸ el residuo del filtro a horizonte 8192 y seis impares. El [archivo de fracciones](evidencia/combinado24.csv) cuenta sin solapamiento. Las [214 filas de ejemplo](evidencia/testigos24.csv) se comprueban como identidades para todo el parámetro libre.

## Qué se transfiere y qué falta

La [prueba de permanencia](PERMANENCIA.md) sitúa en los 6800 padres al representante de precio de cada hipotética clase sin repetición. Lean separa dos obligaciones, excluir esos representantes y descartar los ciclos ajenos a 1. Retirar un padre aislado pide eliminar todos sus mínimos físicos, que podrían diferir de los representantes de precio.

Las siguientes pruebas son escritas, sujetas a revisión. Las estimaciones de densidad dejan abierta la posibilidad de excepciones individuales.

* [Perfil](PERFIL.md), [renovación](RENOVACION.md), [separación](SEPARACION.md) y [saltos](SALTOS.md) distinguen el factor propio de cada padre de la oscilación compartida de la demora. Los [intervalos para cribas con corte](FACTORES.md) sí permiten encerrar algunos cocientes límite.
* [Impares del socio](RELOJ_SOCIO.md) y [cifras de origen](EXCESO.md) dan dos controles diferentes de lo que cuesta limitar al visitante. Para el exceso de L pasos sobre el reloj del origen la pérdida tiene orden F(t)F(L), uniformemente en t≥16 y L≥0.
* [Ventana](VENTANA.md) y [última salida](ULTIMA_SALIDA.md) conectan esas densidades con enteros hasta X. El control de [bloques altos](BLOQUES_ALTOS.md) permite [extender el plazo](DESFASE.md) algo más allá de log₂X.

## Reproducción

Desde esta carpeta, comprobar las huellas mediante `sha256sum -c --quiet SHA256SUMS`. El [script](comprobar.sh) usa temporales y coteja las salidas con las guardadas. Python 3 sin optimización, g++ con C++17 y, según el modo, Lean 4.32.2, OpenMP o GMP.

* `bash comprobar.sh integridad` reconstruye las tablas del [piloto](../victus_20261218/controles/piloto.py) y compara las huellas y los 18 cortes G59 con Python.
* `bash comprobar.sh local` contrasta las tablas y los controles cortos. Incluye los [axiomas](evidencia/axiomas.txt), los [axiomas de plazos](evidencia/axiomas_plazo.txt), el [contraste por todos los sitios](evidencia/sitios.txt) y la [búsqueda por último impar](evidencia/ultimo_impar.txt) de las dos entradas de 756994904050345 en 58 y ninguna antes.
* `bash comprobar.sh redes` repite la [cobertura](control/cobertura.cpp), los [39 cortes M y G59](control/redes.cpp) y los alzamientos. Compara las [huellas](evidencia/redes.sha256) de las tablas regeneradas y [contrasta](control/verificar_redes.py) las 265200 filas por padre. Usa varios GiB.
* `bash comprobar.sh plazos` repite el censo bajo 2²⁹ y el contraste por propagación del menor visitante.
* `bash comprobar.sh criba` reconstruye los conteos enteros de 8192 por sufijos. `bash comprobar.sh gmp` los contrasta en el piloto con la propagación en sentido contrario. Este último tarda bastante más. Admite GMP_PREFIX para una instalación local con bibliotecas estáticas.
* `bash comprobar.sh permanencia` comprueba la reducción formal con Mathlib y los antecedentes de Perdices. `clases` y `altura` contrastan la clasificación y los intervalos. `ventana` prueba la etiqueta y cuenta las octavas.
* `cruce30` vuelve a contar los cinco estados de sitio. `siete` contrasta las cuatro reglas, sus testigos en Lean y el descuento. `exceso` vuelve a contar las 24 cifras en dos sentidos, proyecta y compara. `comparar` basta para recalcular las cotas del orden con las tablas guardadas. `gmp30` recompone los cruces de 14 y 24 cifras a largo plazo.
* `bash comprobar.sh primeras` verifica las identidades de pesos, las pruebas de primera fecha y sus controles. `bash comprobar.sh adelanto` verifica los mínimos de los 108800 pares. `bash comprobar.sh cuatro` contrasta las reglas de redondeo, reconstruye los listados de progresiones y verifica los testigos.
* `bash comprobar.sh todo` encadena todos los controles.

Los controles usan los datos y las fuentes del repositorio. Las pruebas de Lean del segundo paquete usan [otra versión](../victus2_20261218/INFORME.md#a--controles-y-alcance-de-los-porcentajes) por la dependencia de Banthia.
