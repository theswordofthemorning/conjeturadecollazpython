# Cuánto dura la diferencia entre dos relojes

[Inicio](README.md) · [Las dos listas](CodexBIgualdadV.md) · [Qué alcanzan las hojas](CodexBTrece.md)

Para el 27 la diferencia empieza en el paso 59 y desaparece al
llegar al 69. Para cada hoja queda **un solo intervalo**. Podría
ser vacío. Probar que todos acaban sería probar Collatz.

## Dos preguntas por hoja

Una hoja es un impar \(q\equiv3\bmod 6\). Los pasos son de T.
Al plazo d sigue activa si \(T^d q>2\).

1. Se conserva como **primera a igual fecha** si está activa y ninguna
   hoja menor ocupa el mismo sitio en d.
2. Se conserva como **sola** si está activa, no repite sitio entre 0
   y d y su camino hasta d evita los de todas las hojas menores, cada
   una observada también desde 0 hasta d. Se incluyen las ya inactivas.

Marcamos q cuando pasa la primera prueba y falla la segunda. Cada
prueba se puede perder una sola vez. Si dos destinos se igualan a
la misma fecha, seguirán iguales. Si se observa un cruce o una
repetición, seguirá en la historia. La segunda implica la primera.

**Demostrado en Lean.** [Definiciones](lean/CodexBFiltroHoja.lean) y
[estabilidad e intervalo](lean/CodexBIntervaloHoja.lean).
Una marca es permanente exactamente si q reúne tres condiciones.
Nunca llega a la raíz, es la menor hoja entre las que se le igualan
alguna vez con el mismo reloj y **no** es la hoja mínima de una
clase que escapa. La última condición admite dos casos. Hay
repetición, o hay una hoja menor que la encuentra a fechas distintas.

## El 27 y el 15

Raíz → padre 27 → su primer miembro, sin corte adicional.
En el paso 58 el 27 llega a 46. Se conoce el menor origen que
visita ese sitio, el propio 27, y no hay otra visita suya a 46.
Cualquier cruce o repetición anterior se prolongaría hasta 46.
Un paso después,
\[
 T^{59}(27)=23=T^1(15).
\]
A igual fecha el 27 aún se distingue de todas las hojas menores
hasta el paso 68 inclusive. En 69 llega al 2. Por tanto la marca
ocupa exactamente \([59,69)\). [Prueba en Lean](lean/CodexBMarca27.lean)
a partir del [precio del 27](lean/CodexBPrecio27.lean).

**Recuento exacto.** Para \(q<1024\) se siguieron los dos filtros
hasta el plazo 150. El intervalo más largo es el del 873,
\([8,93)\). Lo abre el cruce \(T^8(873)=830=T^5(327)\).
En la [tabla](evidencia/CodexBIntervalos.csv) un origen 0 señala
el corte por haber llegado a 1 o 2. El [programa](control/CodexBIntervalos.py)
contrasta cada plazo con los dos filtros y los totales independientes.

## Por qué no hace falta optimizar caminos para pasar al límite

Tomemos \(d=5n\), \(q<32^n\) y \(w(q)=3/(3q+1)\).
El peso de las primeras a igual fecha vale exactamente \(A_n\).
El peso de las solas \(S_n\) puede ser inferior al óptimo disjunto
\(B_n\). Un óptimo puede descartar una hoja menor que estorba a
varias mayores. Sin embargo, para una selección que pasa la prueba
a todos los plazos se puede sustituir cada hoja por la menor de su
clase, con ganancia o igualdad de peso. Por la
[misma reserva](CodexBMedidaV.md) las colas están controladas, de
modo que \(S_n\to B\). Así
\[
 \sum_{q<32^n\ \mathrm{marcada\ en}\ 5n}w(q)
   = A_n-S_n \longrightarrow A-B .
\]
En particular, Collatz equivale a que la suma de las marcas tienda
a cero. [Suma de filtros](lean/CodexBSumaFiltro.lean) ·
[Representantes](lean/CodexBPrimerasHojas.lean) ·
[Identidad y límite](lean/CodexBIntervaloHoja.lean).

## El control de un origen fijo

**Demostrado en Lean.** Para cada positivo x que no llega a 1 hay
una hoja de su clase que queda marcada para siempre a partir de
cierta fecha. Se puede elegir \(q\le1024x+341\). Además, **en cada
plazo** \(d\ge7\) se ve alguna marca de esa clase dentro del mismo
límite. No hace falta esperar a que se estabilice la marca elegida.

Para verlo se llega primero a una hoja \(b\le16x+5\). En el plazo d
sea z la primera hoja con su mismo destino. Si z ya está marcada
sirve. Si permanece sola se usa
\[
 T^d(64z+21)=T^{d-6}z .
\]
La menor hoja y con el destino del lado derecho tiene \(y\le64z+21\)
y está activa. Debe ser mayor que z porque z seguía sola. El cruce
con z impide que y esté sola. Así y está marcada. Para una marca
permanente se eligen mínimos entre quienes se igualan alguna vez
a fecha común y se usa la misma copia en el caso de fuga.

Por tanto, un único plazo \(d\ge7\) sin marcas hasta \(1024N+341\)
descarta cualquier contraejemplo hasta N. Y
\[
 \boxed{\quad\text{Collatz}\ \Longleftrightarrow\
 \forall N\ \exists d\ge7\ \text{sin marcas hasta }N.\quad}
\]
Esta equivalencia conserva los orígenes y su clase. La cota no
convierte el control en una mejora del coste de verificar enteros.

[Hoja fija](lean/CodexBHojaFija.lean) ·
[Cada plazo y despeje](lean/CodexBSiete.lean)

