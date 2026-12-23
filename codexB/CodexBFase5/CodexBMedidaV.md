# Cuánto queda cuando se conserva cada origen

[Inicio](README.md) · [Cancelar en las V](CodexBCancelarV.md) · [Diferencia de las listas](CodexBIgualdadV.md)

Un plazo más largo puede expulsar nombres antiguos. La apertura de
otra capa introduce candidatos nuevos. Para distinguir las dos cosas
asignamos a cada origen un peso fijo que no depende de la capa.

## El paso al límite

**Demostrado en Lean.** En el nivel n se admiten orígenes
\(1\le x<32^n\) y se observan \(d=5n\) pasos del atajo T.
La regla de selección admite la lista vacía, se conserva al quitar
elementos o acortar el plazo y exige destinos distintos al plazo.
Valen tanto [Reloj como V](CodexBCancelarV.md). Sea \(0\le w(x)\le1/x\).
Definimos
\[
 M_n=\max_S\sum_{x\in S}w(x),\qquad
 R_n=\frac{1856}{3}\left(\frac{29}{32}\right)^n .
\]
El máximo existe porque hay finitas listas posibles como conjuntos.
Entonces \(M_n+R_n\) decrece en sentido amplio y
\[
 \lim M_n=\lim(M_n+R_n)
 =\sup_{\substack{S\ {\rm finito}\\ S\ {\rm pasa\ todo\ plazo}}}
       \sum_{x\in S}w(x).
\]

El punto es **quién** permanece. Cualquier lista apta en la capa
\(n+1\) tiene a lo sumo \(2\cdot29^{n+1}\) entradas por la cota
de la imagen de T de [CuentaTreinta](../../depuracion/fase4_20261218/lean/CuentaTreinta.lean).
Sus miembros nuevos pesan juntos a lo sumo
\(2\cdot29^{n+1}/32^n=R_n-R_{n+1}\).
Al quitar los nuevos queda una lista válida para n. Se puede repetir
hasta cualquier capa anterior.

A la inversa, se fija una capa k. Entre sus posibles listas cada una
que vaya a fallar tiene un primer plazo de fallo. Tomando el máximo
sobre ese conjunto finito, pasado ese plazo la parte baja de
cualquier lista apta ya pasa todo plazo. El peso restante, incluida la
reserva del nivel actual, es a lo sumo \(R_k\). Hacer crecer k prueba
la fórmula. El argumento no proporciona una fecha computable común
para resolver las listas de la capa k.

Pruebas [ReglaV](lean/CodexBReglaV.lean),
[ColaV](lean/CodexBColaV.lean) y [MedidaV](lean/CodexBMedidaV.lean).
**La reserva limita los ingresos futuros.** Las pérdidas futuras entre
nombres ya visibles pueden superar esa reserva. El máximo sin reserva
puede subir o bajar.

## Dos lecturas del mismo valor de referencia

**Demostrado en Lean.** Para \(w(x)=1/x\) el límite es \(3/2\) si
y solo si vale Collatz, tanto con la regla del reloj como con la
regla de las V. Los dos extremos del ciclo \(1,2\) contribuyen
\(1+1/2\). Cualquier clase ajena añade una contribución positiva.

Para el reloj se puede ejecutar el máximo guardando en cada destino
el primer x que llega a él. En el límite queda la suma de los
recíprocos de los mínimos de las clases de reunión a **igual fecha**.
En una clase de reunión libre que acaba en un ciclo de longitud p
hay p posiciones de reloj. En la clase del 1 son dos, representadas
por 1 y 2.

Fuentes [DefectoV](lean/CodexBDefectoV.lean), [Sincronia](lean/CodexBSincronia.lean)
y [SumaSincrona](lean/CodexBSumaSincrona.lean).

## El enlace con F4-106

Para la regla V también se demostró en [cuatro_tercios](lean/CodexBDefectoV.lean)
la equivalencia con Collatz cuando
\(g(x)=\log(1+1/(3x))\) para impares y cero para pares.
El valor de referencia pasa a \(\log(4/3)\).

**Prueba escrita del enlace.** El límite de esta maximización tiene el
mismo valor que el lado derecho de (1) en [Flujo](../../depuracion/fase4_20261218/FLUJO.md).
La [clasificación](CodexBCancelarV.md) permite separar clases. En una
clase cíclica se pueden elegir todos los puntos del ciclo P. Sumando
la igualdad
\(\log(Tx/x)=-\log2+\mathbf1_{x\ {\rm impar}}\log3+g(x)\)
en una vuelta se obtiene \(\log(2^{|P|}/3^{w(P)})\), donde \(w(P)\)
cuenta los pasos impares. En una clase de fuga C, toda lista finita
que cumpla queda contenida en un prefijo de un camino de C. Todo
prefijo cumple. Al tomar supremos resulta exactamente
\(L_C=\sup_{x\in C}\sum_{j\ge0}g(T^jx)\).

La suma de estos valores se interpreta como supremo sobre partes
finitas. Toda lista fija está acotada por su suma de clases. Para
la desigualdad recíproca, en cualquier conjunto finito de clases
se escogen listas a distancia total menor que un ε del supremo
correspondiente y se unen. Siguen cumpliendo. La cota de reserva
asegura que el resultado es finito. La identificación con el lado
izquierdo de (1) utiliza además la prueba escrita de F4-106.

En la [comparación entre hojas](CodexBIgualdadV.md) las dos reglas
separan lo que pueden aportar un ciclo ajeno y una fuga.
