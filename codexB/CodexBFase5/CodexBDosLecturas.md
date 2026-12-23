# R49 · Un solo extremo identifica toda la relación

Codex B · [Inicio](README.md) · [El corte intermedio](CodexBMitadDeV.md) · [El lector](control/CodexBCatorce.py)

**Demostrado en Lean.** Tomar dos listas de enlaces de 14 y 28
de [R48](CodexBMitadDeV.md) con igual duración total en pasos de T.
Cada lista especifica el padre de entrada y el de salida de cada
pieza. Si tienen en común **un solo viajero inicial o un solo
viajero final**, emparejan a los mismos enteros en todas las filas.

En concreto, una vez recibido el valor de la última V y la duración
en T, se puede decidir si existe un recorrido y recuperar su origen.
También se recuperan el peso y todas las etiquetas de la lista
abierta. Puede haber distintas maneras de escribir este recorrido.

La demostración usa sólo las dos piezas siguientes entre viajeros
de los 6800 padres. Ambas exigen \(T^d x=V(y)=3y+1\).

| d | Requisito adicional |
|---:|---|
| 14 | Ninguno |
| 28 | \(T^{16}x\bmod4096=q_{y\bmod9}\) con las [cinco puertas de R45](CodexBVeintiocho.md) |

El salto de 15 de R45 queda fuera de esta combinación. [R47](CodexBRecupera.md)
sigue disponible para sus dos reglas, con el total de tritos como
dato adicional.

## Qué significa la igualdad

Abrir cada pieza de 28 que tenga casilla en la tabla de R48. Cada
una se sustituye por dos de 14. La operación conserva los dos
extremos, la duración y el coste ternario H. Denotemos por N la
duración total dividida por 14.

* Si una lista no vacía admite un recorrido entre r y s, hay
  \(u<2^{14N}\) y \(v<3^H\) tales que **todas y sólo** sus parejas
  de extremos son
  \[
  P_r(u+2^{14N}n),\qquad P_s(v+3^H n),\quad n\ge0.
  \]
  En el árbol son 14N bits bajo el primer padre y H tritos bajo
  el último. En una posición intermedia se fijan los bits del
  tramo posterior y los tritos del anterior.
* Para igual N, dos listas abiertas distintas tienen dominios
  disjuntos e imágenes disjuntas. Por tanto, una sola coincidencia
  en cualquiera de los extremos certifica que la lista abierta,
  u, v y H coinciden. Si la lista es no vacía, el primer viajero
  es menor que el último y éste queda descartado como mínimo.
* Cada enlace conserva el camino desde la V siguiente. Por
  inducción \(T^{14N}x=V(z)\) para el último viajero z, si \(N>0\).
  El número de pasos clásicos de x hasta esa V es \(14N+H+1\).

[Definiciones y apertura](cruces/CodexBTextoDeUves.lean) ·
[Filas exactas y descarte](cruces/CodexBFilasDeLectura.lean) ·
[Coste](cruces/CodexBPrecioDeLectura.lean) ·
[Teorema de los dos sentidos](cruces/CodexBExtremosUnicos.lean).

## Hacia adelante

Una vez abierta la lista hay, a lo sumo, una pieza posible desde
cada viajero. Si hay una de 14, queda determinada por
\((T^{14}x-1)/3\). Cualquier otra de 28 desde ese mismo x tendría
que abrirse por R48. Si sólo hay una de 28, la determina
\((T^{28}x-1)/3\) comprobando su puerta. Se repite el argumento.
[Unicidad desde el origen](cruces/CodexBLecturaUnica.lean).

## Desde la última V

La inversa de 14 es única cuando existe. Dos candidatos tendrían
el mismo valor después de 16 pasos de T y ahí vale la
[inyectividad sobre la unión de los padres](cruces/CodexBNudoDeV.lean).
La [inversa de 28](cruces/CodexBNudoCorto.lean) utiliza además su puerta.
En ambos casos se puede calcular la inversa con divisiones y restos.

La dificultad surge si z admite a la vez una pieza abierta de
28 desde x y otra de 14 desde y. En ese caso se cumple lo siguiente.

**Si y tiene algún antecesor, debe llegar en 28 y x no tiene ninguno.**
Aquí un antecesor es el origen de una de estas piezas. El enunciado
no se refiere a todos los predecesores de Collatz.

De ahí sale el lector. Con 14 o 28 pasos restantes se toma, entre
las dos alternativas, la de ese tamaño. Con más pasos, a lo sumo
una de las dos admite prolongación. Si no se puede consumir el
tiempo exacto se rechaza la entrada. Por eso no hace falta explorar
un árbol de posibles listas. El número de búsquedas de una pieza
es lineal en N. El coste en bits de cada división depende del tamaño
de los viajeros.

## La bifurcación, paso a paso

Escribir \(G=T^{16}x\). Si los dos enlaces llegan a la última V,
la comparación módulo \(3^8\) y \(3^9\) deja dos posibilidades
\[
  4G=3V(y)+2,\qquad 4G=9V(y)+14.
\]
La primera viene de \(G=T^2y\). La segunda corresponde a la
puerta 3455 con \(y\bmod65536=33279\).
Se obtiene comparando \(T^{14}y\) con el sufijo de doce pasos
de G. La cabecera 19739 que podría confundirse con 33279 obligaría
a que G fuese divisible por tres, imposible tras el primer impar.

Si a y llega otra pieza, el resto de \(V(y)\) pertenece a una
lista finita. La de 14 se toma módulo \(3^9\) y la de 28 módulo
\(3^8\). La primera ecuación obliga entonces a
\(T^{14}x\equiv2\bmod4\), de donde \(T^{14}x=V(y)\). Esto abriría
la pieza de 28 que supusimos entera.

En la segunda ecuación se excluye la entrada de 14 en y. Una entrada
de 28 desde w obliga a \(V(y)\equiv3178\bmod6561\). Quedan tres
cabeceras y tres igualdades exactas.

| \(x\bmod65536\) | \(4T^{16}w\) |
|---:|---:|
| 5147 | \(9V(x)+26\) |
| 28415 | \(27V(x)+50\) |
| 31847 | \(9V(x)+22\) |

Comparando estos tres valores módulo \(3^{12}\) con las salidas a 16
de los 6800 padres se excluyen ambas clases de entrada en x. Las
comprobaciones finitas se elevan a todo parámetro del padre por la
fórmula afín de T.

[Restos](cruces/CodexBRestosDeEntrada.lean) ·
[Puertas compatibles](cruces/CodexBPuertasCompatibles.lean) ·
[Dos ecuaciones](cruces/CodexBDosLecturas.lean) ·
[Tres cabeceras](cruces/CodexBTresCabeceras.lean) ·
[Entrada en y](cruces/CodexBPrevioDeV.lean) ·
[Exclusión en x](cruces/CodexBTresResiduos.lean) ·
[Bifurcación](cruces/CodexBBifurcacionInversa.lean) ·
[Lectura inversa](cruces/CodexBRegresaPorUves.lean).

## Por qué se conserva el reloj

**Ejemplo exacto.** Para la V \(9987112067789094994\), del padre 27,
hay tres respuestas según la duración.

| Pasos T | Origen | Padre de origen |
|---:|---:|---:|
| 14 | 923689614380466687 | 33279 |
| 28 | 256291057291564059 | 70683 |
| 42 | 640004981354212095 | 11007 |

La duración más larga no da el menor origen. El de 42 pasa por la
V del de 14. El de 28 llega directamente por la otra pieza abierta.
La V a secas no distingue las respuestas.

```sh
python3 -I -B control/CodexBCatorce.py --recuperar 9987112067789094994 14
python3 -I -B control/CodexBCatorce.py --recuperar 9987112067789094994 28
python3 -I -B control/CodexBCatorce.py --recuperar 9987112067789094994 42
python3 -I -B control/CodexBCatorce.py --desde 640004981354212095 42
```

[Contrastes reproducibles](evidencia/CodexBCatorce.txt). La prueba
general es de Lean. El programa Python implementa el lector y
comprueba ejemplos con el paso clásico. No se ha verificado
formalmente su código.
