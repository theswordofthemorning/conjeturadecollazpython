# R54 · Por qué no bastan 38

Codex B · [Inicio](README.md) · [Los 39 patrones](CodexBPatrones.md) · [Teorema](cruces/CodexBMinimoDePatrones.lean)

**39 es el mínimo exacto si se permite sumar una constante al índice
de cada padre.** Se puede elegir cualquier colección de secuencias,
incluso fuera del árbol de los 6800 padres. Se pide que cada decisión
coincida para todos los índices naturales.

La decisión es si el viajero es mínimo en la red definida en
[R50](CodexBRedCorta.md). Este mínimo de 39 deja abiertas otras
operaciones sobre los índices y otras formas de identificar dos V.

## Cómo decidir si se puede copiar una regla

Considerar dos padres \(P_r(t)=r+589824t\) y \(P_s(t)\).
El [lector](control/CodexBPatrones.py) da el representante y el
desplazamiento de cada uno. Sean \(i,j\) los dos desplazamientos
y \(D_r\) el [período del primero](CodexBPeriodoPropio.md).
Se cumplen simultáneamente estos resultados demostrados en Lean.

* Si tienen representantes diferentes, ninguna suma funciona.
* Si tienen el mismo representante, los períodos son iguales.
  Para leer r en s funcionan exactamente los \(d\ge0\) tales que
  \(d+j\equiv i\pmod {D_r}\).

Consecuencia para el árbol completo, de raíz a padre y de ahí a
subfamilia a b bits y k tritos. En el padre r, la progresión
\(u+2^b3^k n\) se copia en \(u+d+2^b3^k n\) del segundo padre.
Los viajeros menores que certifican los descartes pueden cambiar.
Se pueden consultar ambos con

```sh
python3 -IB control/CodexBPatrones.py --padre 327679 --hacia 111 --indice 1517
```

## Cómo se distingue una secuencia aunque se desconozca su origen

**Primero se recupera la entrada.** Escribimos \(G(x)=T^{16}(x)\).
Le llega una pieza al viajero del índice t si y sólo si se descartan
todos los viajeros de índice \(t+3^{23}n\) de ese padre. Una entrada
se conserva al sumar esos tritos. Si falta la entrada, se puede
elegir n de modo que \(G\) sea múltiplo de cuatro y no haya salida.
Así se recupera esta información sólo a partir de la lista de decisiones.
[Prueba](cruces/CodexBRecuperaLaEntrada.lean).

**Después se fija la posición de las entradas.** Proyectar el
[sello de R53](cruces/CodexBSelloDeEntrada.lean) a la clave
\(\lfloor S_r(x)/27\rfloor\bmod 19683\). Al desplazar el índice,
todas las claves se trasladan por la misma cantidad. Las entradas de
los padres 27, 667, 511, 91, 495, 159 y 1663 existen bajo cualquier
destino. Sólo el desplazamiento cero de las claves las deja a las
siete dentro de la [tabla de posibilidades](cruces/CodexBClavesDeEntrada.lean).
Es el desplazamiento en la clave el que se anula. La suma en t
puede ser muy grande.

Tres marcas de entradas cortas separan las clases de destino.

| Clave | Clases del padre módulo 9 en que aparece |
|---:|---|
| 4482 | 0 |
| 8808 | 1, 3, 7 |
| 11269 | 3, 7 |

La clase 6 carece de las tres. Por tanto sólo puede haber un cambio
entre clases distintas al intercambiar 3 y 7.
[Proyección](cruces/CodexBProyectaEntradas.lean) ·
[Recuperación de la clase](cruces/CodexBFijaLasClaves.lean).

**Los trece opuestos.** Para cada uno se construye un descarte sin
entrada, usando la rama que viene del 327679 y llega al cruce a través
del 33279. En los quince pares aún compatibles con la clase, copiar
al menos uno de los dos testigos exigiría un valor de
\(4G(t)\bmod 6561\) ausente de todos los padres t.
[Los restos excluidos](cruces/CodexBTablaDelCruce.lean) ·
[Transporte de la marca](cruces/CodexBMarcasDelCruce.lean) ·
[Separación de los trece](cruces/CodexBSeparaLosTrece.lean).

**Los catorce modelos de peso 11.** En un padre que no emite en 14,
un descarte sin entrada obliga a salir en 28. En ese caso
\(G(x)\equiv31\pmod {32}\). En cualquier emisor hay dos descartes
sin entrada que difieren en esos cinco bits. La diferencia se
conserva por traslación entre padres de igual peso.
[Dos ejemplos para cada clase](cruces/CodexBDosSalidasDeOnce.lean)
· [La condición necesaria](cruces/CodexBEmisorObligado.lean).

Quedan dos distinciones. En ambos casos se alinean las entradas y
los 98 bits del paso 16. Todos los descartes de un patrón pasan al
otro. Hay además un descarte que no vuelve.

* En dos modelos especiales se compite en una V que ya no tiene salida.
  Es imposible que sea un descarte por el camino que continúa hacia
  33279. [Testigos](cruces/CodexBDosEspeciales.lean).
* En ciertos padres se puede comenzar directamente por el enlace
  a 33279. Si hay que dar al menos un paso previo, ese mismo enlace
  no puede usarse como primer paso del prefijo. El 33279 no satisface
  las condiciones para continuar. [Prueba](cruces/CodexBCaminoNoVacio.lean).

La [inclusión estricta](cruces/CodexBInclusionPeriodica.lean) entre
dos secuencias periódicas excluye que sean traslaciones incluso
con otro desplazamiento. Se puede ver recorriendo una vuelta
completa de la diferencia entre los dos desplazamientos. Una
inclusión estricta obligaría a que un conjunto estuviese contenido
estrictamente en sí mismo.

## Cierre de la cuenta

El período distingue los cinco cortes. Dentro de cada corte se usan
las pruebas anteriores y una [verificación de los pares](cruces/CodexBSeparaLosModelos.lean).
Si dos de los 39 representantes cupiesen en una misma secuencia
inventada, bastaría restar sus dos desplazamientos, del mayor al menor,
para trasladar uno al otro. Como es imposible, hacen falta 39.
[Prueba del mínimo, la clasificación y todas las sumas válidas](cruces/CodexBMinimoDePatrones.lean).
