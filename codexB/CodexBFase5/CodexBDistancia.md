# R74 · Camino mínimo entre viajeros sin enumerar los vecinos de la red

Codex B · 22-12-2026 · [Umbral 45](CodexBUmbralExacto.md) · [Plan](CodexBPlanDeAtaque.md)

**Demostrado en Lean.** Para medir la distancia en la red de plazo D
basta seguir las dos órbitas de los extremos. Sólo al final de cada
tramo se pregunta qué viajero puede llegar allí más temprano. Se puede
probar que una cadena es la más corta aunque se admitan intermedios
de cualquier tamaño. Con 45 se conserva toda la igualdad identitaria.
La longitud de la cadena necesaria puede crecer sin límite.

## Una cuenta que se puede usar

Para un punto z sea \(f_D(z)\) la primera fecha en la que algún viajero
de W llega allí, con valor D si no hay llegada anterior a D. Para cada
origen x se forma una sucesión de fechas **sobre su propia órbita**,

\[
 R_x(0)=D,\qquad
 R_x(k+1)=R_x(k)+D-f_D(T^{R_x(k)}x).
\]

Al final del tramo ya cubierto, un viajero que llega en la fecha f
puede prestar los siguientes \(D-f\) pasos. Si llega en D no se
avanza. Para \(D\ge45\), todo viajero gana al menos un paso en cada
relevo. No hace falta determinar de antemano la componente de x.

**Criterio exacto.** Dados x e y en W existe una cadena de \(n+1\)
enlaces si y sólo si hay \(k+l=n\) e índices

\[
 0\le i\le R_x(k),\quad 0\le j\le R_y(l),\qquad T^i x=T^j y .
\]

Se permite repetir un viajero para gastar enlaces sobrantes. La
distancia es cero si x=y. Para x distinto de y, al primer presupuesto
que cumple el criterio se obtiene la distancia mínima.

## Por qué funciona incluso frente a desvíos

Si una órbita llega en la fecha \(i\le R_x(k)\) a un punto que w
visita en j, cambiar antes de la frontera permite llegar hasta
\(i+D-j\). Si este extremo supera \(R_x(k)\), entonces w también pasa
por la frontera y le quedan exactamente los mismos pasos desde ella.
La llegada más temprana a la frontera garantiza al menos ese avance.
El argumento se itera para copiar el resto de cualquier ruta desde w.

En una cadena se considera el primer enlace de x a w y se aplica el
criterio a la cola desde w hasta y. Si el encuentro de esa cola ocurre
sobre la órbita de w después del enlace inicial, se puede copiar el
tramo hacia delante desde x. Si ocurre antes, se prolonga el lado de y
con el propio w hasta alcanzar el primer enlace. En ambos casos se gasta
un relevo. La implicación inversa construye una cadena para cualquier
punto dentro de los dos tramos disponibles. El argumento admite ciclos.

* [Avance óptimo desde la frontera](cruces/CodexBAlcanceDeUnRelevo.lean)
* [Construcción del camino](cruces/CodexBCadenaDeRelevos.lean)
* [Criterio de distancia](cruces/CodexBDistanciaDeLaRed.lean)

## El 327679 cuesta seis enlaces

Raíz W → padres 327679 y 27 → sus índices cero. La cuenta es para
estos dos viajeros concretos. Se permiten todos los índices de todos
los padres como intermedios.

| Desde | Fecha | Punto común | Fecha | Hasta |
|---:|---:|---:|---:|---:|
| 327679 | 45 | 17257616 | 33 | 3443741799 |
| 3443741799 | 45 | 1023830 | 18 | 505023 |
| 505023 | 45 | 12163 | 27 | 113767 |
| 113767 | 45 | 917 | 21 | 3615 |
| 3615 | 41 | 20 | 30 | 159 |
| 159 | 11 | 4616 | 45 | 27 |

Las fronteras desde 327679 están en 45, 57, 84, 102 y 126. Las dos
primeras desde 27 están en 45 y 79. La reunión en 20 ocurre en las
fechas 122 y 64 de los dos orígenes. Eso da \(4+1+1=6\) enlaces.

Para cinco enlaces o menos, con tres o menos relevos de la izquierda
bastaría comparar hasta las fechas 102 y 225. No hay reunión. Con
cuatro a la izquierda hay que comparar hasta 126 y 45. Tampoco hay
reunión. [Certificación de primeras fechas](cruces/CodexBFechaDelRelevo.lean),
[datos](cruces/CodexBRadios327679.lean) y
[prueba de seis y de minimalidad](cruces/CodexBSeisEnlaces327679.lean).

## Qué límite sigue abierto

Si hay una cadena de a lo sumo k enlaces,
\(x\le 2^{(k+1)D}y\). Se deduce del criterio, usando
\(u/2\le T(u)\le 2u\). En [la subfamilia del 156507](CodexBSeparacion44.md)
hay puntos arbitrariamente grandes con destino 1. Por ello para
cualquier k hay uno unido al 27 en la red de 45 que necesita más de
k enlaces. [Prueba sin hipótesis](cruces/CodexBSinRadioDeEncuentro.lean).

Esta barrera descarta un límite constante de enlaces. Sigue teniendo
sentido buscar un límite que dependa de cada origen o una regla que
garantice una cadena finita hacia un positivo menor.

## Programa y controles

Desde `codexB/CodexBFase5/`,

```sh
python3 -IB control/CodexBDistancia.py 327679 27
python3 -IB control/CodexBDistancia.py 83103 27327 --plazo 17 --enlaces 2
python3 -IB control/CodexBDistancia.py 1889806600921947 5536542779631 --plazo 44
python3 -IB control/CodexBControlDistancia.py
```

El [lector](control/CodexBDistancia.py) distingue «mínima»,
«separados» y «sin cadena dentro de la cota». Para asegurar separación
se exige que los dos tramos se hayan cerrado por corte o ciclo sin un
solo punto común. Si se agota el presupuesto queda una pregunta abierta.
El [control](control/CodexBControlDistancia.py) compara además con una
búsqueda en anchura independiente hasta radio tres en plazos cortos.
[Salida reproducible](evidencia/CodexBControlDistancia.txt). Con D fijo
se ahorra la expansión del árbol de cadenas. Cada primera fecha todavía
requiere una búsqueda inversa local, cuyo coste depende de D.
