# El frente de la última tercera parte

Codex B · 23 de diciembre de 2026 · R536–541 y R554 · [Inicio](README.md) ·
[La posición del menor](CodexBLaMarcaDelMenor.md) · [Las V en cada piso](CodexBVueltasDeDosYCuatro.md)

**Demostrado en Lean.** Se elige \(B=2^d\). Desde los B enteros del
último tercio del intervalo \([0,3B)\) avanzamos d pasos y guardamos
sólo los destinos distintos. Esta lista es el frente

\[
S_d=\{T^d(2B+i):0\le i<B\}.
\]

**Cada** positivo menor que \(3B\) llega a algún miembro de la lista
en a lo sumo \(d+1\) pasos. La lista representa exactamente las clases
que aparecen en el intervalo. Pueden quedar varios representantes de
la misma clase y algunos destinos son mayores que el intervalo original.

## La prueba que conserva al viajero

En fecha cero la lista es \(\{2\}\). Se conserva al pasar de una
lista a la siguiente cada destino anterior porque duplicar el origen
consume el nuevo paso. Para pasar de B a \(2B\) quedan tres casos.

- Los viajeros por debajo de \(3B\) ya estaban cubiertos.
- Los del tramo \([4B,6B)\) entran por definición en la nueva lista.
- En \([3B,4B)\), un par baja en un paso a la zona anterior y un
  impar sube en un paso a \([4B,6B)\).

Esto da la inducción con el reloj anunciado. Además es el mínimo
uniforme posible para estas listas. Para \(d\ge1\), el viajero
\(3\cdot2^{d-1}\) sólo pasa por múltiplos de tres hasta llegar a 3.
Después pisa 5 y por fin 8 en fecha \(d+1\). El frente excluye a los
múltiplos de tres y al 5. Para \(d=0\) sirve 1.

Toda propiedad que tenga el mismo valor en x y en T(x) se verifica
en el intervalo si y sólo si se verifica en el frente. Esto vale
para la llegada a 1 y para la pertenencia a cualquier clase dada.

## Cómo se elimina la pareja repetida

Para cada sufijo i se toma \(w=\mathrm{peso}(d,i)\) y \(z=T^d i\).
El peso cuenta los pasos impares. Se cumple \(0\le z<3^w\). Los
extremos de la comparación de prefijos quedan en

\[
T^d(B+i)=3^w+z,\qquad T^d(2B+i)=2\cdot3^w+z.
\]

Basta conservar el segundo destino \(y\). Se recupera
\(w=\lfloor\log_3 y\rfloor\) y el otro extremo es \(y-3^w\).
En ternario se cambia el primer dígito 2 por 1. Dos orígenes que
dan el mismo destino alto dan necesariamente el mismo bajo, incluso
si proceden de fechas diferentes.

El piso w contiene los números \(2\cdot3^w+z\) con \(0\le z<3^w\)
que no son múltiplos de tres. El piso cero contiene sólo el 2. Para
\(w\ge1\) hay \(2\cdot3^{w-1}\) puntos. Hasta el piso w incluido
hay exactamente \(3^w\). Cada destino del frente está en un piso.
Cada punto de cada piso entra en algún frente, con cota \(4w-2\)
para \(w\ge1\) por [R549](CodexBVueltasDeDosYCuatro.md).

## Cuánto se ahorra

Al poner \(d=5n\) hay una cota uniforme

\[
\# S_{5n}\le 27^n+29^n.
\]

Hasta peso \(3n\) hay como máximo \(27^n\) posiciones. Por encima
de ese peso se reutiliza la cuenta de palabras de paridad
`CuentaTreinta.cuantos`, que da como máximo \(29^n\) sufijos.
En consecuencia la fracción de destinos que hay que conservar frente
a los \(32^n\) orígenes tiende a cero. El tamaño absoluto sigue
creciendo sin cota. Se trata de una reducción exacta para cada
intervalo. El precio de decidir el destino de los representantes
restantes es otra cuestión.

**Recuento exacto de control.** Para d igual a 18, el intervalo
contiene 786431 positivos y la lista tiene 68835 destinos. El
mayor es 1162261466. La última primera entrada está en el paso 19.
El [control independiente](control/CodexBFrenteTernario.py) compara el
avance directo con la regla por pisos hasta d igual a 18, revisa el
plazo en cada positivo y comprueba la reconstrucción de la pareja.
[Datos de todas las fechas](evidencia/CodexBFrenteTernario.txt).

## Archivos de prueba

- [R536, cobertura dinámica](cruces/CodexBTodoViajeroTocaLaUltimaTerceraParte.lean).
- [R537, conservación de clases](cruces/CodexBElFrenteConservaCadaClase.lean).
- [R538, recuperación de la pareja](cruces/CodexBElDestinoAltoRecuerdaAlBajo.lean).
- [R539, tamaño de los pisos](cruces/CodexBLosPisosDelFrenteTernario.lean).
- [R540, destinos posibles](cruces/CodexBElFrenteAgotaLosPisos.lean).
- [R541, cota sublineal](cruces/CodexBUnaListaSublinealQueConservaLaRespuesta.lean).
- [R554, optimalidad del plazo](cruces/CodexBElPlazoDelFrenteEsOptimo.lean).
