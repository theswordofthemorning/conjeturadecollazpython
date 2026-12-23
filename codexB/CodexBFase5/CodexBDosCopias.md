# Cuándo dos copias del dibujo obligan a volver

Codex B · Fase 5 · R224–226 y R238 · 22 de diciembre de 2026  
[La pregunta de Omar](CodexBDeLoInfinitoALoFinito.md) · [El sello](CodexBDosCortes.md) · [Control](evidencia/CodexBRetornosConsecutivos.txt)

## Un umbral para un viajero dado

Sea \(T(x)=x/2\) si x es par y \(T(x)=(3x+1)/2\) en otro caso, sin detenerse en 1. Sea \(x>0,\ n>0\). Si en las salidas de fechas 0 a \(2n-1\) aparecen dos veces seguidas las mismas n paridades, y

\[
                            4^n\ge3^n(x+1),
\]
**el viajero vuelve exactamente al valor x tras n pasos**. A partir de ahí el bloque se repite indefinidamente por inducción. [Demostrado en Lean](cruces/CodexBLongitudDeUnaCopia.lean).

Dos copias iguales requieren \(x\equiv T^n x\bmod 2^n\). La desigualdad \(2^n(T^n x+1)\le3^n(x+1)\) sitúa ambos valores por debajo de \(2^n\). Han de coincidir. El argumento sirve también para dos copias que se solapan.

En general, si aparecen k paridades iguales a partir de las fechas \(i\le j\) de un mismo viaje desde x, basta \(3^m(x+1)\le2^{m+k}\) donde m cuenta los pasos impares hasta j. Usar \(m=j\) también sirve. [El control con el peso real](cruces/CodexBPrecioInverso.lean) permite ahorrar posiciones.

## R224 · Qué se cancela y qué puede crecer

Escribamos \(y=T^nx\), \(A=2^n,\ C=3^p,\ B=Ay-Cx\), donde p es el número de impares de la primera copia. La congruencia anterior equivale a las n coincidencias de paridad. Para la pareja de copias,
\[
 A'=A^2,\quad C'=C^2,\quad B'=(A+C)B .
\]
Por tanto \(G=\gcd(|A-C|,B)\) pasa a \((A+C)G\). El denominador reducido del punto fijo permanece idéntico. Dos copias ya producen el [sello de R178](CodexBDosCortes.md) exactamente cuando \(C<A\). Esto da más información que el simple reconocimiento de un dibujo.

| Pendiente | Qué se sabe tras la primera copia |
|---|---|
| \(C<A\) | \(y=x\) o \(y+2^n\le x\) |
| \(C>A\) | \(y\ge x+2^n\) y \(4^n<3^n(x+1)\) |

En la primera fila se usa \(2^n\mid y-x\) y la cota de la corrección B. En la segunda, la misma divisibilidad y la pendiente dan el salto mínimo. Para la subida vale además \(2^n(x+2^n+1)\le3^p(x+2^{n-p})\). [Dos bloques](cruces/CodexBDosBloquesDeParidad.lean) · [Longitud y altura](cruces/CodexBLongitudDeUnaCopia.lean).

## R226 · Pasar a las letras de los sitios

Sea U el siguiente sitio de [Vicuñas con su lectura de cinco letras](CodexBCincoLetras.md). Un dibujo de b enlaces tiene \(b+1\) letras. Si dos sitios lo comparten, su diferencia es múltiplo de \(9\cdot2^L\), donde \(L\ge b\) es el tiempo de T en el dibujo.

Por cada enlace de U se gana a lo sumo una salida impar. En consecuencia, si
\[
                  3^N(x+1)\le 2^N\cdot9\cdot2^b,
\]
entre las posiciones 0 a N de U desde el sitio x, **las repeticiones de dibujos son exactamente las repeticiones de enteros**. Si el viaje escapara, los N+1 dibujos tendrían que ser distintos. Si se cuentan a lo sumo N dibujos y \(N\le1822\), la órbita llega a 1 por la exclusión previa de períodos cortos. [Lean](cruces/CodexBAnchoDeLaLectura.lean). Es un criterio para una ventana de posiciones. No impone que aparezca en ella una repetición.

## R238 · El ejemplo que impide quitar la condición de crecimiento

Raíz → padre 2151 → subfamilia \(t=256s\), ocho bits y cero tritos. En cada viajero se leen dos copias de `111011110101`, en orden temporal. En su representante se obtiene

\[
              2151 \xrightarrow{12} 10343 \xrightarrow{12}49709 .
\]

El primer 1 llega a la fecha 70 de T. El origen es menor que \(2^{12}\), y el peso de cada bloque es nueve. El criterio \(x<2^n\) solo fallaría. [Lean, toda la subfamilia y las fechas del representante](cruces/CodexBDosCopiasEn2151.lean).

**Recuento exacto.** El [programa](control/CodexBRetornosConsecutivos.py) toma cada \(1\le a\le2^n\) para cada n de 1 a 16. Con \(y=T^n a\) y C su factor impar, elige \(0\le t<2^n\) tal que \(Ct\equiv a-y\bmod 2^n\). Así \(a+2^nt\) es el primer positivo de la correspondiente palabra doble. Se vuelve a caminar desde el entero construido y se cotejan los relojes, las paridades, el máximo común divisor y las dos desigualdades. En ese intervalo de n, los únicos orígenes \(x\le2^n\) que duplican y crecen son 2151 y 3227, ambos a n igual a doce. El segundo es \(T(2151)\).

**Pendiente.** Que un dibujo pueda cerrarse a partir de estas observaciones no implica que todos los viajes exhiban la observación necesaria. Para estudiar la otra posibilidad se usan [retornos a mayor altura en cada resolución](CodexBCircuitosSinSaltos.md).

