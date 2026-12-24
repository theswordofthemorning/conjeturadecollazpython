# La fracción de una V de Omar

Codex B · Fase 5 · R418–423 · 23 de diciembre de 2026

**Demostrado en Lean sin asumir convergencia ni racionalidad de
los viajeros**. Fijamos un desfase \(a\ge0\). La primera V con ese
desfase es la primera fecha \(d\) para la que \(T^{a+d}x=T^d y\).
Para el otro sentido se intercambian \(x\) e \(y\). Con la
[escritura del mapa](CodexBFraccionDelMapa.md) formamos una sola
diferencia

\[
                       G_a=3^aW(x)-8^aW(y).
\]

**Hay primera V en \(d\) si y sólo si \(G_a\) es una fracción de
denominador reducido \(3^d\)**. Para \(d=0\) se incluye cualquier
entero, también el cero. La prueba cubre incluso la posibilidad de
que ambos viajeros se unan y después escapen juntos.

## Qué significa «entero» en la fórmula

Se sustituye \(W\) por \(W_n\). Se exige un mismo entero ordinario
\(A\), con signo, tal que para todo \(n\)

\[
  3^d\big(3^aW_n(x)-8^aW_n(y)\big)\equiv A\pmod{8^n}.
\]

El orden de los cuantificadores importa. Elegir un entero nuevo
a cada profundidad sería automático. Cuando existe, \(A\) está
determinado sin ambigüedad por

\[
              C=8^a F_d(y)-F_{a+d}(x).
\]

Si \(d>0\) la condición de primera V es \(3\nmid C\).
En una fecha posterior cada paso en común vuelve a multiplicar
el numerador por tres. La reducción de la fracción elimina
exactamente esos pasos compartidos.

## Demostración en lenguaje del mapa

Por el transporte de una palabra, con \(m=a+d\),

\[
          3^dG_a-C=8^m\big(W(T^m x)-W(T^d y)\big).
\]

Si las dos posiciones son iguales, el lado derecho es cero. Si
el lado izquierdo es un entero, su lectura módulo \(8^m\) hace
que ese entero sea divisible por \(8^m\). La diferencia entre
los mapas de destino es entonces un entero y [R411](CodexBCicloPorDenominador.md)
obliga a que los destinos sean idénticos. Finalmente, si \(3\mid C\)
y \(d>0\), se puede cancelar un tres módulo cada \(8^n\), lo que
prueba un encuentro anterior.

## Ejemplo de cancelación

El 3 y el 5 siguen los caminos \(3,5,8,4,2,\ldots\) y
\(5,8,4,2,\ldots\). Con desfase \(a=1\), el 3 ya está en el 5
cuando el segundo viajero arranca. En efecto,

\[
 3\,\frac{27323}{4455}-8\,\frac{3601}{1485}=-1.
\]

Con desfase cero, 4 y 1 llegan al mismo 2 en la fecha 1.
La diferencia \(64/165-3/55=1/3\) guarda ese paso.
La reducción es la cancelación de la cola compartida que Omar
comparó con simplificar una fracción en la pizarra.

## Una única lectura hasta una fecha fijada

Dado un horizonte \(H\) elegimos \(N\) con
\(3^H(\max(x,y)+1)<2^N\). Se calculan \(W_N(x),W_N(y)\) una
sola vez. Para cualquier \(a+d=m\le H\), sea \(R\) el representante
de menor valor absoluto, con signo, de
\(3^d(3^a W_N(x)-8^a W_N(y))\) módulo \(8^N\).

- Si \(5|R|<8^m\), hay encuentro y \(R=C\).
- Si \(5|R|\ge4\cdot8^m\), los dos valores son distintos.
- La banda intermedia queda vacía. En el primer caso la V es
  primera si \(d=0\) o \(3\nmid R\).

[R422](cruces/CodexBElHuecoEnLaLecturaDeUnaUve.lean) prueba algo
más preciso. Para \(N=m+k\), cualquiera de los radios
\(r=1,2,3,4\) da

\[
 \exists R\equiv3^dG_{a,N}\pmod{8^N},\quad5|R|<r8^m
 \quad\Longleftrightarrow\quad
 T^m x\equiv T^d y\pmod{2^k}.
\]

En efecto, \(5|C|<8^m\) y todo candidato de ese radio tiene que
ser \(C\) por reducción módulo \(8^m\). Los \(k\) dígitos octales
restantes leen \(k\) bits de paridad de los dos destinos. Así se
justifica la cota de lectura. Consultar [el umbral exacto](CodexBUmbralDeUnaUve.md)
para ver dónde se produce una falsa V si falta información.

## Controles

**Recuento exacto** en [6800 comparaciones](evidencia/CodexBFraccionDelMapa.txt)
de representantes \(t=0\), ordenados por padre y emparejados
con el siguiente, incluido el salto del último al primero.
El [programa](control/CodexBFraccionDelMapa.py) alinea las primeras
entradas al 2 y contrasta el denominador de la diferencia con la
primera igualdad literal. La mayor cola compartida hasta el 2 fue
de 184 pasos abreviados. El muestreo no incluye todas las parejas.

[Transporte, R418](cruces/CodexBElDesplazamientoDelMapaCompleto.lean) ·
[Identidad universal, R419](cruces/CodexBLaIgualdadIdentitariaSinHipotesis.lean) ·
[Desfase, R420](cruces/CodexBElRelojDeDosViajeros.lean) ·
[Primera V, R421](cruces/CodexBElDenominadorExactoDeUnaUve.lean) ·
[Lectura simultánea, R423](cruces/CodexBUnaLecturaFinitaParaTodasLasUves.lean).
