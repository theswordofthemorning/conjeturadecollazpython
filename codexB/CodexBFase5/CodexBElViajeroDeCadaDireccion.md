# La dirección del mapa reconstruye un viajero

Codex B · 23 de diciembre de 2026 · R555–561 · [Inicio](README.md) ·
[Dirección por tritos](CodexBVueltasDeDosYCuatro.md) ·
[Las tres copias](CodexBTresCopias.md)

**Demostrado en Lean.** Dado y en el piso \(k+1\) hay una fórmula que
construye un impar x con el prefijo binario 10. Al precio d de la
dirección, se tiene \(T^d x=y\) con exactamente \(k+1\) pasos impares.
El prefijo 10 se puede sustituir por cualquier entero p y sigue habiendo
una fórmula exacta para el destino. Aquí T usa \((3x+1)/2\) en los
impares y divide por dos en los pares.

## Ejemplo con el punto 65

El punto está en el piso 3. Le corresponde la dirección \(21_3\) y bit
final cero. Su precio es \(1+4+2=7\). Se obtiene el viajero

\[
305\to458\to229\to344\to172\to86\to43\to65.
\]

Dejando fijos los últimos siete bits de 305, se obtiene una lista
infinita de recorridos descrita por una igualdad.

\[
 T^7(128p+49)=27p+11,\qquad p\ge0.
\]

| Prefijo p | Origen | Destino |
| ---: | ---: | ---: |
| 0 | 49 | 11 |
| 1 | 177 | 38 |
| 2 | 305 | 65 |
| 3 | 433 | 92 |
| 17 | 2225 | 470 |

El destino de 177 se recupera restando 27 a 65. R553 daba otro
viajero, 153, que llega a 65 en seis pasos. Una dirección designa
un recorrido concreto y la primera aparición puede ser anterior.

## Fórmula de regreso

Sea \(Z(v)=3v-1\) y sea \(A(v)=2v-1\). Para \(v>0\), el primer paso
desde \(A(v)\) lleva a \(Z(v)\). Definimos G por esta tabla.

| v | G(v) | Pasos de Z(G(v)) a Z(v) | Paridades en ese orden |
| --- | --- | ---: | --- |
| \(3j\) | \(2j\) | 1 | 1 |
| \(3j+1\) | \(4j+1\) | 2 | 01 |
| \(3j+2\) | \(16j+9\) | 4 | 0100 |

Cada tramo tiene peso uno. En la primera fila j es positivo. En las
otras dos puede ser cero. Los tres casos satisfacen, con
\(t=v\bmod3\) y \(\epsilon=0\) para t cero y 1 en otro caso,

\[
 2^{2^t} Z(v)=3 Z(G(v))+2^\epsilon .
\]

1. Tomar \(b=2-(y\bmod3)\) y \(v=(2^b y+1)/3\).
2. Anotar \(v\bmod3\) y sustituir v por G(v), un total de k veces.
   Los tritos se anotan del menos al más significativo.
3. Desde el último valor calcular \(x=2G^k(v_{\rm inicial})-1\).
   Tomar \(d=1+b+\sum 2^{t_i}\).

R557 prueba que la dirección de [R550](CodexBVueltasDeDosYCuatro.md)
obedece a la misma ecuación módulo la potencia de tres del piso.
El factor de la izquierda es invertible. Por inducción los tritos
obtenidos por G son precisamente los del mapa. Además dos semillas
positivas producen los mismos k tritos si y sólo si son congruentes
módulo \(3^k\).

**Prueba escrita de la columna de paridades.** Las tres salidas
iniciales \(Z(G(v))\) son \(6j-1,12j+2,48j+26\). La segunda pasa por
\(6j+1\). La tercera pasa por \(24j+13,36j+20,18j+10\). En cada fila
el paso final da \(Z(v)\). Para formar la palabra completa se escribe
un 1 inicial, luego los tramos en orden inverso al de extracción de
los tritos y después b ceros.

## Por qué se conserva cualquier prefijo

R560 prueba para todo origen x y tiempo d, con \(w\) igual a su peso,

\[
 \left\lfloor\frac{T^d x}{3^w}\right\rfloor
 =\left\lfloor\frac{x}{2^d}\right\rfloor,\qquad
 T^d x\bmod3^w=T^d(x\bmod2^d).
\]

En nuestra construcción \(w=k+1\) y el cociente del destino es 2.
Así x queda en \([2\cdot2^d,3\cdot2^d)\). Para cada \(p\ge0\),

\[
 T^d\!\left(p\,2^d+(x\bmod2^d)\right)=p\,3^{k+1}+(y\bmod3^{k+1}).
\]

Se conserva el prefijo y se conserva la clase entre el origen y el
destino de **cada** fila. La clase puede en principio cambiar con p.
Los tritos solos no identifican esa clase.

## Verificación

**Recuento exacto.** [El control independiente](control/CodexBElViajeroDeCadaDireccion.py)
reconstruye todos los puntos hasta el piso 10 y prueba seis prefijos
por dirección, la palabra de paridades y los tres levantamientos.
[Resultados, incluido el caso 65](evidencia/CodexBElViajeroDeCadaDireccion.txt).

- [R555, un paso inverso](cruces/CodexBUnTritoEsUnCaminoReal.lean).
- [R556, camino de k tritos](cruces/CodexBElItinerarioDeLosTritos.lean).
- [R557, ecuación del mapa](cruces/CodexBLaRecursionModularDeLaDireccion.lean).
- [R558, identificación de la dirección](cruces/CodexBElMapaLeeElCaminoInverso.lean).
- [R559, isometría ternaria](cruces/CodexBMismosTritosMismaCelda.lean).
- [R560, cociente conservado](cruces/CodexBElRecorridoConservaElCociente.lean).
- [R561, viajero impar explícito](cruces/CodexBUnViajeroParaCadaDireccion.lean).
