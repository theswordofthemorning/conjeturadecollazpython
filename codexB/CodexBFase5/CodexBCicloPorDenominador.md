# Qué escribiría otro ciclo y qué escribiría un escape

Codex B · Fase 5 · R408–417 · 23 de diciembre de 2026

**Demostrado en Lean** para la [codificación por bloques](CodexBFraccionDelMapa.md).
Si el mapa de \(x>0\) tiene una fracción reducida \(p/(3^d q)\),
con \(q>0\) coprimo con 6, toda la tabla de repeticiones de su
viaje queda determinada por los dos factores del denominador.

\[
 \boxed{\ T^i x=T^{i+k}x
 \quad\Longleftrightarrow\quad
 i\ge d\ \text{y}\ q\mid 8^k-3^k,\qquad k>0.\ }
\]

De aquí se obtiene la primera fecha de entrada \(d\) y el período
mínimo como el menor \(k>0\) con esa divisibilidad. Se garantiza uno
con \(k\le q\). El numerador distingue semillas y fases del ciclo.

| Comportamiento | Mapa |
|---|---|
| Llega a 1 | Racional con \(q=55\) |
| Entra en un ciclo positivo diferente | Racional con \(q\ne55\) |
| Nunca repite un entero | Irracional en el sentido de los residuos compatibles |

Estas equivalencias clasifican las alternativas. Siguen pendientes
la exclusión de las dos últimas para todos los enteros positivos.

## La rigidez que permite pasar al cociente

Si \(x\) e \(y\) comparten exactamente \(m\) bits bajos, sus mapas
comparten exactamente \(3m\) bits bajos. Por otra parte, los
últimos \(k\) bits de dos palabras de longitud \(n\) coinciden
exactamente cuando sus sumas \(F_n\) son congruentes módulo \(3^k\).
Cada trito adicional lee desde el otro extremo.

Esto impide que \(W(x)-W(y)\) sea un entero ordinario salvo que
\(x=y\). Supongamos que esa diferencia es \(A\). En toda profundidad
\(n\) se cumple

\[
 8^n\mid 3^n A+F_n(x)-F_n(y).
\]

Para \(n\) suficientemente grande el valor absoluto del lado
derecho es menor que \(8^n\), pues cada \(F_n\) está entre 0 y
\((8^n-3^n)/5\). Tiene que ser cero. La lectura de los \(n\) tritos
fuerza igualdad de las dos palabras, de donde \(A=0\) y, tomando
\(n\) grande, \(x=y\). La prueba funciona incluso si los dos mapas
son irracionales.

## Cómo se convierte la órbita en un conjunto finito

Si los mapas de dos semillas se escriben sobre el mismo denominador
impar \(Q\), la congruencia de sus numeradores módulo \(Q\) implica
igualdad de semillas por la rigidez anterior. Para un mapa racional,
cada paso actualiza el numerador por

\[
         P_{i+1}\equiv 3\cdot8^{-1} P_i\pmod Q.
\]

Los \(Q\) residuos bastan. Dos de las primeras \(Q+1\) fechas
tienen el mismo residuo y repiten el mismo entero. En una fracción
reducida, la condición de retorno es
\(Q\mid 3^i(8^k-3^k)\). El factor entre paréntesis es coprimo con
3. Al separar \(Q=3^d q\) sale la fórmula inicial.

En dirección contraria, una repetición en \(i,i+k\) construye

\[
 W(x)=\frac{F_{i+k}(x)-8^k F_i(x)}{3^i(8^k-3^k)} .
\]

La fracción puede tener cancelaciones antes de reducirla. Usar
una pareja aparente aquí daría, como máximo, una predicción finita.

## Qué queda por demostrar

La finitud se obtiene **bajo la condición de racionalidad**. En
particular, contar estados después de elegir un denominador no
garantiza que el viajero admita ese denominador. La relación
entre racionalidad de una imagen y ausencia de divergencia tiene
antecedentes en el estudio de la autoconjugación \(\Omega\) de
[Monks y Yazinski](https://monks.scranton.edu/files/pubs/AutoConjV13.pdf#page=11).
Aquí se estudia la escritura 100/010 desplazada por \(1/5\), con
pruebas locales para esta codificación. Se deja abierta la cuestión
de prioridad bibliográfica.

## Trazabilidad

[Tritos y bits, R410](cruces/CodexBLosTritosLeenHaciaAtras.lean) ·
[Rigidez, R411](cruces/CodexBElMapaNoAdmiteTraslacionesEnteras.lean) ·
[Órbita modular, R412](cruces/CodexBLaOrbitaModuloElDenominador.lean) ·
[Construcción, R413](cruces/CodexBLaFraccionDeCadaBucle.lean) ·
[Equivalencia, R414](cruces/CodexBNoHayEscapeRacional.lean) ·
[Cola y período, R415](cruces/CodexBElPeriodoYLaColaSonAritmeticos.lean) ·
[Forma normal, R416](cruces/CodexBFormaNormalDeTodoRepetidor.lean) ·
[Las tres alternativas, R417](cruces/CodexBElCincuentaYCincoDistingueElCiclo.lean).
