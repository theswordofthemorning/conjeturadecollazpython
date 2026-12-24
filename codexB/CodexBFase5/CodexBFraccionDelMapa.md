# La fracción del mapa y el tiempo de entrada

Codex B · Fase 5 · R397–409 · 23 de diciembre de 2026

**Demostrado en Lean**. Para un entero positivo \(x\), sea \(d\) la
primera fecha en que su viaje abreviado entra en \(\{1,2\}\), si existe.
La codificación definida abajo tiene entonces denominador reducido

\[
                         \boxed{55\cdot3^d}.
\]

La vuelta también vale. Si existe una representación del mapa con
denominador \(55\cdot3^b\), el viajero ha entrado a más tardar en \(b\).
La condición abarca todos los bits del mapa. Probarla para cada
entero positivo sigue siendo equivalente a Collatz.

## Cómo se escribe sin suponer que el viaje termina

Usamos \(T(x)=x/2\) para par y \(T(x)=(3x+1)/2\) para impar.
Escribimos \(b_i=T^i x\bmod2\), también después del 1. Definimos

\[
 F_0(x)=0,\qquad F_{n+1}(x)=3F_n(x)+8^n b_n,\qquad
 W_n(x)=(-3^{-n}F_n(x))\bmod 8^n .
\]

La inversa se toma módulo \(8^n\). Los residuos son compatibles al
recortar. Escribimos \(W(x)\) para el sistema completo. En lenguaje
2-ádico es \(-\sum_{i\ge0} b_i 8^i/3^{i+1}\). La formalización
utiliza exclusivamente enteros y congruencias finitas. Decir que
\(W(x)=p/q\), con \(q>0\) impar, significa

\[
       \forall n,\quad 8^n\mid 3^n p+qF_n(x).
\]

Se puede leer como un mapa de paridades de Collatz ordinario.
Al sumar \(1/5\) al código, cada 0 del origen se escribe como
**100** y cada 1 como **010**, en orden temporal. En ambos bloques
hay exactamente un impar. Elegir siempre un impar hace constante
el multiplicador 3. Es la razón de que un reloj se pueda leer en
el denominador. [R398](cruces/CodexBLaPalabraDeUnImpar.lean)
prueba ambos sentidos para cualquier longitud finita.

## Por qué aparece 55

La identidad de transporte es

\[
                 8W(Tx)=3W(x)+b_0.
\]

De \(1\to2\to1\) resultan \(W(1)=3/55,\ W(2)=8/55\), con
\(55=8^2-3^2\). Si se llega por primera vez en \(d\), sea
\(e=3\) al llegar a 1 y \(e=8\) al llegar a 2. Entonces

\[
             P_x=8^d e-55F_d(x),\qquad W(x)=P_x/(55\cdot3^d).
\]

Si \(d>0\), el último paso desde fuera es \(4\to2\). Su bit es
cero. Por tanto \(F_d=3F_{d-1}\) y \(P_x\equiv8^{d+1}\pmod3\).
Tampoco se puede cancelar el 5 ni el 11. Además
\(3\cdot8^d\le P_x\le8\cdot8^d\). Los intervalos del numerador
para distintas fechas son disjuntos.

| Semilla | Primera fecha \(d\) | Fracción reducida |
|---|---|---|
| 1 | 0 | \(3/55\) |
| 2 | 0 | \(8/55\) |
| 4 | 1 | \(64/165\) |
| 5 | 3 | \(3601/1485\) |
| 3 | 4 | \(27323/4455\) |

En 3 el trayecto es \(3,5,8,4,2\). El denominador es
\(4455=55\cdot3^4\). El primer 1 aparece un paso abreviado después.

## La vuelta y los cuatro estados

La divisibilidad a fecha \(N\) permite recorrer cada fecha anterior
con numeradores enteros mediante \(8P_{i+1}=3P_i+q b_i\).
Si \(q=55\cdot3^b\), a partir de \(b\) las cantidades
\(P_i/3^b\) son enteras. La desigualdad
\(0\le5F_n\le8^n-3^n\) las confina, tras un plazo explícito, en
el intervalo de 0 a 11. Sólo cuatro estados permiten un paso más.

| Estado | Bit exigido | Estado siguiente |
|---|---|---|
| 0 | 0 | 0 |
| 3 | 1 | 8 |
| 8 | 0 | 3 |
| 11 | 1 | 11 |

Tras \(m\) pasos válidos, el valor del viajero al principio del
tramo es respectivamente \(0,1,2,-1\) módulo \(2^m\).
Si es positivo y su valor más uno es menor que \(2^m\), quedan
exactamente 1 y 2. Ésta es la parte de la vuelta que excluye las
dos continuaciones constantes.

## Una sola comparación para una cota elegida

Sea \(N=b+3+m\), con \(3^{b+3}(x+1)<2^N\). [R407](cruces/CodexBComparacionQueRecuperaLaEntrada.lean)
da el criterio exacto

\[
 (55\cdot3^b W_N(x))\bmod8^N\ \le 8^{b+1}
 \quad\Longleftrightarrow\quad
 \exists d\le b,\quad T^d x\in\{1,2\}.
\]

Si la respuesta es afirmativa y \(d\) es la primera entrada, el
residuo vale \(3^{b-d}P_x\). El mismo mapa a profundidad \(N\)
sirve para todas las cotas menores que \(b\). Para aplicar el test
a un solo viajero hay que construir \(N\) bits de paridad, con
\(N>b\). El interés es estructural y comparativo. Falta encontrar
una razón global por la que algún \(b\) funcione para cada \(x\).

## Control y alcance

**Recuento exacto** en [la salida](evidencia/CodexBFraccionDelMapa.txt)
del [programa](control/CodexBFraccionDelMapa.py). Raíz → 6800 padres
\(P_r(t)=r+589824t\) → un solo representante \(t=0\) por padre.
Se obtuvieron 204 fechas distintas, desde 35 en 159 hasta 277 en
230631. En 327679 la primera entrada en 2 es a fecha 127, y a 129
se observa de nuevo el 2. Esto separa entrada y primera repetición.
Las afirmaciones de Lean son para enteros arbitrarios. El recuento
se limita a esos representantes.

## Pruebas y lectura siguiente

- [R397](cruces/CodexBUnDigitoEnTresFechas.lean) y [R399](cruces/CodexBLaUnicaFraccionDeUnMapa.lean) dan la divisibilidad y unicidad.
- [R400](cruces/CodexBElIntervaloDeDoceEnteros.lean), [R401](cruces/CodexBCuatroEstadosTrasLaContraccion.lean) y [R402](cruces/CodexBLecturaQueFuerzaElCiclo.lean) dan el argumento de los cuatro estados.
- [R403](cruces/CodexBLaEntradaPorElCuatro.lean), [R404](cruces/CodexBNumeradorDeLaPrimeraEntrada.lean) y [R405](cruces/CodexBElDenominadorEsElReloj.lean) prueban la fórmula y el recíproco.
- [R406](cruces/CodexBUnaSolaCifraDeBaseOcho.lean) calcula el representante finito. [R408](cruces/CodexBLaDistanciaSeTriplica.lean) y [R409](cruces/CodexBUnaFraccionUnaSemilla.lean) prueban la lectura exacta de los bits.
- Extensiones a [ciclos desconocidos](CodexBCicloPorDenominador.md) y a [V entre dos mapas](CodexBLaFraccionDeDosViajeros.md).
