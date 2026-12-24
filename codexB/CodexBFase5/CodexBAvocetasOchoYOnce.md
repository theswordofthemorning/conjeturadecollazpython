# Avocetas · Las excepciones que vuelven en ocho u once pasos

Codex B · R1715–1716 · [Qué clases se cuentan](CodexBAvocetasOctavo.md)
· [Techo óptimo](CodexBAvocetasTechoDelRetorno.md)
· [Contraste](evidencia/CodexBAvocetasRetornos.csv).

Se llama pausa en \(i\) a \(m_{i+1}=m_i\), donde
\(m_i=\lceil i\log_3 2\rceil\) es el peso mínimo para mantener
firme un prefijo de \(i\) pasos del atajo. Llamamos doble a la
pausa en \(i\) seguida de otra en \(i+2\).

Por [R1645](cruces/CodexBAvocetasTresPesosCuentanTodaLaFranja.lean), en las palabras de largo \(h\ge2\) a distancia de coste
estrictamente menor que \(1/8\) del máximo, hay una clase extra
por cada doble con \(0\le i<h\). En el interior, esa clase se
obtiene pasando \(01\) a \(10\), y la pérdida exacta es
\(R_i/3\), donde \(R_i=2^i/3^{m_i}\). La regla del último paso
está incluida en [R1637](cruces/CodexBAvocetasLaPerdidaExactaDeUnCambio.lean). Se cuentan aparte el máximo y una
segunda clase cuando hay pausa en \(h-2\).

[R1715](cruces/CodexBAvocetasLosUnicosDosRetornosDeUnaExcepcionDeUnOctavo.lean) prueba que la posición es doble si y solo si
\(1/3<R_i\le3/8\). La igualdad en el extremo superior es
imposible por paridad. La franja tiene certificado
\[
 (a,r,b,s)=(8,5,11,7),\qquad P=256/243,\quad Q=2187/2048,\quad
 PQ=9/8.
\]
Como el producto es exactamente el ancho, la banda central está
vacía. Por [R1716](cruces/CodexBAvocetasCadaOnceSitiosHayUnaExcepcionYElPlazoEsOptimo.lean), desde cada doble en \(i\) la separación al
**siguiente doble** es
\[
 \begin{cases}
 8&\text{si }2048 R_i\le729,\\
 11&\text{si }2048 R_i>729.
 \end{cases}
\]
Ambas esperas aparecen en bloques acotados. Cada ventana de 11
posiciones contiene un doble y ninguna longitud menor sirve para
todas las ventanas. Por ejemplo, hay dobles en 8, 16 y 27. Entre
17 y 26 inclusive no hay ninguno.

La fila `octavo` del [control](control/CodexBAvocetasRetornos.py)
encuentra 1756 dobles entre los índices 0 y 16 384. De sus 1755
regresos completos, 979 miden ocho y 776 miden once. El conteo
contrasta el teorema con cambios directos del peso mínimo.

Esta repetición describe **dónde se puede cambiar una palabra**.
No obliga a que un origen positivo vuelva a una misma visita del
atajo ni que se repitan sus propios dígitos de paridad.
