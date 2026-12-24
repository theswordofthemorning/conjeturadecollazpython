# Avocetas · Una lista finita de todas las tablas de finales

Codex B · R1772–1782 · [El mejor comienzo](CodexBAvocetasFinalPrescrito.md)
· [Cálculo y esperas](CodexBAvocetasPlazosDeFinales.md).

Se fija un largo de final \(h=d+1\ge2\) del atajo y un
presupuesto racional \(\omega\ge0\), con igualdad incluida.
La tabla \(A_i\) registra todos los \(0\le y<2^h\) realizables
a la vez que se cumplen estas condiciones para algún origen \(z\).

* \(0\le z<2^{i+h}\) y \(T^i z\equiv y\bmod 2^h\).
* \(w_j(z)\ge m_j\) para \(0\le j<i+h\).
* \(M_{i+h}-S_{i+h}(z)\le\omega\) en unidades del origen.

Cada final puede usar un origen distinto. El parámetro común es
el largo \(i\) del comienzo. Preguntamos por la tabla completa,
incluidos los finales que **no** se pueden realizar.

**Se pueden enumerar todas las tablas de todos los largos con un
cálculo finito.** Hay un comienzo de la parte recurrente. A partir
de ahí, dentro de cualquier tramo suficientemente largo, se ve
cada tabla de esa parte. El plazo es uniforme en \(i\), y puede
depender tanto de \(h\) como de \(\omega\).

## Cómo se hace

Elegir \(B\) con \(2^{B+d}\le3^B\), por ejemplo \(B=2d\).
Tratar \(0\le i<B\) por el [óptimo de R1770](CodexBAvocetasFinalPrescrito.md).
Para \(i=r+B\) se usan \(L=B+d\) y la fase inicial
\(\theta=R_r=2^r/3^{m_r}\). Dicha fase está en \((1/3,1]\).
Los pesos exigidos tras el comienzo fijo de largo \(r\) son
\[
 G_j=m_{r+j}-m_r
 =\begin{cases}
 m_j-1&\theta\le1/(3R_j),\\
 m_j&\theta>1/(3R_j),
 \end{cases}
 \qquad 0\le j\le L.
\]
El primer caso no se da para \(j=0\).

1. Cortar el intervalo de fases por los \(1/(3R_j)\). Trabajar
   siempre con intervalos abiertos a izquierda y cerrados a derecha.
   En cada intervalo se usa el mismo vector \(G\) por [R1775](cruces/CodexBAvocetasUnCorteRacionalPorCadaPesoQueSeVaALeer.lean).
2. Ensayar \(0\le v<2^{L+1}\) con \(w_j(v)\ge G_j\) hasta \(L\).
   Da el final \(y=T^B v\bmod 2^h\). Por [R1772](cruces/CodexBAvocetasQueHayQueLeerDelPrincipioCuandoYaSeConoceElFinal.lean) y [R1773](cruces/CodexBAvocetasUnaSolaEscalaParaTodasLasPerdidasDelFinal.lean), al
   anteponer la guía de largo \(r\), la pérdida es \(\theta\tau_G(v)\)
   donde
   \[
   \tau_G(v)=\frac{1+\sum_{j<L} 2^j/3^{G_j}
                   +(2^L/3^{G_L})/3}{4}-S_{L+1}(v).
   \]
   Se conserva \(y\) si alguna de sus opciones satisface
   \(\theta\tau_G(v)\le\omega\). [R1771](cruces/CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia.lean) y [R1774](cruces/CodexBAvocetasUnaPreguntaFinitaSobreTodosLosPrincipios.lean) garantizan las
   dos implicaciones pese a haber fijado el principio.
3. Dentro de cada intervalo basta volver a cortar por
   \(\omega/\tau_G(v)\) para las tarifas positivas. Evaluar
   en el extremo derecho. La igualdad pertenece al intervalo
   anterior. [R1776](cruces/CodexBAvocetasLaParticionDeUnIntervaloPorUnConjuntoFinito.lean), [R1777](cruces/CodexBAvocetasLosMismosCortesParaTodosLosFinales.lean) y [R1778](cruces/CodexBAvocetasTodaLaTablaDeRespuestasEsConstanteEntreCortes.lean) certifican esta partición.
4. Cada intervalo final tiene largo positivo. Por [R1714](cruces/CodexBAvocetasElTechoEsTambienElMinimoLargoDeBloque.lean), las
   fases \(R_r\) entran en él con espera acotada y calculable.
   [R1779](cruces/CodexBAvocetasLasTablasDeTodosLosLargosSeLeenEnUnaListaFinita.lean) da la lista exacta. [R1780](cruces/CodexBAvocetasUnMismoTopeDeEsperaParaTodosLosMapasDeFinales.lean) toma un tope común para
   todas las tablas de la parte recurrente.

## Qué sucede en los primeros largos

[R1781](cruces/CodexBAvocetasTodosLosAciertosDelPrincipioReaparecenJuntos.lean) antepone una copia de toda la familia. A cualquier altura
posterior prefijada se la puede superar conservando todos los
aciertos simultáneamente. Puede haber aciertos adicionales.
Por [R1782](cruces/CodexBAvocetasUnTestFinitoParaCualquierListaDeFinalesPedidos.lean), para exigir sólo la presencia de un conjunto de finales
basta buscar una tabla de la parte recurrente que los contenga.
Para exigir ausencias hay que consultar también las tablas iniciales.

En Lean `Finales` admite cualquier natural \(y\) y sólo depende de
su resto. La lista permite comprobar cualquier condición decidible
sobre las \(2^h\) entradas. El teorema abstracto transfiere además
cualquier predicado, aunque no esté dado un procedimiento para
decidirlo. El resultado deja libres el origen en su período binario
y la identidad de las visitas después del final. No implica que
dos órbitas concretas se reúnan.
