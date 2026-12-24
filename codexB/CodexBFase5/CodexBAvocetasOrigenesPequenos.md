# Avocetas · Cuánto puede durar una excepción con origen pequeño

Codex B · R1735–1740 · [Copias de la guía](CodexBAvocetasCopiasGuia.md)
· [Cuántas clases existen](CodexBAvocetasGrado.md)
· [Palomar anterior](CodexBAvocetasPalomarDeLosPesos.md).

El grado de la cuenta no dice dónde empieza cada clase.
Fijamos \(h=d+2\) pasos del atajo y \(y>0\) con todos los prefijos
anteriores al último paso firmes. Sea \(M_h\) el [coste máximo](CodexBAvocetasCosteExtremo.md).
Tomamos \(L\ge0\). Sea \(a\) el plazo óptimo para hallar una copia
de los primeros \(L+1\) dígitos de la guía de peso mínimo.

Para cualquier entero \(k>0\), poniendo \(N=k(L+a+2)\), se tiene
\[
 N\le d,\quad 3y+N+2\le2^L
 \quad\Longrightarrow\quad M_h-S_h(y)> k/9.
\]
Basta la cota de tamaño para el bloque inicial. El largo total
\(h\) puede ser arbitrariamente mayor. La prueba es independiente
de los censos, del acuerdo entre plazos y de la existencia o
ausencia de ciclos positivos.

## De una coincidencia de valores a un exceso de peso

En \(L+1+a\) posiciones consecutivas sin exceso, las primeras
\(2L+2\) obligan a coincidir a dos visitas módulo \(2^L\) por
[R1650](cruces/CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo.lean). Sus fechas distan a lo sumo \(L+1\) y ambas visitas son
menores que \(2^L\) por [R1647](cruces/CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo.lean). Coinciden como enteros. La órbita
seguiría repitiéndose a esa distancia \(t\) desde la primera.

En las siguientes \(a\) posiciones, contando desde la primera
visita, [R1733](cruces/CodexBAvocetasElMenorPlazoParaEncontrarElPrefijoCompleto.lean) da una copia del prefijo de largo \(L+1\).
Desde su inicio \(i\), el peso local tras \(t\) pasos tendría que
ser por lo menos \(m_t\) por firmeza y por \(w_i=m_i\). Pero una
vuelta a un entero positivo obliga a \(3^{w_t}<2^t\) para ese
peso local. [R1735](cruces/CodexBAvocetasNingunaVueltaCortaPuedeEmpezarEnUnaCopiaSinExceso.lean) formaliza la incompatibilidad y [R1736](cruces/CodexBAvocetasUnaVentanaDeMinimosNoPuedeDurarTanto.lean) obliga
a un exceso en cada bloque de \(L+1+a\) posiciones.

Se reserva un sitio más al principio del bloque. Por [R1737](cruces/CodexBAvocetasCadaBloqueConUnExcesoInteriorPagaDosFichas.lean) un
exceso y el sitio anterior pagan al menos dos [fichas](CodexBAvocetasDosConjuntos.md)
entre ambos. [R1738](cruces/CodexBAvocetasElOrigenPequenoPagaPorCadaBloqueInicial.lean) suma las fichas y aplica la desigualdad estricta
de [R1669](cruces/CodexBAvocetasUnaCotaParaElPresupuestoDeTodosLosPasosInteriores.lean). Así se obtiene el precio anunciado.

## Una sucesión de escalas arbitrariamente grandes

Si \(a>b\) son los dos denominadores del certificado, entonces
\(L=a-2\) sirve para el prefijo de largo \(a-1\). [R1739](cruces/CodexBAvocetasPlazosArbitrariamenteGrandesQueCuestanElDobleDelDenominador.lean) da tales
\(L\) arbitrariamente grandes. El bloque de pago tiene largo
\(2L+4\). Para \(L\ge8k+4\) se verifica
\(4[k(2L+4)+2]\le L^2\le2^L\). Con \(D=L-2\), [R1740](cruces/CodexBAvocetasOrigenesExponencialmenteGrandesEnUnaSucesionDeLargos.lean) obtiene,
para cada \(k>0\), exponentes \(D\) arbitrariamente grandes con
\[
 0<y\le2^D,\quad d\ge k(2D+8)
 \quad\Longrightarrow\quad M_h-S_h(y)> k/9 .
\]
Así, dado cualquier límite fijo en el origen y en la pérdida,
hay un último largo posible. Esto no acota a la vez todos los
orígenes ni todas las pérdidas.
