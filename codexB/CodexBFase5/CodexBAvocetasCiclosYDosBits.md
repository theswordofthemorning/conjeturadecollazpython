# Avocetas · Dos bits bastan para acortar una vuelta

Codex B · R1741–1746 · [Palomar de los pesos](CodexBAvocetasPalomarDeLosPesos.md)
· [Precio de cada bloque](CodexBAvocetasTechoDeLaFranja.md).

Para el atajo \(T(2u)=u,\ T(2u+1)=3u+2\), sea \(w_i(y)\) el
número de pasos impares entre \(0\) e \(i-1\) y
\(m_i=\min\{w:3^w\ge 2^i\}\). Se pide \(y>1\) y
\(w_i(y)\ge m_i\) para todo \(0\le i<h\).

**Si \(3y+h+1\le2^L\), en cualesquiera \(2L+2\) posiciones
consecutivas de ese intervalo hay al menos una con \(w_i(y)>m_i\).**
No hace falta suponer una cota de acuerdo, ni que todos los ciclos
positivos estén clasificados, ni que la órbita salga del intervalo.

## Dos puntos periódicos

Supongamos \(0<x<y\), \(T^k x=x,\ T^k y=y\), \(k=m+\ell>0\)
y el mismo peso \(w\) en los \(k\) pasos de ambos. El período
puede ser múltiplo del mínimo. Si \(y=x+2^m t\), sea
\(A=T^m x,\ B=T^m y\). Sean \(E_i(z)\) los enteros dados por
\(2^i T^i z=3^{w_i(z)}z+E_i(z)\).

Los primeros \(m\) bits de paridad coinciden. Los dos finales de
largo \(\ell\) tienen el mismo peso. Al aplicarles la fórmula afín y
restar, [R1741](cruces/CodexBAvocetasLaDiferenciaEnteraAlVolverDespuesDeUnPrefijoComun.lean) y [R1742](cruces/CodexBAvocetasCuantoDebeVariarElFinalDeDosPuntosPeriodicos.lean) dan
\[
 0<2^k-3^w\le(2^k-3^w)t=E_\ell(B)-E_\ell(A)
 \le 3^\ell-2^\ell.
\]
La desigualdad estricta viene de una vuelta positiva. Con
\(\ell=2\), los sumandos para pesos 0, 1 y 2 pertenecen,
respectivamente, a \(\{0\},\{1,2\},\{5\}\). La diferencia es a
lo sumo uno, mientras que \(2^k-3^w\ge5\) para \(k\ge3\) por
reducción módulo ocho. Así, [R1743](cruces/CodexBAvocetasDosUltimasParidadesNoBastanParaQueDifieranDosPuntosDelCiclo.lean) separa dos puntos distintos
ya por su resto módulo \(2^{k-2}\).

## Cuánto hay que observar

Una vuelta desde \(p\), de período \(k\ge3\), tiene \(k\)
rotaciones con el mismo peso. Si \(w_{p+j}=m_{p+j}\) para
\(0\le j\le2k-3\), el palomar de [R1650](cruces/CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo.lean) con \(L=k-2\) da dos
rotaciones congruentes módulo \(2^{k-2}\). Por lo anterior son
iguales. [R1744](cruces/CodexBAvocetasGirarUnCicloConservaElPesoYPuedeAcortarElPeriodo.lean) recorta el período y conserva el punto de partida.
[R1745](cruces/CodexBAvocetasUnaVueltaDentroDeLaGuiaTerminaEnUno.lean) itera el recorte por inducción fuerte. En período uno o dos
alguna de las dos primeras visitas es a lo sumo uno. Antes de
\(h\) todas son al menos \(y>1\).

Si hubiese \(2L+2\) posiciones consecutivas con peso mínimo,
[R1650](cruces/CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo.lean) daría dos visitas congruentes módulo \(2^L\) entre las
primeras \(L+2\). Por [R1647](cruces/CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo.lean) ambas son menores que \(3y+h+1\).
Luego coinciden. Si sus índices relativos son \(i<i+k\le L+1\),
el intervalo visto contiene desde \(i\) hasta
\(i+\max(0,2k-3)\). [R1746](cruces/CodexBAvocetasDosVecesLaLongitudBinariaSinHipotesisDeAcuerdo.lean) concluye por la contradicción anterior.

## Antecedentes y alcance

[Knight](https://www.sciencedirect.com/science/article/abs/pii/S0012365X25004200)
excluye los ciclos positivos altos no triviales. El manuscrito
[Finite approximation bounds for mechanical Collatz itineraries, sección 3](https://rstation.ai/problems/collatz/papers/84)
usa la colisión de estados pequeños y el equilibrio de dos vueltas
completas, y recoge trabajos anteriores sobre el tema. La prueba
de aquí verifica en Lean el recorte a partir de \(2k-3\) transiciones
de la guía y lo aplica dentro de un prefijo que puede tener otros
desvíos. Quedan fuera las vueltas que no presentan ese tramo.
