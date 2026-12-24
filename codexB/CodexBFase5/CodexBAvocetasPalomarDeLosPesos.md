# Avocetas · El precio de evitar una visita repetida

Codex B · R1646–1654 · [Coste extremo](CodexBAvocetasCosteExtremo.md)
· [Vuelco de pendientes](CodexBAvocetasVuelco.md)
· [Datos para los saltos](CodexBAvocetasSaltosDelMapa.md).

Sea \(T\) el atajo en los naturales. Escribimos \(w_i\) para el número
de impares antes de la fecha \(i\), \(r_i=2^i/3^{w_i}\) y
\(S_i=r_iT^i(n)-n\), en unidades del origen.
Suponemos \(n>1\), \(r_i\le1\) para \(i<h\), \(3n+h+1\le2^L\)
y [acuerdo](CodexBAvocetasSaltoDelCuadrado.md) en el cuadrado
de lado \(L+1\) o mayor. Con \(B=2L+3\), resulta
\[
 S_h(n)<\frac{(6831B-5000)h+72500B}{45000B}.
\]
La corrección a la tasa de [bloques](CodexBAvocetasCostePorBloques.md)
es \(1/(9B)\). Se gana una cantidad que crece con el tiempo aunque
el cálculo de \(L\) sólo use el tamaño del origen y el plazo.

## Por qué el palomar sirve aquí

1. [R1646](cruces/CodexBAvocetasUnaVisitaNoSeRepiteDentroDelCuadrado.lean) excluye dos visitas iguales separadas por entre uno y
   \(L+1\) pasos. Antes de \(h\) las visitas son al menos \(n\).
   Una vuelta de longitud \(k\) sobre valores mayores que uno
   obliga al multiplicador a cruzar por debajo de uno. El acuerdo
   daría un valor menor en ese ciclo incluso al partir de su mínimo.
2. Sea \(m_i=\lceil i\log_3 2\rceil\). En cada fecha \(p<h\)
   de peso mínimo \(w_p=m_p\) vale \(1/3<r_p\le1\), y
   \(T^p(n)<3n+h+1\) por [R1647](cruces/CodexBAvocetasLaAlturaDeUnaVisitaDePesoMinimo.lean). Sus \(L\) bits bajos identifican
   la visita entera.
3. Si los pesos son mínimos de \(p\) a \(p+L\), los pesos locales
   \(u_i=w_{p+i}-w_p\) están entre \(m_i-1\) y \(m_i\).
   Además las listas están ordenadas coordenada a coordenada por
   \(r_p\), pues \(u_i\) es el mínimo entero \(u\ge0\) con
   \(2^i r_p\le3^u\). Por [R1648](cruces/CodexBAvocetasComoSeOrdenanDosTrozosDePesoMinimo.lean) y [R1649](cruces/CodexBAvocetasUnNumeroEntreCeroYElLargoParaTodaLaVentana.lean) la suma de los \(m_i-u_i\)
   para \(1\le i\le L\) identifica toda la lista. Hay **a lo sumo
   \(L+1\) listas**. [R1635](cruces/CodexBAvocetasUnaPalabraParaCadaListaDePesos.lean) convierte listas iguales en visitas
   iguales módulo \(2^L\).
4. Una racha de \(2L+2\) pesos mínimos seguidos daría \(L+2\)
   inicios y forzaría precisamente esa repetición. [R1650](cruces/CodexBAvocetasCuantasFechasSeguidasPuedenTenerPesoMinimo.lean) obliga
   entonces a que falte al menos un peso mínimo en cada racha.

## Cuánto cuesta la falta

Para \(h=d+1\) elegimos una entrada extrema \(a\) y escribimos
\(\delta_i=r_i(a)-r_i(n)\ge0\) para \(i\le d\).
En cada bloque de \(B\) fechas de \([0,d)\) dejamos libre
la primera para tener disponible el vecino anterior. En las demás
hay una fecha \(i\) con peso excesivo. Si ya lo era en \(i-1\),
cada diferencia aporta al menos \(2/9\). Si acaba de aparecer
el exceso, el mínimo se quedó quieto y \(\delta_i>4/9\).
[R1651](cruces/CodexBAvocetasElPrecioDeDosSitiosVecinos.lean) suma así al menos \(4/9\) entre los dos sitios.

Por [R1638](cruces/CodexBAvocetasElPrimerDesvioCuestaMasQueLosSiguientes.lean) el máximo \(M_h\) satisface
\(M_h-S_h(n)\ge\sum_{i<d}\delta_i/4\).
[R1652](cruces/CodexBAvocetasLaPerdidaObligatoriaPorCadaBloqueCompleto.lean) cobra los bloques completos sin superposición y obtiene
\(9(M_h-S_h(n))\ge\lfloor d/B\rfloor\).
Basta usar \(h\le B(1+\lfloor d/B\rfloor)\) y
\(5000M_h<759h+7500\). [R1653](cruces/CodexBAvocetasLaTasaQueImponeElTamanoDelOrigen.lean) incluye \(h=0\) por separado.

## Cómo cambia la cota finita

Sea \(Q_H\) el coeficiente que separa las dos pendientes y
\(U_H=\lfloor(Q_H(759H+7500)-1)/5000\rfloor\). Para elegir \(L\)
se pide \(3U_H+H+1\le2^L\). El [vuelco](CodexBAvocetasVuelco.md)
ya obligaba a que ambos orígenes estuviesen bajo \(U_H\).
Ahora [R1654](cruces/CodexBAvocetasElBordeQueAprovechaLaFaltaDeCiclosCortos.lean) prueba que basta disponer del acuerdo para todos los
plazos hasta el origen
\[
 \left\lfloor\frac{Q_H((6831B-5000)H+72500B)-1}{45000B}\right\rfloor
\]
y del cuadrado de lado \(L+1\) para obtener el de lado \(H\).
El argumento usa únicamente ciclos cortos que el cuadrado previo
ya permite excluir. Queda abierta la extensión a plazos arbitrarios.
