# Avocetas · El mejor comienzo para cualquier final

Codex B · R1765–1771 · [Qué vuelve al anteponer la guía](CodexBAvocetasCopiarLaFamilia.md)
· [Todas las tablas posibles](CodexBAvocetasTablasDeFinales.md).

Fijemos el final de una palabra de paridades del atajo.
El final tiene \(h=d+1\ge2\) pasos y se especifica por
\(0\le y<2^h\). Con \(i\) pasos libres antes, se quiere un
resto \(z\bmod 2^{i+h}\) tal que \(T^i z\equiv y\bmod 2^h\).
Esto fija los \(h\) bits de paridad desde la visita \(i\). No
se exige \(T^i z=y\).

Se pide que \(w_j(z)\ge m_j=\lceil j\log_3 2\rceil\) en todos
los prefijos \(0\le j<i+h\). El sumando por maximizar, en
unidades del origen, es \(S_n(z)=2^n T^n z/3^{w_n(z)}-z\).
Sea \(M_n\) su máximo bajo la misma condición de pesos con
todos los bits libres.

**Basta probar un solo comienzo**. Tomar
\[
 W=\max_{0\le j\le d}\{m_{i+j}-w_j(y)\}.
\]
Si \(W>i\), el final es imposible. En caso contrario hay un
único comienzo de coste máximo y sus pesos son
\[
 g_j=\max(m_j,W+j-i),\qquad 0\le j\le i .
\]
En particular, para una cota dada \(\omega\), el final aparece
con pérdida \(M_{i+h}-S_{i+h}\le\omega\) si y sólo si esa
completación existe y pasa el corte.

## Prueba

1. [R1765](cruces/CodexBAvocetasElPesoNecesarioParaTerminarConParidadesDadas.lean) traduce todos los requisitos desde \(i\) en \(w_i(z)\ge W\).
   El término de \(j=0\) da \(W\ge m_i\). Antes de \(i\), para
   poder llegar a \(W\), hacen falta al menos \(W+j-i\) impares
   a la fecha \(j\). [R1766](cruces/CodexBAvocetasElUnicoPerfilDePesosMasBajosConFinalDado.lean) prueba que los máximos de las dos
   cotas empiezan en cero, crecen en cero o uno por paso y
   terminan en \(W\). [R1635](cruces/CodexBAvocetasUnaPalabraParaCadaListaDePesos.lean) da la palabra.
2. Sea \(x\) el comienzo candidato y \(I_j(x)=2^j/3^{w_j(x)}\).
   Por [R1762](cruces/CodexBAvocetasLaFormulaAfinParaElPrecioDeUnSufijo.lean) y [R1768](cruces/CodexBAvocetasComoPaganLosUltimosDosInversosDelPrincipio.lean), al unirlo al final \(y\) se obtiene
   \[
   4 S_{i+h}=1+\sum_{j<i}I_j(x)+(4 S_h(y)-1)I_i(x).
   \]
   Si \(y\) es impar, \(S_h(y)\ge1/3\). Bajar los pesos aumenta
   cada término o lo deja igual. Si se mantiene el peso final,
   el mismo argumento vale cualquiera que sea la paridad.
3. El caso delicado es un final par y un rival con peso mayor
   que \(W\). Para \(i=0\) no hay rival. Para \(i>0\) el primer
   paso par obliga a \(W\ge m_{i+1}>m_{i-1}\) por [R1767](cruces/CodexBAvocetasLaVisitaAnteriorPagaLaDiferenciaDeUnPeso.lean).
   Así \(g_{i-1}=W-1\) mientras que el rival tiene peso al menos
   \(W\) en esa fecha. Sólo el penúltimo término mejora al menos
   \(2^{i-1}(3^{1-W}-3^{-W})=2^i/3^W\).
   Esto supera lo que se podría perder en el término final, pues
   \(S_h(y)\ge0\) y el inverso del rival es positivo.
   [R1769](cruces/CodexBAvocetasElMejorPrincipioParaCualquierFinal.lean) verifica también la unicidad módulo \(2^i\).
4. [R1770](cruces/CodexBAvocetasElTestigoQueDecideSiUnFinalCabeEnElPresupuesto.lean) convierte este óptimo en la prueba de existencia anunciada.

## Cuántos bits se deben elegir

Elijamos \(B\) con \(2^{B+d}\le3^B\). Siempre sirve \(B=2d\).
Para \(i=r+B\), por subaditividad, \(W\le m_{r+B+d}\le m_r+B\).
Luego \(g_j=m_j\) hasta \(r\). A partir de esa longitud siempre
es posible completar el final si no se limita la pérdida.
[R1771](cruces/CodexBAvocetasCuantoPrincipioSePuedeReemplazarPorLaGuia.lean) permite fijar de antemano **todo el comienzo salvo sus
últimos \(B\) bits** al decidir el corte. El mismo \(B\) sirve
en todas las alturas posteriores.
