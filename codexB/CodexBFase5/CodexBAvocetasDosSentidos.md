# Avocetas · Una progresión sin reuniones en todo el rectángulo

Codex B · [El reloj del rival](CodexBAvocetasRelojDelRival.md)
· [La rama inversa](CodexBAvocetasRamaInversa.md)
· [El bloque divisible por tres](CodexBAvocetasRestarElBloque.md).

## Resultado

Para el mapa \(T\), fijar dos plazos \(D,H\). Se pregunta si hay
\(x<n\) con \(T^k x=T^d n\) para algún \(0\le d\le D,\ 0\le k\le H\).
El reloj rival puede superar al propio.

Si el [examen de distancias](CodexBAvocetasRelojDelRival.md) hasta
\(H\) es negativo, [R1935](cruces/CodexBAvocetasUnRectanguloVacioEnTodaLaProgresionDesdeCiertaAltura.lean) da una progresión completa sin reuniones
en ese rectángulo por encima de `borde H`. Su paso es

\[
  P=2^D3^{f_{H+1}},\qquad f_i=\lfloor i\log_3 2\rfloor .
\]

Por los [dos cálculos enteros](CodexBAvocetasFasesPorDistancia.md)
la conclusión se aplica a **cada \(D\)** con \(H=32\,000\,011\).
La premisa numérica es externa a Lean. Una misma progresión sirve
para todos los plazos menores. No se afirma que un origen fijo de
la progresión sirva al aumentar \(D\) sin límite.

## La clase elegida

Se exige a \(n\) ser extremo inverso de largo \(H+1\) y seguir la
guía de peso mínimo por \(D\) pasos. [R1934](cruces/CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna.lean) concatena las dos palabras
de paridades y prueba que hay un solo \(r<P\) para el que los
orígenes son exactamente \(r+Pq\), \(q\ge0\). En efecto la palabra
directa fija el resto binario y la inversa fija el ternario. Los
módulos son coprimos y el desplazamiento común conserva ambas.

## Por qué incluye a un rival más lento

Si el primer ganador por comparación usa \(k\le d\), vale [R1922](cruces/CodexBAvocetasLosPasosDelRivalDanElLargoExactoDeLaPruebaPorDistancia.lean).
Si \(k=d+s\) con \(s>0\), el retraso es activo. Poner \(L=s-1\).
Se retrocede hasta disponer de la rama inversa de largo \(s+1\).
Tras sus dos primeros pasos queda un origen \(z\equiv1\bmod3\)
con \(T^L z=n\) y pesos \(f_L-f_{L-i}\).

* La visita \(z\) tiene fase \(\alpha=2^L/3^{f_L}\in[1,3/2)\).
  [R1931](cruces/CodexBAvocetasProlongarLaRamaInversaConLaGuiaDirecta.lean) prueba que al seguir hasta \(T^d n\) conserva la franja
  completa, pues \(I_{L+i}(z)=\alpha R_i\) para \(0\le i\le d\).
* El rival empieza por un impar. Al quitar ese paso, el tramo
  restante desde \(T x\) tiene largo \(A=k-1=L+d\) y peso final
  \(f_L+m_d\), igual al de \(z\).
* Si en alguna fecha \(i\) su peso parcial fuera menor, entonces
  \(I_i(T x)\ge3I_i(z)>\alpha\). Al dividir la inversa final
  \(\alpha I_d(n)\) por esa cantidad, el sufijo tendría pendiente
  mayor que la de \(n\) y llegaría antes. [R1930](cruces/CodexBAvocetasElSufijoQueGanaCuandoElRivalQuedaPorDebajoDelPerfil.lean) lo excluye.
* [R1932](cruces/CodexBAvocetasElRelojMasLargoTambienDejaUnaDistanciaCuatroModuloSeis.lean) aplica ahora la misma distancia \(j=T x-z\equiv4\bmod6\),
  con \(8j\le3A\), que habría detectado el examen.

Finalmente [R1933](cruces/CodexBAvocetasLaMismaPruebaProtegeElRectanguloDeLosDosRelojes.lean) pasa de una reunión real a un ganador por
comparación. Para \(d\ge H\) basta [R1918](cruces/CodexBAvocetasSiLosPrefijosNoTriplicanHayUnRivalDePendienteMayor.lean). Si \(d<H\) basta el borde
del reloj rival por [R1851](cruces/CodexBAvocetasElAcuerdoEnUnDestinoPrescrito.lean). Así la progresión excluye también los
destinos propios de fechas muy superiores a \(H\).
