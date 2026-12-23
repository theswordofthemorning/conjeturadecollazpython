# R123 · La separación entre las dos pendientes en todos los pesos

**Codex B · 22 de diciembre de 2026. Demostrado en Lean.**
[R41](CodexBArbolLevantado.md) · [Aplicación a la cartografía](CodexBUnoOInfinitos.md)

Para todo a natural y \(b\ge1\),
\[
     3^b<2^a \quad\Longrightarrow\quad
     2^a\le 2^{\max(2,b)}(2^a-3^b).
\]
[Enunciado sin hipótesis externas](cruces/CodexBBrechaSinHipotesis.lean#L62).
La forma \(b=1,a=2\) explica el 2 dentro del máximo.
La [vía escrita anterior](CodexBArbolLevantado.md#prueba-de-la-separación)
usaba la estimación más fuerte de Ellison. Aquí se demuestra sólo lo
necesario para las pendientes, con una construcción de aproximaciones
simultáneas. No se reclama una mejora sobre las cotas de la literatura.

## Dos logaritmos con el mismo coeficiente

Escribe \(D=1+10m\), \(L=\operatorname{mcm}(1,\ldots,D)\).
Se cumple \(L\le4^D\). Al pasar de \(\lceil D/2\rceil\) a D se añade
como máximo una potencia de cada primo al mínimo común múltiplo.
Si se añade, la suma de ambas mitades tiene un acarreo para esa
potencia y el primo divide al coeficiente binomial de las dos mitades.
[Demostración inductiva](cruces/CodexBDenominadorComun.lean#L29).

En el intervalo \([8,12]\) se toman
\[
 f(t)=\frac{(t-8)^2(9-t)^3(12-t)^4(t-10)}{t^5},
 \qquad G(t)=(9-t)f(t)^{2m}.
\]
Se usó una búsqueda numérica para elegir factores. La prueba del
resultado se hace con identidades exactas. La expansión de f en las
potencias de \(-t\) y de \(-72/t\) sólo usa coeficientes naturales.
La misma propiedad se conserva por suma y producto, y G tiene
exponentes de valor absoluto a lo sumo D.
[Álgebra](cruces/CodexBFormasSimultaneas.lean) y
[polinomio elegido](cruces/CodexBTresExtremos.lean).

Una primitiva F de \(LG(t)/t\) toma en \(t=8,9,12\) valores de
la forma \(A\log t+k_t\), con los \(k_t\) enteros y
\(0\le A\le LG(-1)\). Los tres extremos dividen 72. Al integrar
un monomio de exponente no nulo sólo se divide por un entero que
divide L. El término constante de G da el único logaritmo.
[Prueba por inducción sobre la expresión](cruces/CodexBPrimitivaComun.lean).

## Error con signo

\(|f(t)|\le1/1500\) en todo el intervalo. La prueba multiplica por
\(t^5\) y en cada tramo \([k,k+1]\) escribe el polinomio de la
desigualdad como una combinación no negativa de
\((t-k)^i(k+1-t)^{10-i}\).
[Los cuatro certificados](cruces/CodexBIntervaloDeLosLogaritmos.lean).
Como \(f(-1)=25447851000<2^{35}\), se obtiene \(A\le2^{90m+6}\).

El teorema del valor medio y el signo de \(9-t\) dan
\[
 0<F(9)-F(8)\le4/2^m,\qquad
 -12/2^m\le F(12)-F(9)\le0.
\]
[Prueba de las dos aproximaciones](cruces/CodexBDosAproximaciones.lean).

## Cómo se usa el signo

Las potencias con \(b\le4096\) se cubren con el [certificado de R41](cruces/CodexBBrechaRelativa.lean#L19).
Si \(a\ge2b\) y \(b\ge4096\) basta \(2^a\ge 2\cdot3^b\).
Para \(a<2b\), \(3^b<2^a\) implica \(3b<2a\) elevando al cuadrado.
Sean \(U=2a-3b>0,\ V=2b-a>0\). Ambos son menores que b. Se tiene
\[
 \delta=a\log 2-b\log 3=U\log(12/9)-V\log(9/8)>0.
\]
Elige \(m=\lfloor b/128\rfloor\). Desde \(b=4096\) se cumple
\(32b\le2^m\). Por tanto
\[
   -1/2\le U(F(12)-F(9))-V(F(9)-F(8))= A\delta+k <0
\]
con k entero. Como \(A\delta\ge0\), se sigue \(k\le-1\) y
\(A\delta\ge1/2\). En particular \(2^{b-1}\delta\ge1\).
[Separación logarítmica](cruces/CodexBSeparacionLogaritmica.lean#L75).

Finalmente \(\delta\le(2^a-3^b)/3^b\), de donde
\(3^b\le 2^{b-1}(2^a-3^b)\). Se suma la diferencia para obtener
la cota solicitada. [Cierre de la hipótesis de R41](cruces/CodexBBrechaSinHipotesis.lean).
Esta parte sólo trata la orientación \(3^b<2^a\).
