# Avocetas · Cinco fechas posibles para los empates finales

Codex B · [La primera discrepancia](CodexBAvocetasPrimerDesacuerdo.md)
· [Las ocho filas con exceso acotado](CodexBAvocetasOchoEmpates.md)
· [Comprobación de las distancias impares](CodexBAvocetasDistanciasImpares.md).

En naturales se usa \(T(2v)=v,\ T(2v+1)=3v+2\). Sea \(w_i(z)\) el
número de impares entre las primeras \(i\) entradas e \(I_i(z)=2^i/3^{w_i(z)}\).
Se consideran \(n,n+j\) con primera reunión a igual peso en \(L\),
\(w_i(n)\le w_i(n+j)\) para \(i\le L\) y una fase \(1\le\alpha<3/2\)
con \(I_i(n)\le\alpha<3I_i(n)\) en esas mismas posiciones.

Si los pesos empatan en \(i<L\), sean \(r=L-i\),
\(D=T^i(n+j)-T^i n\) y \(\beta=\alpha/I_i(n)\).
[R2079](cruces/CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar.lean) acota todas las opciones en los últimos \(H\) pasos, bajo las
hipótesis `Test H J` y `Filtro J`. El exceso intermedio de impares
puede ser arbitrariamente alto en el enunciado.

| Pasos restantes \(r\) | Separación \(D\) | Intervalo necesario de \(\beta\) |
|---:|---:|---|
| 32 | 9 | \([2,9/4)\) |
| 33 | 6 | \([4/3,3/2)\) |
| 34 | 12 | \([8/3,3)\) |
| 35 | 8 | \([16/9,2)\) |
| 37 | 11 | \([2,3)\) |

## Por qué quedan esas fechas

* Para cualquier corte, [R2072](cruces/CodexBAvocetasLaSumaDeUnFinalDespuesDeCualquierVisita.lean) y [R2073](cruces/CodexBAvocetasCualquierEmpateCercanoAlFinalTieneUnaDistanciaAcotada.lean) acotan el desplazamiento
  corregido por \((2J+1)q\) de forma estricta, donde
  \(q=3^{w_i(n+j)-w_i(n)}\). En un empate \(q=1\) y \(D\le2J\).
* Si \(D\) es impar, la guía debe dar un paso par frente al impar
  del rival. Luego \(\beta\ge2\) y el paso anterior de la guía fue
  impar. Por [R2074](cruces/CodexBAvocetasLasDosClasesImparesAlVolverAIgualPeso.lean) el rival ya dio algún paso impar y su visita
  no puede ser múltiplo de tres. Quedan \(D\equiv3,5\bmod6\).
* [R2075](cruces/CodexBAvocetasElLectorDirectoTambienPermiteExigirLaFechaExacta.lean) y [R2076](cruces/CodexBAvocetasLosDosImparesDistinguidosEnUnEmpateInterior.lean) verifican las fechas exactas para nueve y once.
  [R2077](cruces/CodexBAvocetasUnaPruebaFinitaParaTodosLosEmpatesImparesCercanosAlFinal.lean) aplica el descarte de los otros impares admisibles.
* Si \(D\) es par, los pasos coinciden en paridad y hay otro empate
  un paso después. Con bit común \(b\), las fórmulas
  \(2D'=3^bD\) y \(2\beta'=3^b\beta\) de [R2078](cruces/CodexBAvocetasLasTresPosibilidadesDeUnEmpateQuePrecedeAOtro.lean) y [R2079](cruces/CodexBAvocetasRetrocederPorLosEmpatesDeSeparacionPar.lean) sólo dejan
  las tres filas pares al retroceder desde las impares.

Para \(H=108\,013\), \(J=24\,580\), [R2019](cruces/CodexBAvocetasLaFronteraExactaDeLaSumaYLaProteccionDeLosRelojes.lean) demuestra `Test H J`
en Lean. El [recuento completo](CodexBAvocetasDistanciasImpares.md)
de `Filtro J` se cotejó con dos programas. [R2081](cruces/CodexBAvocetasLosDosRestosSeMiranPorTramosCortos.lean) certifica en Lean
el primer tramo de ese recuento. La aplicación de la tabla al
horizonte completo aún usa el cálculo externo. No asegura que exista
una reunión que empiece a distancia cuatro módulo seis.
