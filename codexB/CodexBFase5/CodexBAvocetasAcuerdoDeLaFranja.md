# Avocetas · Los dos relojes bajo una cota de pérdida

Codex B · R1830–1836 · [Tamaño del origen](CodexBAvocetasTechoDeLaFranja.md)
· [Plazos del encuentro](CodexBAvocetasPendientesDeLosDosRelojes.md)
· [Cuadrados anteriores](CodexBAvocetasDosRelojes36.md).

Sea \(n>1,\ h=d+2\) y sea \(T\) el atajo. Exigimos
\(3^{w_i(n)}\ge 2^i\) para \(0\le i<h\). El peso cuenta las
visitas impares antes de la fecha \(i\). La pérdida es
\(\Delta=M_h-S_h(n)\) en unidades de origen, con el
[máximo sin límite de tamaño](CodexBAvocetasCosteExtremo.md).

**Si \(\Delta\le2/9\), desde cualquier \(x\ge n\), para todo
\(0\le D,K\le h\), hay acuerdo y período desde el origen.**
La prueba en Lean funciona hasta \(h=301\,993\) **sin hipótesis
de cálculo externas**. Para todos los largos se usa la
[cota de Rhin](CodexBAvocetasRhin.md), con su demostración publicada
fuera de Lean.

El acuerdo compara dos preguntas. En ambas se piden \(i\le D\)
y \(j\le K\) con \(T^i x=T^j b\). La primera exige \(b<x\).
La segunda pide \(3^{w_j(b)}/2^j>3^{w_i(x)}/2^i\), admitiendo
también la igualdad si \(b<x\). El período conserva la primera
respuesta y las de todos los rectángulos menores al pasar de
\(x\) a \(x+2^D3^Kq\), para todo natural \(q\). Se conservan
así las esquinas dentro de la ventana.

Puede haber dos respuestas negativas. Se prueba el acuerdo,
queda por asegurar que para cada \(n>1\) alguna pareja de plazos
dé una respuesta afirmativa.

## Qué intervención tiene un prefijo corto

Sean \(k,L,H\) naturales con \(k\ge1\), \(9\Delta\le k\).
Sea \(B_H\) el [borde de los dos relojes](CodexBAvocetasPendientesDeLosDosRelojes.md).
[R1830](cruces/CodexBAvocetasPasarDelCosteDelPrefijoALosDosRelojes.lean) deduce de [R1749](cruces/CodexBAvocetasElOrigenDeTodaClaseConPocosCambiosCreceExponencialmente.lean) que
\[
 k(2L+2)\le d,\quad 3 B_H+k(2L+2)+2\le 2^L
 \quad\Longrightarrow\quad B_H<n.
\]
Así el acuerdo y el período alcanzan a los dos relojes hasta
\(H\) por [R1593](cruces/CodexBAvocetasElOrdenDePendientesDecideCadaRectangulo.lean) y [R1596](cruces/CodexBAvocetasUnPeriodoDistintoParaCadaRectangulo.lean), sin pedir que el segmento hasta
\(H\) tenga pérdida pequeña.

Para \(m\ge1,\ 1\le k\le2^m\), poner \(H=2^m,\ L=15m+1\).
Bajo Rhin, [R1590](cruces/CodexBAvocetasCompararDosRelojesEnCualquierOrden.lean) da \(3B_H\le H^{15}\). Queda margen para
\(k(30m+4)+2\) porque \(30m+6\le 2^{14m}\). Por [R1831](cruces/CodexBAvocetasUnPlazoExponencialYUnaFranjaQueTambienPuedeCrecer.lean) basta
\[
                 d\ge k(30m+4).
\]
La misma prueba muestra que un desacuerdo en ese cuadrado, para
un origen que cumple los pesos previos, exigiría \(9\Delta>k\).
El presupuesto puede aumentar con el largo.

## Cómo se cubren todos los bordes en dos novenos

1. [R1833](cruces/CodexBAvocetasNingunaInversionEnLaPrimeraCaja.lean) limita la búsqueda de una [inversión](CodexBAvocetasVuelco.md)
   al intervalo \(a\le b\le a+\lfloor i/3\rfloor\) cuando el
   primer origen \(a\) tiene pesos firmes antes de \(i\).
   [R1834](cruces/CodexBAvocetasTodosLosOrigenesQuedanCubiertosHastaDocePasos.lean) descarta todas las inversiones relevantes hasta doce
   pasos para todos los orígenes por encima del uno. Basta tomar
   \(0\le a\le B_{12}=76\) y \(b>1\) en ese intervalo.
2. [R1835](cruces/CodexBAvocetasDosControlesFinitosParaLosOrigenesCortos.lean) comprueba con los filtros de prefijos de [R1754](cruces/CodexBAvocetasUnPrefijoSoloControlaTodosLosLargosPosteriores.lean) que
   \(h\ge13\) fuerza \(n>641=B_{26}\). Desde \(h=27\) se tiene
   \(n>17\,244=B_{108}\). Estas pruebas y el primer cuadrado se
   reducen en el núcleo con `decide +kernel`.
3. [R1832](cruces/CodexBAvocetasDosNovenosHastaElMismoLargoOUnPlazoMayor.lean) usa el [último largo a 44 bits](CodexBAvocetasSeisCierres.md).
   De \(h\ge52\) se sigue \(n>2^{44}>B_{301993}\), sin las
   hipótesis de censo de [R1610](cruces/CodexBAvocetasTresTramosDeFirmesBastanParaTrescientosMilPasos.lean). La conclusión cubre incluso
   relojes mayores que el largo observado cuando \(h<301\,993\).
4. Bajo Rhin, si \(h\ge610\), se usa
   \(m=\lfloor(h-10)/60\rfloor\). Se cumplen \(60m+8\le d\)
   y \(h\le60m+69\le2^m\). [R1836](cruces/CodexBAvocetasEnDosNovenosSeAcuerdaDesdeElPropioOrigen.lean) reúne los tramos y obtiene
   el resultado desde todo \(x\ge n\).

La entrada aritmética exacta es la hipótesis `Rhin` de [R1371](cruces/CodexBAvocetasLaHipotesisDeRhinParaElCorte.lean).
El valor \(13{,}3\) y el rango constan en [Waldschmidt,
sección 12, p. 12-4](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=106).
Aquí se usa sólo la consecuencia de grado entero quince para
el borde. La franja no cubre pérdidas arbitrarias a un largo dado.
