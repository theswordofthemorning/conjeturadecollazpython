# Avocetas · Criba de la rama inversa a 65 536

Codex B · [Definición de extremo y de atajo](CodexBAvocetasRamaInversa.md)
· [Consecuencia para la guía](CodexBAvocetasGuiaSinAdelanto.md).

Sea \(T\) el mapa abreviado sobre naturales. Fijar \(H\) y un extremo
\(y>H2^H\) de largo \(H+1\). Interesa la primera llegada a \(y\)
con pendiente superior a uno en a lo sumo \(H\) pasos.

## Prueba del filtro

Para esa primera hora \(k\), [R1897](cruces/CodexBAvocetasElPesoEnTodosLosCortesDelPrimerRival.lean) da una hora activa, peso total
\(b=m_k\), y para \(i\le k\) las restricciones
\(m_i\le w_i(x)\le b\le w_i(x)+k-i\).
Cada sufijo propio de largo positivo \(k-i\) tiene peso a lo sumo
\(f_{k-i}\). De otro modo el sufijo solo llegaría antes con
pendiente ganadora. En particular
\(w_i(x)\ge b-f_{k-i}\) para \(0<i<k\).

Poner \(V=\lfloor 2^k y/3^b\rfloor\).
[R1898](cruces/CodexBAvocetasUnaPruebaPorBitsDeLaAusenciaDeAtajo.lean) reduce la pregunta a revisar \(x=V-\delta\) con
\(0\le3\delta\le b\), los filtros anteriores y \(T^k x=y\).
La suficiencia se deduce de que el peso final es \(b\). La necesidad
usa que, para este tamaño de \(y\), la primera llegada por pendiente
es también la primera llegada desde un menor. Así se aplica la cota de
un tercio de unidad de entrada por impar.

## Dos cuentas enteras

* [Barrido](control/CodexBAvocetasCribaDeLaRama.py).
  Se construye \(y\), de 65 601 bits, y se recorre su inversa prescrita.
  Se actualizan cociente y resto y se localizan por búsqueda binaria
  los candidatos de prefijos firmes de 19 pasos. Para \(k<19\) se
  usan todos. Desde un origen módulo \(2^i\) se conocen las primeras
  \(i\) paridades. Todo superviviente de la lectura corta se vuelve
  a comprobar en el entero completo.
* [Contraste](control/CodexBAvocetasContrasteDeLaRama.py).
  Se prescinde de \(y\). Si \(g_i=f_i-f_{i-1}\), poner
  \(A_0=0,\ A_i=2A_{i-1}+g_i3^{f_{i-1}}\), de modo que
  \(2^i y\equiv A_i\bmod 3^{f_i}\). Para una hora activa,
  \(f_k=b-1,\ g_{k+1}=1\). Dividir la congruencia de \(k+1\)
  por dos da \(r=(A_k+2\cdot3^{b-1})\bmod 3^b\).
  Para \(L\le k\) se tiene \(V\equiv-r(3^b)^{-1}\bmod 2^L\).
  Se enumeran directamente los restos de 16 bits que pasan el
  filtro de sufijos. Si se necesita, se extiende la lectura hasta
  \(k\). Se exige que la constante afín coincida con \(r+3^b\delta\).

```sh
python3 -I -B control/CodexBAvocetasCribaDeLaRama.py --horizonte 65536 --bits 19 --salto 4096 --salida /tmp/criba65536.csv
cmp /tmp/criba65536.csv evidencia/CodexBAvocetasCribaDeLaRama.csv
python3 -I -B control/CodexBAvocetasContrasteDeLaRama.py --horizonte 65536 --bits 16 --ancho 384
```

Los dos controles dan **cero atajos**, 24 188 horas activas, última
65 535 y 41 348 tritos. En el [barrido por cortes](evidencia/CodexBAvocetasCribaDeLaRama.csv)
hay 166 707 523 candidatos antes del filtro y 4 884 810 después.
Sólo 10 876 requieren más de 144 pasos. El máximo es 340. El
contraste ensaya 4 166 675 tras un filtro distinto.

El criterio es Lean. La premisa `Dura 65536` es un conteo finito
externo. Por [R1885](cruces/CodexBAvocetasUnaSolaFronteraParaLaPruebaInversa.lean) da el período mínimo simultáneo de [R1881](cruces/CodexBAvocetasLaFormulaCompletaDelPeriodoDeLosDosRelojes.lean) para
**todo** plazo propio con plazo rival hasta 65 536. No decide los
horizontes superiores.
