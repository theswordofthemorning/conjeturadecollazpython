# Avocetas · El coste del sumando por bloques de paridades

Codex B · R1612–1618 · [La cota inicial](CodexBAvocetasFranja.md)
· [Cálculo independiente](control/CodexBAvocetasCoste.py)
· [Tablas](evidencia/CodexBAvocetasTablaDeCostes.csv).

Sean \(n,d\) naturales. Usamos \(T\) con división por dos también
en la rama impar. Contamos \(w_j\) impares en los tiempos de 0 a
\(j-1\) y escribimos
\[
 2^jT^j n=3^{w_j}n+e_j,\qquad
 r_j=\frac{2^j}{3^{w_j}},\qquad S_j=\frac{e_j}{3^{w_j}} .
\]
Así \(r_j\) es la inversa de la pendiente y \(S_j\) es el efecto de
los sumandos afines medido en unidades de la entrada. El supuesto
es \(r_j\le1\) para **todo \(0\le j<d\)**. El paso final puede cruzar.

**[R1618](cruces/CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil.lean) da \(S_d<759d/5000+3/2\) para todo \(d\)**. Para plazos
cortos se puede tomar también el mínimo con \(w_d/3\) de [R1378](cruces/CodexBAvocetasUnTercioPorCadaPasoImpar.lean).
El cálculo de los bloques y la prolongación a todos los largos
están en Lean con aritmética exacta.

## Una suma telescópica

En un paso par, \(r_{j+1}=2r_j\) y \(S_{j+1}=S_j\). En uno impar,
\(r_{j+1}=2r_j/3\) y \(S_{j+1}=S_j+r_j/3\). En ambos casos
\(4(S_{j+1}-S_j)=2r_j-r_{j+1}\), luego [R1612](cruces/CodexBAvocetasLosInversosMidenElSumandoDeUnaTrayectoria.lean) obtiene
\[
 4S_d=1+\sum_{j=0}^{d-1}r_j-r_d.
\]
Esto ya prueba \(4S_d<1+d\).

## El máximo de un bloque

En un bloque de \(B\) índices consecutivos elegimos la posición
\(p\) del mayor \(r\). Para el índice situado \(i\ge0\) posiciones
después, la razón respecto al máximo es \(2^i/3^u\le1\), con \(u\)
entero no negativo. Para uno situado \(j>0\) posiciones antes la
razón es \(3^v/2^j\le1\). Por [R1613](cruces/CodexBAvocetasLasDosDistanciasAlMayorInverso.lean) se acotan por
\[
 F_i=\frac{2^i}{\min\{3^u:3^u\ge2^i\}},\qquad
 G_j=\frac{\max\{3^v:3^v\le2^j\}}{2^j}.
\]
El mayor \(r\) es a lo sumo uno. Al contar desde \(p\) en círculo,
la casilla \(i\in[0,B)\) usa \(F_i\) si sigue al máximo y
\(G_{B-i}\) si se ha vuelto al comienzo. Cada posición se usa una
vez. Para \(Q=10^9\), [R1614](cruces/CodexBAvocetasUnaRuedaParaLasDosDistancias.lean) y [R1615](cruces/CodexBAvocetasElCosteDeUnBloqueDePrefijos.lean) dan la cota entera
\[
 Q\sum_{\text{bloque}}r_j\le
 U_B=\sum_{i=0}^{B-1}\big(1+\max(\lfloor QF_i\rfloor,
                                    \lfloor QG_{B-i}\rfloor)\big).
\]
El control calcula por separado cada posición posible de \(p\).
En cada una de las once tablas elegidas, el máximo entre todas
las sumas por posición coincide con la cota \(U_B\).

## Cómo se cobran los restos

Si ya se sabe \(Q\sum_{j<d}r_j\le A d+E\) a todas las longitudes y
\(U_B\le C B\), con \(C\le A\), se retiran bloques completos de
\(B\) por el final y se aplica la cota anterior al resto. El nuevo
precio es \(Cd+E+(A-C)(B-1)\) ([R1616](cruces/CodexBAvocetasReunirLosBloquesSinCobrarDosVecesElResto.lean)).
Se empieza por \(A=Q,E=0\). [R1617](cruces/CodexBAvocetasUnaCotaParaCualquierLargoConTablasDeOchentaYCuatro.lean) y [R1618](cruces/CodexBAvocetasMenosDeSetecientosCincuentaYNuevePorCadaCincoMil.lean) verifican los largos
\(2,3,5,8,11,19,46,65,84,485,1054\), en ese orden. En la última
fila se redondea la tasa hacia arriba para simplificar la expresión.
El resultado es
\[
 Q\sum_{j<d}r_j\le607\,200\,000\,d+4\,854\,415\,370 .
\]
Al sustituir en la identidad y usar \(r_d>0\) se obtiene la cota.

## Reproducción

Desde la carpeta de la fase se generan las tablas y, por separado,
[las entradas extremas](evidencia/CodexBAvocetasCostesExtremos.csv).
La última columna da \(\lfloor 10^9 S_d/d\rfloor\). Las columnas de
recuento se llenan sólo donde se revisan todos los restos.

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasCoste.py --literal 18 \
  --alturas 19 46 65 84 108 485 552 1054 2456 \
  --tabla "$t/tabla.csv" --extremas "$t/extremas.csv"
cmp "$t/tabla.csv" evidencia/CodexBAvocetasTablaDeCostes.csv
cmp "$t/extremas.csv" evidencia/CodexBAvocetasCostesExtremos.csv
```
