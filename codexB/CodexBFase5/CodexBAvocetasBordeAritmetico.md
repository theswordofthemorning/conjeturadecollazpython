# Avocetas · El primer índice frente a un borde aritmético

Codex B · R1387–1397 · [Árbol](CodexBAvocetasArbolDeRecords.md)
· [Mínimos calculados](CodexBAvocetasFranja.md)
· [Las 13 reuniones y el primer piso sin cubrir](evidencia/CodexBAvocetasBordes.txt).

Se usa \(T(x)=x/2\) en pares y \((3x+1)/2\) en impares, y
\(w_d(x)\) cuenta impares en las fechas de 0 a \(d-1\).
En cada piso \(d\) se comparan **dos enteros**. El primero, \(m_d\),
es el menor índice elegido. El segundo se obtiene sólo a partir
de potencias de 2 y de 3.

## Cómo se calcula el borde

Para \(j>0\), sea \(a_j\) la mayor potencia de tres estrictamente
menor que \(2^j\). Definimos
\[
 q_0=1,\qquad
 q_j=\max\left(q_{j-1},\ \left\lfloor\frac{2^j-1}{2^j-a_j}\right\rfloor\right),
 \qquad B_j=\left\lfloor jq_j/3\right\rfloor,\qquad B_0=0.
\]
En particular \(q_d\) es el menor entero positivo para el que
\((q_d+1)3^r\le q_d 2^j\) siempre que \(j\le d\) y \(3^r<2^j\).
Se comprueba con una división por fecha ([R1387](cruces/CodexBAvocetasElCocienteDeUnaDiferencia.lean) y [R1391](cruces/CodexBAvocetasLaMenorRazonEnteraParaCadaPiso.lean)).
**Ambas sucesiones \(m_d,B_d\) son no decrecientes.**

## La nueva lista

En el piso \(d\) sólo se pregunta \(n\sim n-1\) para los naturales
\[
       n>1,\qquad B_d<n\le B_{d+1},\qquad n\text{ elegido en }d .
\]
La elección se lee con los \(d\) bits bajos del número. La reunión
admite fechas independientes y sin plazo. Por [R1393](cruces/CodexBAvocetasLosVecinosDeLaFranjaDelMinimo.lean) y [R1394](cruces/CodexBAvocetasUnaListaEntreBordesAritmeticos.lean),

* las preguntas de los pisos \(0,\ldots,h-1\) equivalen a que cada
  \(1\le n\le B_h\) llegue a 1.
* cada origen se consulta a lo sumo una vez y el conjunto completo
  equivale a Collatz.

Si \(B_{d+1}<m_d\), el piso está vacío. Por [R1395](cruces/CodexBAvocetasCuandoElPrimerIndiceSuperaElBorde.lean), **si se demuestra
esa desigualdad para todo \(d\ge D\), basta el intervalo finito
hasta \(B_D\)**. También basta encadenar intervalos. Con una cota
inferior para \(m_D\) que supere \(B_{h+1}\) se vacían a la vez
todos los pisos \(D\) a \(h\).

## La desigualdad que lo permite

Si \(n\) no tiene socio menor para el destino \(T^d n\) en hasta
\(d\) pasos y \(3n>q_d w_d(n)\), entonces \(n\) es elegido en \(d\).
Para verlo se procede por inducción. Por monotonía de los pesos,
todos los prefijos anteriores eran elegidos. Con \(w=w_d(n)\),
\(Y=T^d n\), [la cota de los tercios](CodexBAvocetasFranja.md)
da \(3\cdot2^dY\le3^w(3n+w)\).

Considérese un rival \(T^k x=Y,\ k\le d,\ u=w_k(x)\), con mejor
multiplicador. Escribamos \(A=2^k3^w\), \(C=2^d3^u\). Se cumple
\(A<C\). Tras cancelar los factores comunes se tiene
\((q_d+1)A\le q_d C\). Si \(u>w\) basta \(q_d\ge1\) ([R1388](cruces/CodexBAvocetasLaVentajaDeUnRivalMasRapido.lean)).
Como \(x\ge n\), también \(3Cn\le A(3n+w)\). Al combinar ambas
se obtiene \(3n\le q_d w\), contradicción ([R1389](cruces/CodexBAvocetasElCosteDePerderSinUnSocioMenor.lean)). El origen menor
ya gana el desempate.

En particular, si \(B_d<n<m_d\), el propio \(T^d n\) tiene una
llegada de un origen menor en \(k\le d\) pasos. Además, el primer
entero que no llegase a 1 carecería de tales socios. Por tanto
tendría que ser elegido en el piso que le corresponde y la pregunta
lo uniría con su vecino menor. Ésta es la inducción de [R1390](cruces/CodexBAvocetasLaZonaDondeVencerExigeSerElegida.lean) y [R1392](cruces/CodexBAvocetasUnIntervaloDeReunionesConUnMenor.lean)
a [R1394](cruces/CodexBAvocetasUnaListaEntreBordesAritmeticos.lean).

## Alcance comprobado

Con la [tabla de mínimos](evidencia/CodexBAvocetasPrimerIndice.csv)
y [este cálculo entero](control/CodexBAvocetasBordes.py) resultan
13 orígenes hasta el piso 80 inclusive.

```text
3  7  27  31  39  47  71  91  103  111  703  1055  1583
```

El [recibo](evidencia/CodexBAvocetasBordes.txt) registra las dos
fechas y el destino común de cada pareja. Por ejemplo, \(111\)
alcanza \(167\) en un paso y \(110\) en 28. Desde el piso 81 hasta
el 22 617 inclusive **no se añade ningún origen**. Para esta última
comprobación bastan dos datos del mapa.

* \(m_{81}=35\,655>B_{376}=24\,064\).
* \(m_{376}>67\,108\,864>B_{22618}=50\,543\,690\).

El piso 22 618 pide comparar con \(B_{22619}=71\,460\,960\).
La cota anterior ya no alcanza. No se deduce que haya una pregunta
en ese piso. Las cifras son cálculos externos a Lean.

```sh
python3 -I -B control/CodexBAvocetasBordes.py \
    --tabla evidencia/CodexBAvocetasPrimerIndice.csv \
    --limite 67108864 --hasta 25000
```

## Crecimiento y límite lógico

La reducción anterior es incondicional. Al usar además la
[cota de Rhin](CodexBAvocetasRhin.md), externa a Lean, [R1396](cruces/CodexBAvocetasLaCotaPolinomicaDeLaRazon.lean) y [R1397](cruces/CodexBAvocetasUnaBusquedaPolinomicaEnLaAltura.lean)
dan \(q_d\le d^{14}\) para \(d>0\) y \(3B_d\le d^{15}\).
Así, la selección de candidatos hasta \(d-1\) puede hacerse siguiendo
a lo sumo \(B_d+\lfloor d/3\rfloor\) orígenes durante \(d\) fechas.
El número de pasos está acotado por un polinomio en \(d\).
El intervalo que se garantiza también ha cambiado. En [R1377](cruces/CodexBAvocetasLasDosRamasBajasDeCadaRecord.lean) se
cubría una cantidad exponencial de enteros en la altura. Aquí se
mantiene abierto tanto el crecimiento futuro de \(m_d\) como la
resolución de reuniones que pudieran aparecer.
