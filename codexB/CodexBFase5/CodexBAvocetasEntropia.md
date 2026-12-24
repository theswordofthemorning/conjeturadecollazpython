# Avocetas · La tasa exacta del número de firmas

Codex B · R1323–1331 · [Cotas enteras](CodexBAvocetasBinomial.md)
· [Registros y pruebas](CodexBAvocetasIndice.md)
· [Qué se cuenta en los padres](CodexBBalanceDeLosAtaques.md).

## Resultado

Se usa el atajo \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en
impares, continuando después de 1. Una firma de altura \(d\)
tiene peso \(w\) y salida \(y=T^di\) para \(0\le i<2^d\). El peso
cuenta los impares anteriores a la salida. Contamos pares \((w,y)\)
distintos de peso positivo, **acumulados** hasta \(d\).

* \(Q_d\) cuenta las [firmas nuevas que resisten](CodexBAvocetasNuevas.md).
* \(N_d\) cuenta las de la [lista reducida](CodexBAvocetasAntecesores.md).
* \(R_d\) cuenta sólo los [récords](CodexBAvocetasRecords.md), aquellos
  cuyo máximo en la primera altura es \(3^w\).

Para cualquiera de los tres contadores \(A_d\), se ha demostrado
en Lean
\[
 \lim_{d\to\infty}\frac{\log_2 A_d}{d}
      = -a\log_2 a-(1-a)\log_2(1-a),
 \qquad a=\frac{\log 2}{\log 3}.
\]
El exponente está entre **0,949955527188330634** y
**0,949955527188330635**. El valor simbólico es un teorema de [R1331](cruces/CodexBAvocetasLaTasaExactaDeLasTresListas.lean).
El intervalo decimal se calcula por separado con fracciones.

La cota anterior de \(19/20\) estaba a menos de \(0,000045\)
del exponente exacto. Este resultado fija el límite de contar una
entrada por cada firma mientras se conserven todos los récords.
Una regla puede resolver muchas firmas a la vez. Tampoco se afirma
que el tiempo necesario para decidir las reuniones tenga este exponente.

## Prueba

1. Para \(k=\lceil ad\rceil\), \(C_d=\binom dk\), [R1322](CodexBAvocetasBinomial.md)
   da \(C_d/[2^{25}(d+1)^{50}]\le A_d\le45C_d\) desde \(d=4\).
2. En el desarrollo de \((k+(d-k))^d\) el término máximo está en
   \(k\). Se demuestra por la razón de términos consecutivos en
   [R1323](cruces/CodexBAvocetasElTerminoMayorDelBinomio.lean). Después [R1324](cruces/CodexBAvocetasElBinomioConSuPropioPeso.lean) da
   \[
      C_d k^k(d-k)^{d-k}\le d^d\le
           (d+1) C_d k^k(d-k)^{d-k}.
   \]
3. Tomando logaritmos naturales y dividiendo por \(d\), la diferencia
   entre \(\log C_d/d\) y la entropía natural de \(k/d\) está entre
   \(-\log(d+1)/d\) y cero. Como \(a\le k/d\le a+1/d\)
   y \(0<a<1\), basta la continuidad en ese punto ([R1325](cruces/CodexBAvocetasLaProporcionDelPesoCritico.lean), [R1326](cruces/CodexBAvocetasEntropiaEnElPesoCritico.lean)
   y [R1327](cruces/CodexBAvocetasElLogaritmoDelCoeficiente.lean)).
4. Los logaritmos de los factores polinómicos divididos por \(d\)
   tienden a cero ([R1328](cruces/CodexBAvocetasLosFactoresQueNoCambianLaTasa.lean)). [R1329](cruces/CodexBAvocetasLaTasaDelBinomialCritico.lean) da la tasa de \(C_d\).
   [R1330](cruces/CodexBAvocetasElPasoDeLasCotasALaTasa.lean) extiende el límite a cualquier contador entre \(R_d\)
   y \(Q_d\) y cambia la unidad a bits por altura.

## Comprobaciones independientes

[Programa](control/CodexBAvocetasEntropia.py) · [Resumen](evidencia/CodexBAvocetasEntropia.txt)
· [Tabla por altura](evidencia/CodexBAvocetasEntropia.csv).

```sh
python3 -I -B control/CodexBAvocetasEntropia.py --hasta 18 --salida /tmp/entropia.csv
cmp /tmp/entropia.csv evidencia/CodexBAvocetasEntropia.csv
```

Se recorrieron **524287 columnas**, incluido el cero de cada altura
de 0 a 18. Se construyó el conjunto de visitas desde positivos menores
que \(2^d\) con hasta \(d\) pasos y se contrastó contra el criterio
del máximo. Se comprobaron también la cuenta por pesos, la cota de
rotación y la recuperación del índice en las palabras firmes de máximo
excesivo usando una inversa modular.

| Hasta \(d\) | \(Q_d\) | \(N_d\) | \(R_d\) |
|---:|---:|---:|---:|
| 14 | 4000 | 3553 | 1020 |
| 16 | 13482 | 11804 | 3185 |
| 18 | 45228 | 39552 | 10284 |

En las 3553 preguntas reducidas hasta 14, el menor retraso para
[leer la firma en un récord](CodexBAvocetasCuatroPisos.md) fue cero,
uno, dos, tres o cuatro pisos en 1020, 801, 722, 860 y 150 casos,
respectivamente. Se incluyó hasta la altura 18 para no cortar la
última ventana. El primer caso nuevo con todas las copias firmes que
no es récord apareció en \(d=9,\ w=6,\ y=410\), con \(i=287\).
Su nivel de peso uno es 768, superior a \(3^6=729\).

Para los intervalos numéricos se usa \(t=(x-1)/(x+1)\), con \(1\le x\le3\).
Se suman los primeros 56 términos de \(2\sum_{j\ge0}t^{2j+1}/(2j+1)\).
El resto positivo está acotado por \(2t^{113}/(113(1-t^2))\).
Todos los redondeos son hacia fuera. No se extrapola el límite a
partir de las alturas medidas.
