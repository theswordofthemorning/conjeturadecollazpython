# Avocetas · Dos límites en una misma pareja

Codex B · [Lectura inversa](CodexBAvocetasExcesoSinDistancia.md)
· [Dos millones de distancias](CodexBAvocetasFasesPorDistancia.md)
· [Plazos uniformes](CodexBAvocetasPlazosUniformes.md).

Si existe un plazo rival uniforme \(H\), [R1990](cruces/CodexBAvocetasDosCondicionesSimultaneasParaUnPlazoUniforme.lean) obliga a que haya
una pareja \(n,n+j\) de la franja con reunión ordenada en \(L<H\),
\(8j\le3L\), \(j\equiv4\bmod6\). En **esa misma pareja** hay una
fecha \(0<i<L\) que satisface los dos límites del nivel elegido.

| Evidencia | Distancia al inicio | Exceso de impares en \(i\) | Visita del vecino en \(i\), con \(z=T^i n\) |
|---|---:|---:|---:|
| Núcleo de Lean | \(j\ge24\,580\) | al menos 7 | \(\ge2187z+1093\) |
| Con los dos recuentos externos | \(j\ge12\,000\,004\) | al menos 12 | \(\ge531\,441z+265\,720\) |

La primera columna numérica se obtiene redondeando al siguiente
resto cuatro módulo seis. Para la altura, [R1988](cruces/CodexBAvocetasUnaCotaParaElTamanoDeLaExcursionDelVecino.lean) usa
\(2T^i(n+j)+1\ge3^{h_i}(2T^i n+1)\). En ambos niveles se excluye el
único vecino permitido por el tope de exceso, el seis, porque no tiene
el resto exigido.

## Contraste de la nueva premisa externa

[Lector por diferencias](control/CodexBAvocetasLecturaInversaPorExceso.py)
· [Lector por fórmulas afines](control/CodexBAvocetasContrastePorSufijos.py)
· [Datos](evidencia/CodexBAvocetasLecturaInversaPorExceso.csv).

El primer lector aplica la recurrencia de [R1984](cruces/CodexBAvocetasLosCincoEnterosQueVuelvenDesdeLaReunion.lean). El segundo guarda
dos sufijos afines independientes, de igual largo \(r\), con
numeradores \(Pz+C\) y \(Ry+F\) y denominador \(2^r\). Anteponer
el bit \(a\) sustituye \(P,C\) por \(3^aP,2C+aP\), y de manera
análoga para el vecino. Se exige \(R\le P\le3^E R,\ C>F\) y
\(R\mid C-F\), ya que \(Ry=Pz+C-F\). La fase final \(\beta\)
da para \(P\) la mayor potencia de tres a lo sumo \(\beta 2^r\).
El lector divide **el intervalo de fases finales** según ese corte.

Ambos cálculos concuerdan en todos los niveles de exceso de 0 a 11.
Para 11 hubo 16 693 520 estados sin contar la raíz, profundidad
máxima 293 y anchura máxima 259 516. La única entrada detectada es
la de seis en 33 pasos. Aparece a partir del exceso cuatro. Las 640
fechas disponibles sobran. Superarlas con ramas pendientes provocaría
un error, nunca un descarte. No se supone que 293 valga sin ese
límite de exceso.

```sh
python3 -I -B control/CodexBAvocetasLecturaInversaPorExceso.py --exceso 11 --pasos 640 --salida /tmp/exceso.csv
cmp /tmp/exceso.csv evidencia/CodexBAvocetasLecturaInversaPorExceso.csv
python3 -I -B control/CodexBAvocetasContrastePorSufijos.py --exceso 11 --pasos 640 --censo /tmp/exceso.csv
```

El teorema `externa` de [R1990](cruces/CodexBAvocetasDosCondicionesSimultaneasParaUnPlazoUniforme.lean) declara por separado las premisas
`conjunto` y `Unica 11`. La cota 11 no se usó para la primera fila.
