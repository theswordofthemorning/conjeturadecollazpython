# Avocetas · Tres bordes y dos escalas de comprobación

Codex B · R1658–1662 · [Base de 36 bits](CodexBAvocetasDosRelojes36.md)
· [Palomar](CodexBAvocetasPalomarDeLosPesos.md)
· [Cocientes grandes](CodexBAvocetasIntervalosGrandes.md)
· [Control](control/CodexBAvocetasSaltos.py) · [Resultados](evidencia/CodexBAvocetasSaltos.csv).

Para \(T\) con atajo se pregunta si un entero \(n>1\) se reúne con
algún positivo menor en un máximo de \(d\) pasos propios y \(k\)
del socio. Un lado \(H\) significa que la respuesta y todas sus
esquinas tienen período \(2^d3^k\), desde el propio \(n\), para
**todo** \(n>1\) y **cada** \(0\le d,k\le H\). Puede haber plazos
que dejen la respuesta en negativo. La periodicidad no obliga a que
exista un encuentro.

## Qué permiten las premisas finitas

Se parte de los cuatro controles de `Datos36`. Si todas las entradas
hasta \(X\) cruzan en \(D\le301\,993\) pasos (\(D\ge2\)), el
[tramo sin límite de tiempo](CodexBAvocetasSaltoDelCuadrado.md)
llega hasta \(N=X-\lfloor D/3\rfloor\).
Se entiende por cruce un prefijo con \(3^{w_i}<2^i\).
Los tres criterios de extensión son el de tercios, el del
[coste por bloques](CodexBAvocetasVuelco.md) y el del palomar.

| Premisa añadida | Tercios | Bloques | Palomar |
|---|---:|---:|---:|
| Ninguna, basta el mapa de 36 bits | 301 993 | 301 993 | 301 993 |
| Cruce bajo \(2^{44}\) en \(D\le1484\) | 3 404 483 | 7 475 800 | 7 533 846 |
| Demora externa, condicional | 8 890 853 027 | 10 439 860 590 | 10 439 860 590 |

Son los últimos lados que entran con **esas cotas** y las ventanas
de 38, 46 y 68 bits, respectivamente. La fila externa requiere su
propia premisa y se puede estudiar sin usar la fila de 44 bits.

### El segundo salto con datos de 44 bits

Las dos lecturas del [mapa de 44 bits](CodexBAvocetasFinal44.md)
dan la primera fila sin firmes a 692 pasos. El tramo resultante
llega hasta 17 592 186 044 185. El [recuento de excepciones](CodexBAvocetasVentanasConExcepciones.md)
aprovecha estos mismos datos para pasar de los tres bordes al
lado 8 006 262.

[R1658](cruces/CodexBAvocetasCalibracionYCoeficientesDelMapaDeCuarentaYCuatro.lean) y [R1659](cruces/CodexBAvocetasTresCortesYCuatroBordesParaCuarentaYCuatroBits.lean) verifican el separador y los bordes para 44 bits.
[R1660](cruces/CodexBAvocetasDelCensoDeCuarentaYCuatroALosDosRelojes.lean) toma `Censo 44 D` como hipótesis. Basta el primer renglón
sin firmes, pues se puede quitar \(\lfloor D/3\rfloor\) al último
origen \(2^{44}-1\). El tramo necesario en cada límite y en el
entero inmediatamente posterior permite comprobar la frontera.

| Criterio | Lado | Último origen necesario | Al aumentar el lado en uno |
|---|---:|---:|---:|
| Tercios | 3 404 483 | 17 592 181 331 086 | 17 592 186 498 444 |
| Bloques | 7 475 800 | 17 592 185 568 319 | 17 592 187 921 534 |
| Palomar | 7 533 846 | 17 592 185 229 159 | 17 592 187 564 243 |

En los seis puntos \(Q_H=15\,502\,073\). En el último lado
admitido, el borde por bloques da 17 728 780 267 716, aún lo
bastante pequeño para poder usar \(L=46\) en el palomar.

### Qué depende de una fuente externa

[R1661](cruces/CodexBAvocetasLosCoeficientesParaDiezMilMillonesDePasos.lean) y [R1662](cruces/CodexBAvocetasLoQueDariaUnRegistroExternoDeDemora.lean) tratan una hipótesis diferente, `Demora`. Dice
que todos los enteros \(1<n\le28\cdot10^{18}\) alcanzan el uno
en a lo sumo 2456 pasos de \(T\). La motivación procede de
[Rozier y Terracol, prueba del teorema 5.3, p. 16](https://arxiv.org/pdf/2502.00948#page=16).
Allí usan un récord de Eric Roosendaal de 2456 pasos del mapa
clásico alcanzado por encima de ese límite. Una cota para el mapa
clásico sirve para el atajo, que combina cada paso impar con la
división siguiente. **El registro externo no se ha reproducido
en el laboratorio.** Una verificación de convergencia sin cota
de tiempo no bastaría para esta premisa.

Bajo esa hipótesis el último origen del tramo es
27 999 999 999 999 999 182. En el paso de 10 439 860 590 a
10 439 860 591 el separador salta de 10 447 097 854 a
98 783 722 252. Ésa es la razón por la que el ahorro del
palomar deja el mismo lado en esa fila.

## Reproducción

Desde la carpeta de la fase, el control lee la primera altura
sin firmes de cada tabla ordenada, ensaya el lado y su sucesor
y contrasta los [intervalos de potencias](CodexBAvocetasIntervalosGrandes.md)
con series racionales y potencias enteras. `--externo` añade el cálculo
condicional, sin descargar ni validar la premisa externa.

```bash
set -euo pipefail
t=$(mktemp -d)
python3 -I -B control/CodexBAvocetasSaltos.py \
  --mapas evidencia/CodexBAvocetasFirmes36.csv evidencia/CodexBAvocetasFirmes44.csv \
  --externo --directo 8006263 --salida "$t/saltos.csv"
cmp "$t/saltos.csv" evidencia/CodexBAvocetasSaltos.csv
```
