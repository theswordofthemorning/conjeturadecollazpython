# Cuánto cambia la fecha al permitir un impar más

[Inicio](README.md) · [Reloj mixto](CodexBRelojMixto.md) · [La V de Omar](CodexBVDeOmar.md)

Se elige un resto de origen módulo \(589824=2^{16}3^2\), un entero
positivo y no divisible por tres como destino y un plazo exacto d
en T. Se pregunta si, **para toda elección**, existe un origen de
ese resto que llegue a y en d pasos con el peso estipulado.

**Demostrado en Lean.** Para los 589824 restos a la vez se obtienen
las siguientes fechas mínimas. Desde la fecha mínima sirve cada d.

| Número exacto de pasos impares | Primera fecha universal de T |
|---|---:|
| 16 o menos | Imposible |
| 17 | 774 840 994 |
| 18 | 238 977 |

Las mismas barreras aparecen si se pide sólo el conjunto de los
[6800 padres](../../depuracion/zorro20261213/padres_tres_20261215.txt).
El padre 65535 obliga a 16 impares iniciales y ya fuerza las dos
cotas. Para peso 18, [Optimo18](lean/CodexBOptimo18.lean) lo
expresa para **cualquier** conjunto de restos que lo contenga.
La identificación del padre usa el listado de fase 4.

Los mínimos corresponden a plazos universales, con el origen libre
dentro del residuo y el peso exacto. No se han minimizado los pesos
mayores, ni el plazo de un par de viajeros concretos.

## De posiciones a arcos

Para 17 impares se aplica la [fórmula de una posición](CodexBRelojMixto.md).
Con 18 y un resto de peso inicial 16 quedan dos posiciones
\(0\le i<j<D=d-16\). La corrección que debe cubrir todas las
unidades módulo \(3^{20}\) es
\[
 3\cdot2^i+2^j = 2^i(3+2^g),\qquad g=j-i.
\]
Al fijar g y variar i se recorren \(D-g\) lugares consecutivos del
ciclo de potencias de dos, de longitud \(2\cdot3^{19}=2324522934\).

El [comprobador de arcos](lean/CodexBArco.lean) verifica que las dos
posiciones escritas al comienzo de cada tramo producen la potencia
exigida. Al desplazar ambas una unidad se duplica la corrección.
Un solo par certifica todo el tramo hasta que se agotan las posiciones.
Los tramos pueden partirse y unirse sin enumerar el ciclo.

* [13 033 arcos](lean/CodexBArcos18.lean) bastan para cubrir el ciclo
  completo con \(D=238961\).
* [3797 arcos](lean/CodexBArcos17.lean) cubren el ciclo para 17 tritos
  iniciales con \(D=238897\). Al proyectar a menos tritos y agregar
  los impares que falten a razón de cuatro pasos por impar, bastan
  los 64 pasos de margen para los demás restos.

[Dos posiciones](lean/CodexBDosPosiciones.lean) ·
[Paso a todos los restos](lean/CodexBComunes18.lean).

## Por qué un paso menos falla

Para \(D=238960\) falta la corrección
\(h=93494368\bmod3^{20}\). Se prueba la ausencia de todos los
pares \(0\le i<j<D\) sin confiar en la elección de los arcos.

1. Se reduce la congruencia módulo \(3^{14}\). El ciclo tiene
   longitud \(B=3188646>D\). Por cada i queda a lo sumo un j en el
   intervalo.
2. Se escribe \(i=r+1458a\) con \(0\le r<1458\) y \(a<164\).
   Como \(2^{1458}\equiv1\bmod 3^7\), el cuadrado del incremento
   desaparece módulo \(3^{14}\). Para cada r basta certificar dos
   puntos. Los candidatos quedan dados por
   \(j=(u+1458ta)\bmod B\).
3. Los que cumplen \(i<j<D\) se comprueban al módulo completo.
   Ninguno da h.

[Periodo](lean/CodexBCicloTernario.lean) ·
[Rectas](lean/CodexBLineaTernaria.lean) ·
[Reducción y comprobador](lean/CodexBLineaDieciocho.lean) ·
[Ausencia certificada](lean/CodexBHuecoDieciocho.lean).

Al trasladar h al reloj del padre resultan destinos concretos
imposibles con 18 impares a la fecha 238 976.

| Padre | Destinos que faltan, para todo \(t\ge0\) |
|---:|---|
| 65535 | \(2869815595+3^{20}t\) |
| 524287 | \(3257236084+3^{20}t\) |

[Prueba de ambas progresiones](lean/CodexBFalla18.lean).
Como las posiciones disponibles crecen con el plazo, una carencia
a D descarta la universalidad en todo plazo anterior. El destino
imposible concreto puede cambiar si cambia el plazo.

## Comprobación independiente

El [programa](control/CodexBArcos.py) obtiene la
[tabla de dos posiciones](evidencia/CodexBArcos.csv) para 0 a 18
tritos iniciales. Además de cubrir el ciclo, busca la corrección
ausente directamente con potencias. En el caso de 18 tritos, en la
primera fecha que funciona aparece con \(i=223844,\ j=238960\).
Los resultados de las demás filas de la tabla son recuentos exactos
del programa. Las dos coberturas y la ausencia usadas en el teorema
tienen las pruebas separadas de Lean.

Las opciones `--certificado 17`, `--certificado 18` y `--hueco`
generan los tres certificados a la salida estándar.
[Control](control/CodexBControl.py) los compara byte a byte.

