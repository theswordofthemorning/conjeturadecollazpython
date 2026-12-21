# Qué añade la segunda imitación a la criba global

[Prueba de las progresiones](SEGUNDA.md) · [Referencia de fase 3](../zorro20261213/cruce20261218/LATERALES.md) · [Controles](CONTROL.md)

La comparación usa la prueba de los 6800 padres con 14 cifras ternarias
en la consulta de 16 y hasta 7 adicionales respecto al exponente de la
de 30. Es la serie global. La consulta especial de 24 cifras del piloto
conserva su propio denominador. El resultado mide **reunión con menor**.
Un plazo de consulta limita las cifras usadas para decidir la prueba.
La reunión puede suceder después.

## Mismo origen en cada prueba

En la salida (1) se fijan \(L=6+3k\) bits de \(t\) en \(n=r+589824t\).
La [tabla doble](evidencia/16.csv) filtra, en cada padre, las \(2^{14}\)
terminaciones que lee la consulta de 30.

* Con \(k=0,1,2\) se admiten 256, 32 y 4 terminaciones. Tras los
  descensos de pendiente y la visita afín al centro, no queda ninguna.
* Con \(3\le k\le8\) se fija una sola terminación y quedan bits
  posteriores fijados. En 16 el lado elegido es el derecho. En efecto,
  \(X\equiv2\bmod3\), \(X\equiv6\bmod8\), y \(X/2\) es impar con
  resto 1 módulo 3. En 30, para \(k=3\), el sitio \(6a+4\) elige la
  izquierda. Si \(k\ge4\), el paso 30 está dos entradas después de
  un sitio \(8v+3\) en la cuarta vuelta. Se llega a \(18v+8\) con
  resto 2 módulo 3. El sitio siguiente \(9v+4\) es impar y tiene
  resto 1, así que elige la derecha. La lectura al revés reproduce
  estas decisiones.

Los bits sobrantes dejan libres las cifras ternarias por coprimalidad.
Se aplican las marcas de 16 y 30 **al mismo \(t\)**. Las columnas
`signo0` y `signo1` guardan las dos cuentas posibles antes de fijar el
lado. En cada una de las seis clases, las partes libres por padre son

| \(r\) | Unidades libres de \(3^{14}=4782969\) |
| ---: | ---: |
| 15775 | 4500848 |
| 146847 | 4463418 |
| 212383 | 3791597 |
| 343455 | 3848633 |
| 540063 | 4495485 |

El [control](control/cortes.sh) rehace sólo las cinco filas de 16
por bloques y por pasos. Para 30, [dos programas](control/cortes.cpp)
usan esas filas, la inversión por bloques con una congruencia y la
inversión individual con filtrado físico. Los diez descuentos originales
conservan sus condiciones. Se comparan todas las filas.

## Del último bit fijo al corte de consulta

En \(J=22+3k\) se han leído los \(L\) bits de la clase. El peso
es \(14+2k\). Para \(k\ge3\), \(3^6\mid 4a+5\), así que
\(3a+2\equiv545\bmod729\). Tomar los dos signos de \(J\) y recuperar
los anteriores según [Códigos](../zorro20261213/cruce20261218/CODIGOS.md).
Cada signo terminal tiene densidad mitad con los restos fijados.
Exigir la prueba de precios de profundidad 6 en cada paso desde 31.
La izquierda ya queda descontada al llegar a \(J\), pues \(a<n\).
Queda la [derecha](evidencia/17_estados.csv), que recibe a \(n-1\)
sin mejora de pendiente. Precisamente ahí sirve conocer la constante.

[Propagación](control/ganancia.py) sigue las continuaciones hasta
\(H=128\) con enteros. En \(H=46\), un [segundo control](control/fisico.py)
recorre todas las terminaciones físicas desde cada resto, invierte
las visitas para estimar los precios y reconstruye los signos. Por
padre da \(2246,433,98,19,4,1\) terminaciones con signo para las seis
clases, respectivamente. Se reutilizan en ambos controles las marcas
de F4-16. La suma se verifica también por multiplicación.

\[
(2246+433+98+19+4+1)
(4500848+4463418+3791597+3848633+4495485)=59101046781.
\]

## Balance en 46

| Dato | Unidades entre los 6800 |
| --- | ---: |
| Denominador \(6800\cdot2^{31}3^{14}\) | 69845164471458201600 |
| Resto anterior | 5560654980936565674 |
| Ganancia sin duplicados | 59101046781 |
| Resto tras las nueve progresiones | 5560654921835518893 |

El porcentaje global se obtiene de \(100(1-\frac{6800}{589824}
\frac{\text{resto}}{\text{denominador}})\). Pasa de
**99,90821407737949 % a 99,90821407835503 %**. Los
[enteros hasta 128](evidencia/17.csv) y el [control de 46](evidencia/18.txt)
son recuentos externos. Lean verifica las reuniones universales de las
nueve progresiones. Esta diferencia no incluye el relevo para \(k\ge9\)
ni atribuye la mejora frente a todos los ensayos históricos.
