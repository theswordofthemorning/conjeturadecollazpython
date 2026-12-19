# Ratón y Leonas · Qué se conserva al compartir un código

[Pregunta de Victus 3](../victus3_20261218/PAUSA.md) · [Prefijos PIP](../PREFIJOS_PIP.md) · [Criba](LATERALES.md) · [Control](CONTROL.md)

En los enteros positivos, \(T\) divide el par por dos y toma \((3x+1)/2\)
en el impar, incluso después de 1. Para \(n=r+589824t,\ t\ge0\), sea
\(X=T^{16}n=X_0+3^{w+2}t\), con \(X_0=T^{16}r\). El peso \(w\) cuenta
los impares de los 16 pasos. En los 6800 padres \(w\ge11,\ 3\nmid X\).

## Cambiar las letras sin cambiar la cuenta

En un sitio \(x\) unidad módulo 3, el signo \(s=0\) elige la izquierda
\(\lfloor x/3\rfloor\) y \(s=1\) la derecha \(3x+(x\bmod3)\).
Con resto 1 decide la paridad de \(x\). Con resto 2 se hereda el signo
de \(Tx\). [PrecioLateral](../victus3_20261218/lean/PrecioLateral.lean)
prueba que el sitio y el lado elegido se encuentran.

Un código empieza por el signo y sigue con \(k\) letras. Para cada
letra \(b\) la siguiente tabla da el bit físico que usa T y el nuevo
signo. Se recalcula el resto después de cada paso.

| \(x\bmod3\) | Bit físico | Signo después |
| ---: | ---: | ---: |
| 1 | \(s\) | \(b\) |
| 2 | \(b\) | \(s\) |

[Letras](lean/Letras.lean) prueba en ambos sentidos la biyección
entre códigos y pares de palabra física y signo terminal. Los impares
físicos más el signo final suman el signo inicial más los unos de las
\(k\) letras. Por tanto \(w_j+s_j-1\) aumenta exactamente en la
letra nueva.

[Signos](lean/Signos.lean) acota por \(k+1\) la diferencia absoluta
entre los recuentos de ambos signos en \(x+ci,\ 0\le i<N\le2^k\)
si \(3\nmid x,\ 3\mid c,\ 2\nmid c\). [Equilibrio](lean/Equilibrio.lean)
deduce la densidad exacta \(1/2\) para cada signo final, incluso al
cerrar \(j\) bits en \(n+2^j u i\) con \(u\) impar múltiplo de tres y
\(3\nmid T^j n\). Así se justifica el factor dos en el denominador de
la criba. El signo es una función del entero. Fijar el signo de un
sitio anterior y el del último como dos elecciones libres duplicaría
casos que están ligados por la tabla.

## Qué mide la agrupación

Para una precisión \(D\) y un peso inicial dados, dos padres se
agrupan cuando pasan exactamente las mismas palabras de **cualquier
longitud** en la siguiente prueba. En el sitio \(x\), \(P_e(x)\) es
la mayor pendiente \(3^a/2^i\) de una palabra que llega al resto de
\(x\) con \(a\le e\) impares. Se incluye la palabra vacía. Se trabaja
con congruencias de llegada módulo \(3^a\). Si un prefijo tiene
pendiente menor o igual a uno, eliminarlo conserva la legalidad del
sufijo y deja una pendiente al menos igual. Esto acota el cálculo
de \(P_e\), que sólo necesita \(x\bmod3^e\).

En cada fecha desde 16 se exige que \(3^{w_j+s_j-1}/2^j\) alcance
el umbral de la fila correspondiente.

| Signo | Umbral |
| ---: | --- |
| 0 | \(\max(P_{D-1}(\lfloor x/3\rfloor),P_D(x)/3)\) |
| 1 | \(\max(P_D(x),P_{D+1}(3x+(x\bmod3))/3)\) |

Los estados llevan \(x\bmod3^D\) y \(s_j\), con \(j,w_j+s_j-1\)
comunes al grupo. Para \(1\le D\le13\) el estado inicial está fijado
por \(r\) y el primer signo. Las comparaciones conciernen a la criba
de precios. Cada padre conserva sus propios parámetros y trayectorias.

El [prototipo C++](../victus3_20261218/control/codigos.cpp) propone
palabras que distinguen clases. El [contraste Python](control/codigos.py)
reconstruye precios con palabras hacia delante, prueba las distinciones
y explora a la vez los estados de cada clase bajo las dos letras.
Se detiene si son iguales, si todas las continuaciones mueren o si
los unos preservan el conjunto y después de un cero hay aceptación y
fusión con cada letra siguiente. En este último caso un uno multiplica
la pendiente por \(3/2\), así que basta probar el cero sin unos previos.
El argumento cubre también una sucesión de sólo unos. Son verificaciones
computacionales con enteros y fracciones.

| \(D\) | Clases entre los de peso 11 | Padres en la clase de 212383 |
| --- | ---: | ---: |
| 1 a 7 | 1 | 2625 |
| 8 y 9 | 2 | 20 |
| 10 | 2 | 25 |
| 11 | 3 | 25 |
| 12 | 9 | 25 |
| 13 | 11 | 5 |

La partición cambia al cambiar la prueba. En [D=13](evidencia/piloto13.csv)
quedan 15775, 146847, 212383, 343455 y 540063. Todos son 15775 módulo
65536. [En todos los pesos](evidencia/grupos.csv) hay 156 clases a
esa precisión, contando por separado los pesos de 11 a 16.

## La pregunta de 10101

[PrefijoC](lean/PrefijoC.lean) prueba que `10101` se lee como PIPI
con \(X\bmod3=2\) y como IIPP con \(X\bmod3=1\), donde P es par e I
impar. El signo final es 1 en las dos lecturas. Compartir el código
permite comparar la prueba de precios. Para trasladar un certificado
concreto hay que recuperar además los bits físicos.

Supongamos \(w=11\) y PIP en la entrada, es decir \(X\bmod8=2\).
[PerfilC](lean/PerfilC.lean) comprueba la partición de los 2625 padres
en 1055 F, 26 C y 1544 I de [la ficha previa](../PREFIJOS_PIP.md).
Aquí I como etiqueta del padre es distinta de I como letra.

* En F, \(X\bmod3=1\) y se elige la izquierda, que ya es menor.
* Si \(X\bmod16=10\), el cuarto paso da \(16T^4 X=3X+2\) y se
  desciende por debajo de \(n\).
* Si \(X\bmod16=2\), sea \(y=T^4 X\), con \(16y=9X+14\).
  Para los 26 C, \(5y<8n\). Si se elige izquierda, ella misma es
  menor. Para la derecha, con \(k\ge0\), la tabla da
  \(T^i m=3y+2,\ 8m\le5y\).

| Padres C | \(y\) | \(m\) | \(i\) |
| ---: | --- | --- | ---: |
| 20 | \(3485+3^8 k\) | \(2175+4096k\) | 12 |
| 5 | \(34022+3^{10}k\) | \(18879+32768k\) | 15 |
| 1 | \(14331953+3^{15}k\) | \(8378695+8388608k\) | 23 |

Para 212383 el prefijo PIP equivale a \(t\bmod8=7\). Toda la clase
tiene socio menor por `PerfilC` y el primer renglón reduce a 12 pasos
el reloj necesario para esa visita derecha. La clase ya se conocía.
La ganancia de cobertura aquí es cero.

[RestoC](lean/RestoC.lean) demuestra que si un miembro PIP de peso 11
careciera de socio menor, tendría etiqueta I, \(X\bmod16=2\), signo
derecho en 20 y código `10101`. Es una condición necesaria.
[El ensayo de la palabra](evidencia/codigo10101.csv) aún acepta a los
1544 I a precisión 13 y también a uno de los C, para el que se dispone
de la tercera fórmula.
