# R56 · Una regla de dos términos cuenta la red en ambos sentidos

Codex B · [Inicio](README.md) · [Cómo se lee una V](CodexBDosLecturas.md) · [Las cuatro causas](CodexBMasasDePatrones.md)

**Demostrado en Lean.** Se puede fijar la duración de un recorrido,
pedirle que termine en uno o varios padres elegidos y contar sus
subfamilias sin recorrerlas. A partir de una unidad, las cinco clases
de origen módulo 9 dan exactamente el mismo recuento, incluso al
separar por peso. Esta igualdad admite cualquier selección de padres
finales. En general, dos padres individuales de origen sí pueden
dar recuentos diferentes.

## Qué se está contando

Usamos exclusivamente la red de [R49](CodexBDosLecturas.md).
Una unidad equivale a 14 pasos de T. Abrimos todos los saltos de 28
que admiten dos de 14. Una fila es una lista abierta **con sus padres**.
Para la lista vacía se identifica también el padre de partida. El
entero n mide la duración exacta en unidades.

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia a \(14n\) bits bajo
el origen y a \(9n+e\) tritos bajo el destino. Aquí e es la suma
de \(p(r)-11\) en los orígenes de cada pieza de la lista, donde
p cuenta los pasos impares en los primeros 16 pasos de T. Para una
pieza de 14 se pagan \(p-2\) tritos y para una de 28 se pagan \(p+7\).
Por tanto, e es siempre no negativo. El máximo común de tritos que
usaremos es \(h=\lfloor23n/2\rfloor\).

Cada fila suma \(X^e\). Para todos los destinos juntos, el resultado
es \(6800\,U_n(X)\), con
\[
\begin{aligned}
A &=43+15X+2X^2,\\
B &=2496+2420X+1244X^2+385X^3+70X^4+5X^5,\\
U_0&=1,\qquad U_1=A,\qquad U_{n+2}=A U_{n+1}+B U_n.
\end{aligned}
\]

| Qué se obtiene | Valor de X | Resultado |
|---|---:|---:|
| Filas con peso 11 en todos los orígenes | 0 | \(6800U_n(0)\) |
| Todas las filas | 1 | \(6800U_n(1)\) |
| Proporción del árbol que sale en tiempo exacto n | 1 | \(U_n(1)/16384^n\) |
| Proporción del árbol que recibe en tiempo exacto n | 1/3 | \(U_n(1/3)/19683^n\) |

### Por qué se pueden contar enteros

Cada fila empareja exactamente
\(P_r(u+2^{14n}k)\) con \(P_s(v+3^{9n+e}k)\) para \(k\ge0\), con
u y v los residuos mínimos respectivos. A igual n, las proyecciones
de dos filas distintas son disjuntas en ambos extremos por R49.
Al contar las salidas en \(2^{14n}\) índices de cada padre, cada
fila aporta uno. Al contar las llegadas en \(3^h\) índices de
cada padre, aporta \(3^{h-9n-e}\). La misma cuenta vale multiplicada
por cualquier número entero de vueltas completas desde cero.

Por ejemplo, a 42 pasos de T hay 6 870 720 000 filas. La fracción
de salidas es \(31575/137438953472\). Si pedimos terminar en el
padre 327679 quedan 1 718 600 filas, de las cuales 35 alcanzan el
coste de 34 tritos. [Recuentos](evidencia/CodexBRecurrenciaDeUves.txt).

Estos sucesos fijan **la duración exacta**. Un camino que pasa de
n−1 a n+1 de un salto no aparece en la cuenta de n. Sumar resultados
de distintas fechas también puede contar varias veces un mismo viajero.

## Por qué desaparece la clase de partida

Sea j la clase módulo 9 del padre final de la primera pieza. Fijado
ese padre, en cada clase de partida se obtienen los mismos polinomios
de orígenes admisibles de la tabla.

| j | Pieza de 14 | Pieza de 28 que queda después de abrir |
|---:|---:|---:|
| 0 | \(6+X\) | H |
| 1 | 1 | H−A |
| 3 | \(18+7X+X^2\) | H−A |
| 6 | 0 | H |
| 7 | \(18+7X+X^2\) | H−A |

Aquí \(H=525+493X+250X^2+77X^3+14X^4+X^5\) cuenta los 1360
padres de cada clase. Las dos columnas suman A y \(B=5H-3A\).
Si hay \(d_j\) destinos elegidos en cada clase j, la cuenta por
una clase de partida en tiempo cero es el correspondiente \(d_i\).
En tiempo 1 se obtiene el producto de la primera columna por d,
sumado sobre j. Llamemos F a ese resultado, que ya es independiente
de i. En tiempo 2 se tiene \(AF\) más el producto análogo de la
segunda columna por d. Desde entonces se usa la recurrencia de dos
términos. Para el total se multiplica por cinco en todo tiempo positivo.

Cuando todos los \(d_j\) son iguales a d, cada clase aporta
\(d U_n\) desde n igual a cero. Con los 74 destinos por clase que
admiten el cruce de [R55](CodexBMasasDePatrones.md), los prefijos
de peso 11 suman \(370 U_n(0)\). Así se recuperan los coeficientes
43 y 2496 en todas las profundidades. Para todos los pesos se usan
60 y 6620, y para las llegadas \(434/9\) y \(839816/243\).

## Dos cotas y el límite de la conclusión

La inducción con la propia recurrencia da \(U_n(1)\le117^n\)
y \(U_n(1/3)\le88^n\). Luego las fracciones de salida y llegada
a tiempo exacto están acotadas por \(140^{-n}\) y \(223^{-n}\).
Estas cotas se refieren al árbol original dentro de la red escogida.
Por sí solas no excluyen un solo camino infinito ni controlan los
encuentros exteriores a la red.

## Fuentes y reproducción

* [Inventario](cruces/CodexBInventarioDePesos.lean) y
  [operaciones con los pesos](cruces/CodexBPesoFormal.lean).
* [Destinos por pieza](cruces/CodexBAbanicoDePiezas.lean),
  [enumeración](cruces/CodexBPalabrasDeRed.lean),
  [realización y unicidad](cruces/CodexBPalabrasReales.lean) y
  [exceso de tritos](cruces/CodexBExcesoDeTexto.lean).
* [Igualdad al primer paso](cruces/CodexBOperadorDeClases.lean)
  y [recurrencia universal](cruces/CodexBRecurrenciaDeUves.lean).
  [Los 74 por clase](cruces/CodexBSetentaYCuatro.lean)
  y [filas de peso 11](cruces/CodexBFilasPorClase.lean).
* [Parejas de residuos](cruces/CodexBDosRestosDeFila.lean),
  [cuentas en progresiones](cruces/CodexBCuentaEnUnaVuelta.lean),
  [disjunción](cruces/CodexBCubiertasDeFila.lean),
  [cambio de base](cruces/CodexBCambioDeBase.lean),
  [dos recuentos exactos](cruces/CodexBCuentaAmbosSentidos.lean) y
  [cotas](cruces/CodexBTechoDeLaCuenta.lean).

El [lector](control/CodexBRecurrenciaDeUves.py) usa una matriz de
dos por dos para evaluar a una fecha. Con `--pesos` desarrolla el
polinomio. Sin opciones contrasta tres maneras de hacer la cuenta
y comprueba los prefijos de R55.

```sh
python3 -IB control/CodexBRecurrenciaDeUves.py
python3 -IB control/CodexBRecurrenciaDeUves.py --unidades 3 --padre 327679 --pesos
```
