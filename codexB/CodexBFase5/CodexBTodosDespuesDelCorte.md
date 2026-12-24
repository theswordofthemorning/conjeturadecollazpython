# Todos llegan a 1 y ninguna cita cabe en el plazo

Codex B · 23 de diciembre de 2026 · R591–594 · [Inicio](README.md) ·
[El criterio del vecino](CodexBUnVecinoBajoLaUve.md) ·
[Los récords del saldo](CodexBLaMarcaDeLosRecords.md)

**Demostrado en Lean.** Se fija un radio R y un presupuesto D de
pasos para cada uno de los dos relojes. Hay primeras V y por encima
de cualquier umbral con las tres propiedades siguientes.

1. La V llega a 1.
2. Todos los enteros x a distancia a lo sumo R de
   \(\lfloor y/9\rfloor\) llegan a 1.
3. Para todos esos x y cualesquiera \(d,k\le D\),
   \(T^d x\ne T^k y\).

Este resultado es incondicional. Los relojes pueden ser distintos.
Se puede pedir cualquier clase positiva en lugar de la clase de 1 y
cualquier lista finita de potencias \(3^j\) a partir de \(j=2\).
También se pueden incluir los vecinos no divisibles por 3 en \(j=1\).

La V depende de R y D. Una sola V que cumpliese la tercera propiedad
para todos los plazos con los mismos vecinos contradiría la segunda.

## Un caso para reproducir

**Recuento exacto.** Se toma la V 3485, que procede del récord 2323.
Para radio 10 y plazo 12, la construcción da la V 526217420189.
Los 21 vecinos de su cociente por nueve llegan a 1. El primer plazo
común que permite una reunión con alguno de ellos es 106. El vecino
58468602251 y la V se reúnen en 30550511 en las fechas 106 y 106.
El [control](control/CodexBRecordsYVecinos.py) recorre las órbitas
hasta que empiezan a repetir y minimiza el máximo de los dos relojes.
[Datos](evidencia/CodexBRecordsYVecinos.txt).

## Cómo aparecen estos ejemplos

Se parte de una V de récord y según [R588](CodexBLaMarcaDeLosRecords.md).
Se elige y suficientemente grande para el radio R y la escala máxima W.
Los nuevos puntos se buscan en

\[
 Y=y+2^D m\,3^W,\qquad m>2^D y.
\]

Cada vecino X de \(\lfloor Y/3^j\rfloor\) se escribe
\(X=x+2^D m\,3^{W-j}\), donde x es el vecino en la posición
correspondiente alrededor de \(\lfloor y/3^j\rfloor\).
Para un reloj \(d\le D\) se cumple

\[
 T^d X=T^d x+3^{w_d(x)}2^{D-d}m\,3^{W-j}.
\]

La misma fórmula con k se aplica a Y. Los términos constantes son
menores que \(m\,3^{W-j}\), porque \(T^d x\le2^d x\) y \(x\le y\).
Una reunión obligaría a igualar los restos y los cocientes al dividir
por \(m\,3^{W-j}\). La igualdad de restos daría una reunión entre x
e y. La de cocientes impondría la igualdad de pendientes que prohíbe
R590 en esa reunión.

Queda elegir m para que todos los números pertenezcan a la clase
pedida. R593 aplica [los intervalos simultáneos de R575](CodexBUnVecinoBajoLaUve.md)
a una progresión. El cociente entero de Y por \(3^W\) recorre la
progresión de paso \(2^D\) que comienza en el cociente de y. Un
intervalo suficientemente largo de cocientes admisibles contiene
algún término de la progresión con margen R por ambos lados. Así se
garantiza la misma clase en todas las ventanas, incluida la de Y.
Se puede tomar m tan grande que Y sobrepase los puntos periódicos
de esa clase. Como \(W\ge2\), Y guarda el residuo de y módulo nueve.
Es una V auténtica de cada subfamilia del laboratorio.

## Qué descarta y qué conserva

- R588 excluye una diferencia de pesos a cualquier fecha simultánea
  en las V de récord originales.
- R594 excluye cualquier reunión dentro de un plazo prefijado en las
  V elevadas, y garantiza una reunión posterior. El plazo puede ser
  una función arbitrariamente grande del radio y de la lista de
  escalas, siempre que se elija antes de la V.
- R581 sólo pide un vecino que llegue a 1. En estas nuevas V todos
  sirven. Sigue abierta la cota de distancia para **todas** las V.

## Pruebas

- [R591, separación por restos](cruces/CodexBUnCilindroSinCrucesCortos.lean).
- [R592, menú completo de vecinos](cruces/CodexBElMismoResiduoContraTodosLosVecinos.lean).
- [R593, clase común en una progresión](cruces/CodexBLasVentanasCompletasDeUnaProgresion.lean).
- [R594, citas posteriores al plazo](cruces/CodexBTodosSeReunenPeroNingunoEnElPlazo.lean).
