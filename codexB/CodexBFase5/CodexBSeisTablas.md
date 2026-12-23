# R92–94 · Seis tablas para la nueva cancelación

Codex B · 22-12-2026 · [La regla](CodexBVeintiochoYUno.md) · [El rodeo por el 639](CodexBDiametroProtegido.md)

**Demostrado en Lean.** Llamemos D a la decisión de si el viajero Y
tiene el cruce de R90. Es la llegada en la fecha 27 a \(3X+1\),
con 18 impares, dos viajeros de W, \(X<Y\) y toda la ruta hasta la
reunión \(T^{28}Y=TX\) por encima de Y. En **cada** padre, la
secuencia de sí o no tiene período mínimo \(2^{27}\) en el índice.
Dos de esas secuencias coinciden por traslación si y sólo si sus
padres tienen el mismo peso a 16. Incluso si se admiten plantillas
arbitrarias se necesitan exactamente seis.

Esta decisión responde a una pregunta diferente de la de las
[39 plantillas](CodexBPatrones.md). Hay subfamilias descartadas por
D que ni las 39 ni el encuentro a 16 podían descartar.

## Las seis filas

Sea \(p=w_{16}(r)\) el número de impares de r en las primeras
16 aplicaciones de T. Cada casilla indica la cantidad de q distintos
en \(T^{16}Y\bmod2048\) que permiten llegar a un **padre concreto**
s de la columna indicada. Cada columna contiene 1360 padres.

| p | s≡0 | s≡1 | s≡3 | s≡6 | s≡7 | Índices descartados de \(2^{27}\) | Representante |
|---:|---:|---:|---:|---:|---:|---:|---:|
|11|6|1|20|1|20|65 280|91|
|12|15|5|35|6|35|130 560|27|
|13|21|11|35|14|35|157 760|639|
|14|18|13|22|16|22|123 760|871|
|15|10|8|10|9|10|63 920|12135|
|16|4|2|3|3|3|20 400|65535|

**Por qué es exacta.** Hay que probar la recíproca del criterio de
[R90](CodexBVeintiochoYUno.md). Para \(17\le i\le26\), si
\(3^{w_i}\le2^i\) y \(Y\ge4000\), la cota superior de RelojPar fuerza
que la altura sea menor que Y. Los casos más chicos se comprueban
en el núcleo. Los primeros 16 prefijos vienen del certificado de W
y la pendiente en 27 viene del peso 18. Se recuperan todas las
condiciones del sufijo. Para cada s y q hay un solo residuo del
índice módulo \(2^{27}\). La reunión recupera X y el prefijo recupera
q, así que no hay duplicados.

Si \(g_r=T^{16}r\) y \(r,r'\) tienen peso p, la traslación de r a
\(r'\) viene dada por
\[
 t'=t+(g_r-g_{r'})3^{-(p+2)}\pmod {2^{27}}.
\]
Con ella se preservan también el sufijo y la etiqueta de destino.
Las seis cantidades distintas impiden identificar dos pesos. Para ver
por qué no se puede perder el último bit basta elegir destino 91.
Sumar \(2^{26}\) al índice cambia el padre que exigiría la misma
ecuación a 295003, ausente en W. Funciona en todos los padres de
origen. Por ejemplo en 327679 los índices 102765228 y 169874092
dan sí y no.

* [Pendiente necesaria](cruces/CodexBPendienteNecesaria.lean) y
  [caracterización](cruces/CodexBTodasLasSalidas.lean).
* [Un residuo por salida](cruces/CodexBUnResiduoPorSalida.lean),
  [período mínimo](cruces/CodexBVeintisieteBits.lean) y
  [tabla de los sufijos](cruces/CodexBTablaDeOnce.lean).
* [Biyectividad](cruces/CodexBCuentaDeSalidas.lean),
  [cuenta por padre](cruces/CodexBSeisCantidades.lean) y
  [clasificación y mínimo](cruces/CodexBSeisTablas.lean).

## Cuando las dos reglas anteriores no ven al viajero

**Demostrado en Lean.** Si D descarta a Y, de Y no parte ninguna
pieza antigua de 14 o 28 pasos. Una de 28 terminaría en un número par
en la misma fecha en que TX es impar. Una de 14 que llegase a
\(3U+1\) daría \(U>Y>X\) y \(T^{16}U=T^3 X\). La comparación de
la ventana de 16 da \(U\le X\). En consecuencia, en este caso Y es
mínimo en las 39 si y sólo si no le llega una pieza inmediata.
También equivale a que esté aislado en esa red.

Existen 72 residuos de Y módulo 243 certificados como suficientes
para evitar tanto las llegadas antiguas como un vecino menor a 16.
Se reparten en 19, 7, 16, 17 y 13 por columna. Se puede elegir 0,
46, 3, 6 o 7 según la columna y fijar tres tritos del índice t para
obtenerlo. Por R91 en toda lista no vacía de m cruces se puede proteger
al primero así. Raíz → padre r → \(27m+11\) bits y 3 tritos si se
exige parada exacta. Los 72 residuos son una garantía suficiente.
La [clasificación de los pasos entre protegidos](CodexBDiametroProtegido.md)
usa más información.

[El otro brazo](cruces/CodexBElOtroBrazo.lean) · [Máscara verificada](cruces/CodexBSetentaYDos.lean) · [Tres tritos de reserva](cruces/CodexBTresTritosDeReserva.lean).

## Qué añade D a 39 y 16

**Prueba escrita y recuento exacto** con dos implementaciones. En un
padre r escribimos I para la proporción con entrada inmediata en las
39, C para la que se tacha a 16, J para la intersección de esas dos
condiciones y A para el descarte por alguna de las dos redes completas
por separado. Son los datos de R64. D depende sólo de 27 bits. La
entrada inmediata y la lectura a 16 dependen de tritos del índice.
Por el teorema chino del resto, y por la exclusión de las salidas
antiguas demostrada arriba, la nueva proporción es
\[
 A+d_p(1-I-C+J),\qquad
 d_p=\frac{\text{última cuenta de la fila }p}{2^{27}} .
\]
El término que se añade es positivo en cada uno de los 6800 padres.

| Pregunta sobre un viajero de W | Proporción media |
|---|---:|
| Tachado por las 39 o por la red de 16 | 7,5098438263400627 % |
| Tachado por D | 0,0813663005828857 % |
| Ya tachado y además por D | 0,0060846988054387 % |
| Aporte adicional de D | 0,0752816017774470 % |
| Tachado por alguna de las tres | 7,5851254281175097 % |

Se promedian los 6800 padres con igual peso y se cuentan índices por
períodos completos. La medida se refiere a descartar candidatos a
mínimo. No mide descenso certificado de F4, la fracción resuelta de
Collatz ni el mínimo de la clausura de las tres redes mezcladas.

### Cuántas plantillas se necesitan al combinar las lecturas

| Pregunta que se quiere trasladar | Mínimo |
|---|---:|
| Sólo D | 6 |
| 39 y D con dos respuestas separadas | 55 |
| 39, 16 y D con tres respuestas separadas | 180 |
| Basta saber si cualquiera tacha | 178 |

Para las respuestas separadas se refina el modelo anterior por p.
Las 39 clases antiguas son necesarias por R53 y las seis por R93,
de modo que toda pareja distinta de etiquetas presentes obliga a
separar las dos respuestas. Para las tres respuestas el control
también distingue 180 ternas de proporciones. Para una sola se
refinan por peso las 113 clases conjuntas de R64 y se obtienen 178
proporciones distintas.

Para la cota superior se conserva el desplazamiento de R53 o R64
módulo el período antiguo \(2^b3^h\). Su componente binaria ya
coincide con la fórmula de D en los \(\min(b,27)\) bits comunes.
Si faltan bits, se completa hasta 27 sin mover ningún trito.
El programa verifica esas congruencias en todas las filas del
catálogo. La dirección de traslado es de r al representante.

El [primer programa](control/CodexBSeisTablas.py) trabaja con los
2048 residuos q y las máscaras de R64. El [segundo](control/CodexBContrasteDeSalidas.py)
recorre las 2048 palabras de paridad, lee el resto módulo 27 usando
\(2^{-1}=14\) y cuenta el complemento de las entradas sobre \(3^{23}\)
residuos. [Fracciones y contrastes](evidencia/CodexBSeisTablas.txt) ·
[Segunda cuenta](evidencia/CodexBContrasteDeSalidas.txt).

```sh
python3 -IB control/CodexBSeisTablas.py --padre 327679 --indice 3502
python3 -IB control/CodexBSeisTablas.py --tabla
python3 -IB control/CodexBContrasteDeSalidas.py
```

El modo de reducción primero agota los descartes de 16 y 39 y luego
prueba D. Vuelve a empezar si encuentra un menor. La disminución
estricta prueba terminación. Una coincidencia del último viajero
certifica mismo destino. Una diferencia entre últimos no basta para
separar los destinos de Collatz.
