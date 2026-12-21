# Vicuñas y Leonas · Trasladar el corte ternario a la fecha 34

[Visitas de reloj libre](INTERVALO_VISITA.md) · [Ternario en 16](UN_SIGNO.md) · [Tres estados](TRES_ESTADOS.md) · [Saldo de los cinco](evidencia/corte34/corte.csv)

Se mantiene \(T(x)=x/2\) para el par y \(T(x)=(3x+1)/2\) para el
impar positivo. El reloj sigue al pasar por 1. Se cuentan las entradas
impares \(w_j\) de índice \(0\le i<j\). En \(x=r+589824t,\ t\ge0\),
fijamos \(t\bmod2^{373}\) y, para el cruce de nivel \(b=0,\ldots,14\),
\(t\bmod3^b\). Sólo se retiran casillas enteras con reunión de cada
miembro mayor que 1 con un positivo menor, con fechas libres.

## F4-252. Descuento de las doce visitas de F4-251

Se reutiliza el cómputo de F4-241. Al retroceder de la fecha 389 a 68
se escriben las cuentas de todos los pesos de 43 a 68, en las 39366
unidades módulo \(3^{10}\) y las tres situaciones de signo. Son
3070548 enteros de hasta 384 bits. Los dos programas de F4-241
entregan [exactamente la misma tabla](evidencia/corte34/tabla68A.sha256)
ordenada por el resto físico. Se guardan además las respuestas a los
prefijos posteriores a 68. Para nuevas consultas anteriores se puede
retomar el cálculo desde esa fila. Al separar las doce respuestas
se recupera la huella completa anterior, incluidas las retiradas del
vecino en 68. [Salida de la tabla](control/puertoSigno.cpp) ·
[Relectura](control/consulta68.cpp) · [Consultas](control/citasPuerto.py).

Cada incorporación tiene fecha \(j>34\) y cabecera de 16 bits
diferente de las demás y de 65535. Ninguna coincide con un par
retirado en 34 ni con una visita binaria anterior. En los doce casos
el signo que se consulta desde 16 se conoce antes de \(j\). Contar
las continuaciones que sobreviven a F4-241 con los avisos ya
incorporados. Si ese signo es 0 sólo se conservan las columnas sin
visita directa ni izquierda. Para signo 1 se intercambian los lados.
Se usa la tabla ternaria de F4-238 y se descuenta la posible
intersección con la visita restringida de 180255 a fecha 7. Para
las tres familias con tritos fijados de antemano se recuentan esas
columnas por inversión de la progresión y por la ventana de F4-250.

Las nueve visitas binarias sirven en cinco padres cada una. Mejoran
**45 padres en binario y 48 al nivel 14**. Permanecen los dos
mínimos de cobertura de F4-241.
[Descuento por columna](evidencia/saldoIntervalo.csv) ·
[Unión](evidencia/unionIntervalo.csv) · [Control](control/saldoIntervalo.py).

## F4-253. Una segunda elección de destino

Considerar los cinco \(r\) con \(r\equiv65535\bmod2^{16}\).
Elegir una fecha \(j\) de 16 a 34 y un representante
\(a=x\bmod2^j\), \(0<a<2^j\), de un prefijo con continuaciones
abiertas. Para la palabra binaria de \(x\) se sabe que
\(2^i<3^{w_i}\) en todo prefijo no vacío hasta \(j\). Sea
\(Z=T^jx,\ W=w_j(x)\).

Destino | Valor \(V\) | Peso efectivo \(v\) | Signo que excluye su visitante
---|---|---:|---
D | \(Z\) | \(W\) | cualquiera
L | \(\lfloor Z/3\rfloor\) | \(W-1\) | 0
R | \(3Z+(Z\bmod3)\) | \(W+1\) | 1

El signo es la paridad del primer sitio de resto 1 módulo 3 a partir de
\(j\). La [elección](UN_SIGNO.md) termina para todo positivo. Conservar
las tres pruebas en 16 y repetirlas en \(j\) equivale a usar las tres en
\(j\). En efecto, una visita directa permanece. Mientras el resto sea 2,
L y R evolucionan como en F4-236 y sus pesos efectivos aumentan con el
bit del origen. Al leer en resto 1 el signo que produce la reunión, el
destino elegido se reúne en un paso con D. L añade un impar al compás
de un par del origen y R un par al compás de un impar. En ambos casos
se conserva la diferencia de pesos efectivos con el visitante y la
diferencia de fechas. Así también se conservan los tritos exigidos y el
precio. La garantía anterior de esos cinco padres sólo necesitaba D y R
en 16, pues el signo 0 ya estaba prohibido.

En el piloto \(j=31\) se obtienen 14793 prefijos con alguna
continuación. Bastan 3538 ternas de listas de visitantes y 968 pares
\((e,h)\) diferentes en total, con la definición siguiente.
El peor cruce pasa a 262143 y roza el 99,9999555 %.
[Resumen del piloto](evidencia/corte34/union31.csv).

## F4-254. Una lista corta de traslaciones posibles

Al sumar \(2^j q\) al origen el destino aumenta en \(3^v q\).
Al deshacer \(l\) pasos con \(p\le v\) impares, la pendiente del
visitante respecto del origen es
\[
                    \lambda=2^{l-j}3^{v-p}.
\]
Si es menor que 1 se comprueba también el orden en el representante
\(a\). Si es 1 se exige el orden estricto de los representantes.
Basta el primer éxito. En otro caso cortar cada camino al gastar el
impar número \(v\). La fecha del visitante es entonces \(l=j+e\)
con \(e\ge0\), y el valor encontrado en toda la clase tiene la forma
\[
                         Y=2^e x+h .                       \tag{1}
\]
Se permiten a lo sumo \(2+b\le16\) impares adicionales. Una ruta
inversa posterior de longitud \(d\) con \(p'\ge1\) impares debe tener
\(2^{d+e}<3^{p'}\), pues la igualdad ya es imposible. Luego \(e\le9\).
Esto permite detener antes toda rama con \(l+v-p>j+9\).

### Cota de la traslación sin recorrer el árbol

Si \(A2^i\le B3^{w_i(y)}\) para todo \(0\le i\le l\), el aditivo
de la fórmula afín cumple
\[
 A\cdot3\cdot2^l T^ly \le 3^{w_l(y)}(3Ay+B w_l(y)).
\]
Se ve sumando \(2^i/3^{w_i+1}\) por cada impar, o por inducción
como en [BandaSemilla](lean/BandaSemilla.lean). Para el origen y
los tres destinos se deduce
\[
 x-2\le 2^j V/3^v\le x+(W+2)/3 .
\]
En (1) ninguna cola del visitante ha tenido una pendiente inferior a 1
antes de terminar la inversión. Al retirar \(i\) pasos iniciales su
pendiente es \(2^{e-i}3^{w_i(Y)}\). Por tanto \(2^i\le2^e3^{w_i(Y)}\).
Aplicar el mismo lema al visitante da
\[
             -2^e(v+6)\le 3h\le 2^e(W+2).                   \tag{2}
\]
Así el repertorio para todos los prefijos a la vez tiene tamaño
\(O((j+1)\sum_{e=0}^9 2^e)\) por destino. Para \(e>0\) sólo entran
traslaciones impares, pues se acaba de deshacer un paso impar.
El límite (2), la traslación de la clase y el límite 9 se comprueban
en el núcleo.

### Dos cálculos de las mismas listas

* [Inversión](control/semillasCorte.cpp) desde cada destino en \(a\).
  Hasta el siguiente impar inverso se duplican los sitios las veces
  necesarias, con incrementos de dos. Se prueba el orden en todo
  éxito estricto. En las traslaciones obtenidas en 31 y 34 se verifica
  incluso \(3|h|\le2^e(v+3)\).
* [Avance](control/bandasCorte.cpp) por bloques de once pasos. En
  una primera mejora con \(p\le v\) y reloj no nulo se parte de impar
  y \(2/3\le\lambda\le1\), pues antes de la mejora el precio era
  al menos 1. La igualdad 1 sólo permite \(p=v,l=j\). Para cada \(p\)
  hay a lo sumo un reloj. El razonamiento de (2) da ahora
  \(0\le2^l V/3^p-y\le\lambda p/3\), al comparar cada cola con 1.
  Se prueban los impares cercanos al cociente, incluyendo un posible
  extremo extra por redondeo. Si no hay mejora, en el corte \(p=v\)
  se usa ancho \(2^e v/3\). Se retienen los que dan exactamente el
  peso y destino.

[Las listas](control/firmasCorte.cpp) se cotejan antes de agrupar.
Una visita binaria inmediata se codifica aparte. Para cada traslado
y cada \(p'\) viable se verifica \(2^d Y(a)\le3^{p'}a\) para la mayor
\(d\) permitida. La inversión con un impar resta una constante positiva,
luego para todo \(x\) de la clase el visitante posterior ya es menor.
La prueba de legalidad de esa inversión sólo necesita
\[
                 2^e r+h + 9\cdot2^{16+e} t \pmod{3^{p'}} .
\]
Se aplica el teorema chino del resto a los dos módulos de \(t\).
En particular, aun si \(a\) no pertenece al padre, se comprueba la
columna con el valor de **ese padre**.

## F4-255. Saldo de la fecha 34

Por prefijo conservar \(B\) continuaciones abiertas y \(B_L,B_R\)
al añadir la prohibición de 0 o de 1 en 34. Se mantiene el autómata
de \(x-1\) y el aviso anterior a 16. Partiendo de la tabla de 68,
[un retroceso](control/corteVecino.cpp) propaga las continuaciones
que evita retirar el vecino. El contraste propaga las retiradas
por el vecino y las resta de las cuentas sin él. Se usan las dos
formas de transiciones de F4-241. A cada prefijo se le restan además
las continuaciones de los cilindros disjuntos de 34 y de 35 a 49
de F4-217 y F4-221, preservando los tres signos. Coinciden los
262144 tríos de enteros. La suma de \(B\) reproduce F4-241.
Quedan **112928** prefijos no vacíos, **27054** ternas de listas y
**1349** pares \((e,h)\). En 429 prefijos basta una retirada binaria
directa o doble antes de gastar tritos del origen.

Una continuación libre admite al menos uno de los dos signos. Si aún
no se ha consumido el aviso, tomar un signo compatible con el estado
de la prolongación finita que pasó F4-241. Así \(B_L+B_R-B\) cuenta el
solape. Vale 0 en 40092 prefijos no vacíos y 2 en los otros 72836.
Denotar por \(C_L,C_R,C_{LR}\) las cuentas de columnas que evitan
respectivamente D y L, D y R, o las tres visitas. El saldo abierto es
\[
          B_R C_L + B_L C_R - (B_L+B_R-B) C_{LR}.
\]
Se coteja con la suma sobre las tres partes disjuntas de las columnas.
[Un cálculo](control/columnasCorte.cpp) visita las uniones de listas
en orden, conservando el primer nivel cubierto de cada hoja ternaria.
[El otro](control/contrasteCorte.cpp) invierte la progresión trasladada,
mantiene las tres marcas por separado en cada nivel y cuenta los ocho
estados posibles. Las **135270 filas** coinciden para los quince niveles.
[Unión final](control/unirCorte.py) con los otros 6795 padres de F4-252.

Datos de \(t\) | Peor padre, primero en empate | Cobertura mínima superior a | Media uniforme superior a
---|---:|---:|---:
373 bits | 65535 | 99,999952635252 % | 99,999995688169 %
373 bits y 14 cifras ternarias | 262143 | 99,999955502776 % | 99,999996197611 %

El padre 327679 deja de ser el peor al combinar los dos módulos.
Los cinco mejoran en todos los niveles. Hay 6340 y 6349 padres,
respectivamente, por encima del 99,99999 %. Todos retienen casillas
abiertas. La mejora se debe a los nuevos destinos y visitas, con el
mismo corte final de 389 pasos. Los conteos son externos.
[Quince niveles](evidencia/corte34/union.csv) · [Axiomas](evidencia/corte34/axiomas.txt).

### Reproducción

Desde esta carpeta ejecutar `bash control/comprobarCorte.sh todo 4`.
Los dos cálculos grandes se hacen sucesivamente. Si ya se dispone de
la tabla de 68 y de las respuestas a las 71 consultas posteriores,
`bash control/comprobarCorte.sh desde68 4 tabla68A respuestaPA`
comprueba sus huellas antes de utilizarlas. Las de las salidas
intermedias y del detalle de 102000 cuentas están en
[la carpeta de evidencia](evidencia/corte34/).
Para la prueba formal usar
`ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 python3 -B -I control/formalCorte.py --destino /tmp/leanCorte`
con una carpeta de salida nueva.
