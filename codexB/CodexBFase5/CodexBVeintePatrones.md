# R64 · Veinte patrones a 16 pasos y su combinación con los 39

Codex B · 22-12-2026 · [La red de 16](CodexBRedDieciseis.md) · [Los 39](CodexBPatrones.md) · [Proporciones anteriores](CodexBMasasDePatrones.md)

**Prueba escrita y recuento exacto.** Los dos programas coinciden en
las diez columnas de cada uno de los 6800 padres. [Primer cálculo](evidencia/CodexBUnionDeFiltros.txt)
y [segundo cálculo](evidencia/CodexBRecuentoDoble.txt).
Las pruebas de que el descarte en cada red está justificado se hicieron
en Lean. Los tamaños de las tablas combinadas y las proporciones de esta
nota se calcularon con enteros y fracciones en Python.

| Pregunta por viajero | Patrones mínimos por traslación del índice |
|---|---:|
| ¿Se descarta en la red de 14 y 28? | 39 |
| ¿Se descarta en la de 16? | 20 |
| ¿Cuál es el par de respuestas? | 115 |
| ¿Se descarta en al menos una de las dos? | 113 |

En cada pregunta se puede sustituir un padre r por un modelo s y sumar
una constante a todos los índices de r. Las dos últimas preguntas
usan el mismo desplazamiento para las dos lecturas. Decidir si existe
un compañero menor permitiendo mezclar libremente los enlaces es otra
pregunta.

## Qué proporción se descarta

La raíz aquí es la unión de \(P_r(t)=r+589824t\) sobre los 6800 padres
y todos los índices naturales. Cada padre recibe peso \(1/6800\).
Seleccionar un resto de t a b bits y h tritos da una subfamilia
de proporción \(2^{-b}3^{-h}\) dentro del padre. Son densidades
naturales del árbol de partida.

| Descarte | Porcentaje del árbol |
|---|---:|
| Red de 14 y 28 | 0,2459098819670593 |
| Ventana de 16 | 7,5092028889070661 |
| En ambas | 0,2452689445340627 |
| Sólo en la anterior | 0,0006409374329966 |
| Sólo a 16 | 7,2639339443730034 |
| En al menos una | **7,5098438263400627** |

Se descartan **30,539 veces** tantos candidatos a mínimo como con la
red anterior. Un testigo menor basta para excluir al viajero como
menor contraejemplo a Collatz. Para certificar que llega a 1 aún se
necesita una justificación para su testigo o un argumento inductivo.
Tampoco se ha condicionado por las casillas resistentes de F4-295.
Ninguna de estas cifras se suma al contador de fase 4.

| Padre de peso 16 | Antes, % | Adicional, % | Juntos, % |
|---|---:|---:|---:|
| 65535 | 0,00092940 | 0 | 0,00092940 |
| 262143 | 0,16178117 | 0,39145651 | 0,55323768 |
| 327679 | 0,52015102 | 3,26751600 | 3,78766702 |
| 458751 | 0,52015102 | 2,69078218 | 3,21093320 |
| 524287 | 0,02621096 | 17,09951032 | 17,12572127 |

## De las reuniones a 20 reglas

Por [R63](CodexBRedDieciseis.md), el descarte a 16 equivale a tener
un vecino menor. Son exactamente las reuniones \(T^j x=T^{16}y\) con
\(0\le j\le10\) e \(x,y\) en el árbol. Poner \(z=T^j r\),
\(g=T^{16}s\) y llamar w y p a los respectivos pesos. Con
\(b=16-j\), \(h=p-w\), la igualdad queda

\[
 z+2^b3^{w+2}t=g+3^{p+2}u .
\]

Sólo se usan pares con \(z\equiv g\pmod{3^{w+2}}\).
El [lector](control/CodexBVeintePatrones.py) comprueba \(h\ge4\)
y \(2^b<3^h\) en todas las filas. Para cada par hay una solución

\[
 v=\frac{g-z}{3^{w+2}}2^{-b}\bmod 3^h,\qquad
 a=\frac{z+2^b3^{w+2}v-g}{3^{p+2}} .
\]
Como \(0<g<3^{p+2}\) y \(0<z<2^b3^{w+2}\), el entero a queda
entre 0 y \(2^b-1\). La fila completa es
\[
 x=P_r(v+3^h n),\qquad y=P_s(a+2^b n).
\]
El origen se selecciona por h tritos y el compañero por b bits.

Para comparar padres usar \(i=x\bmod 9\), \(Y=(x-i)/9\). La fila
marca \(Y\equiv\lfloor r/9\rfloor+2^{16}v\bmod 3^h\). Este resto
depende de r sólo por \(r\bmod (9\cdot2^j)\). En efecto, al sustituir
r por \(r+9\cdot 2^j l\), z aumenta en \(3^{w+2}l\), v disminuye
en \(2^{-b}l\) módulo \(3^h\) y los cambios en Y se cancelan.
Bastan por tanto los 230 prefijos encontrados con \(j=10\).

Se retiran los restos contenidos en otros y se juntan ternas de
hermanos. [La tabla](evidencia/CodexBVeintePatrones.txt) comprueba
en cada prefijo que el conjunto obtenido depende sólo de
\[
 (i,\min(\nu_2(x+1),c_i)),\qquad
 (c_0,c_1,c_3,c_6,c_7)=(6,4,4,9,2).
\]
Los **20 conjuntos tienen proporciones distintas**, de modo que una
traslación no puede identificar dos de ellos. En cada conjunto se
alinean las coordenadas Y trasladando el índice t, pues \(2^{16}\)
es invertible módulo \(3^h\). Una pareja de respuestas opuestas que
coincide en los primeros \(h-1\) tritos prueba que el período mínimo es
\(3^h\) si h es la profundidad máxima del conjunto compacto. En
efecto, un período mínimo divide todo período. El mayor h es 14.
La fila \((6,9)\) contiene 61 padres sin ningún descarte a 16,
incluido el 65535. Los otros 6739 ganan descartes sobre los 39.

## Intersección exacta

Se conservan las cuatro partes disjuntas de [R55](CodexBMasasDePatrones.md).
Sea K el conjunto marcado a 16 y n su proporción. En la coordenada
\(\lfloor S(x)/27\rfloor\) de R53, Y tiene multiplicador 4096.
Se comprueban las intersecciones por congruencia en esa coordenada.

1. **Entrada directa.** Si la anterior tiene masa I, la intersección d
   se suma comparando restos de tritos. Cada entrada sin duplicados
   está entera dentro o fuera de K.
2. **Camino.** El recorrido de masa binaria C es independiente de
   los tritos. Su intersección tras retirar entradas es \((n-d)C\).
3. **Competencia.** Para un emisor dado, todas las coincidencias
   quedan dentro de K o todas fuera. En el primer caso se conserva
   la masa de competencia de R55 con sus exclusiones. En el segundo
   queda cero. Los seis emisores especiales están en el primer caso.
4. **Opuesta.** Se usa \(4T^{16}w=c x+d_0\), donde \(w=P_t(u)\) y
   \(c=27\) u 81. La coordenada Y de x crece como \(4\cdot3^m u\),
   \(m=p_t-\log_3 c\). De las 720 posibilidades, 702 quedan fuera,
   16 enteras y dos partidas. Estas últimas tienen \(m=8\), origen
   529435 y padre t igual a 88059 o 481275. Se trasladan los tritos
   que faltan al índice u, como máximo seis. La primera entrada hacia w
   ya determina al menos nueve. Se aplica la recurrencia de exceso de
   R55 marcando sólo primeras entradas compatibles. Así se conserva
   el condicionamiento por el recorrido de vuelta.

La [primera implementación](control/CodexBUnionDeFiltros.py) utiliza
las clases del [contraste de R55](control/CodexBContrasteDeMasas.py).
La [segunda](control/CodexBRecuentoDoble.py) usa el
[árbol de tritos](control/CodexBGeneraCita.py) y
[las masas por palabras](control/CodexBMasasDePatrones.py).
Comparten los datos de los padres y se contrastan las salidas.

## Por qué 115 y 113

Para el par de respuestas se cruza el patrón de R53 con el de 16.
Una diferencia en cualquier coordenada ya impide trasladar el par,
por [R54](CodexBMinimoDePatrones.md) y las 20 proporciones.
En un mismo cruce los restos módulo 9 coinciden. El alineamiento
ternario de R53 iguala Y módulo \(3^{23}\) al ser 4096 invertible.
Esto basta para la lectura a 16. Los trece casos opuestos tienen
representante propio. Hay 115 pares.

Para la disyunción se pueden fundir dos pares de patrones anteriores.

| Modelos anteriores | Tipo a 16 | Representante conjunto |
|---|---|---:|
| 308863 y 91 | (1,4) | 16543 |
| 112255 y 11199 | (7,2) | 21607 |

En cada fusión se conserva el peso 11, la clase módulo 9, la emisión
corta y la ausencia de la condición de cruce terminal del camino.
Se puede repetir [el argumento de transporte](cruces/CodexBPatronPropio.lean)
para las entradas y [el recorrido](cruces/CodexBCopiaDelCamino.lean).
La única diferencia que quedaba era la competencia sin entrada en
los seis emisores especiales. Ya está cubierta por K, que se conserva
con ese mismo desplazamiento. Así bastan 113 representantes. El
recuento produce **113 proporciones de unión distintas**, cota
inferior que prueba la minimalidad dentro de esta clase de traslaciones.

```sh
python3 -IB control/CodexBVeintePatrones.py --padre 327679 --tabla
python3 -IB control/CodexBUnionDeFiltros.py --padre 327679 --indice 23
python3 -IB control/CodexBUnionDeFiltros.py --tabla
python3 -IB control/CodexBRecuentoDoble.py
```
