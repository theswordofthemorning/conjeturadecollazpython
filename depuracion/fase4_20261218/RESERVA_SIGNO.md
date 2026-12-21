# Perdices y Leonas · Una barrera para los cuatro controles

[Tres estados](TRES_ESTADOS.md) · [Continuaciones](CONTINUACIONES.md) · [Conteo](evidencia/ramas/reserva.csv)

En el atajo positivo \(T\), sin detenerse en 1, se mantiene
\(x=r+589824t\), \(t\ge0\). Las casillas fijan \(t\bmod2^{373}\)
y, al cruzar, también \(t\bmod3^{14}\). Nos interesa acreditar que
**todo** origen de una casilla se reúne con un positivo menor.

## Alcance del límite

Conservar las retiradas iniciales, ternarias, de vecinos y parejas
de F4-238 y aplicar desde \(j=16\) las pruebas de signo y las
cuatro de [F4-240](TRES_ESTADOS.md) con **ventaja estricta**.
Permitir \(k\le16\) en cualquier fecha, incluso si se dispone de
todos los tritos requeridos. En las dos filas \(3Z+1,3Z+2\) se
permiten \(k+1\le17\) impares. Se permiten fechas arbitrariamente
tardías para esas pruebas, manteniendo el mismo precio
\(S=7863w_j-4961j\). Para eliminar por prolongación finita tienen
que fracasar todas las prolongaciones de la casilla hasta el corte
elegido. El corte puede depender de la casilla.

En el padre 327679 hay una proporción **mayor que
\(113{,}915389\cdot10^{-9}\)** de casillas mixtas que estas pruebas
no eliminan en ninguna fecha finita. El siguiente nueve exige menos
de \(100\cdot10^{-9}\). Tampoco se alcanza en binario. El límite
permite precisar cuándo dejar de aumentar estas tablas. No se aplica
a otros encuentros, a profundidades de inversión superiores, al uso
de la magnitud de un representante positivo fijo ni a deducciones
que exijan positividad de la rama infinita.

## F4-242. Favorecer al inversor

Es una prueba para conservar una parte del resto, en sentido inverso
al de F4-241. En cada instante leemos once tritos del sitio y doce
para \(3Z+1,3Z+2\). Si una ruta inversa alcanza el último impar que
se puede leer, le concedemos cinco impares seguidos sin exigir que
sean legales. Cada uno añade \(7863-4961=2902\) al precio. La ruta
puede parar antes sin ese aumento. En la fila \((Z-1)/2\) usamos
la división por dos en el módulo impar. En la entrada 16 se conoce
\(Z\equiv-1\bmod3^{11}\) en toda la cabecera 65535.

El [primer recuento](control/unSigno.cpp) parte de la ventaja
\(5\cdot2902\) al agotar la precisión y la propaga por la posición
del primer impar inverso. Desde la entrada con prohibición de 0,
sin descontar aún las parejas anteriores, quedan más de 138,709912
casillas por \(10^9\) con la prolongación que se explica a continuación.

## F4-243. Uniformidad de la comparación y de la cola

Si \(Z\equiv U\bmod3^m\), toda ruta de \(Z\) con \(p\le m+a\)
impares y \(l\) pasos tiene una ruta de \(U\) de \(d\) pasos con
\(t\le m\) impares tal que
\[
  7863p-4961l\le 7863t-4961d+
              {\bf1}_{t=m}\,2902a .
\]
En efecto, se puede copiar hasta gastar el último trito.
Una duplicación conserva el módulo y el impar inverso
\((2Z-1)/3\) consume un trito. El tramo que falte usa a lo
sumo \(a\) impares y al menos tantos pasos como impares.
La comparación vale simultáneamente para toda elección de
cifras superiores, incluidas las que dependen de la palabra leída.

En 389 se ensaya una cola concreta. Si el sitio tiene resto 1 y
se exige 0, leer un cero. Desde ahí, o desde el principio en los
demás casos, leer unos hasta \(S>68000\). En el proceso se verifican
signo, peso y los cuatro controles con la ventaja concedida. Tras el
posible cero inicial el sitio tiene resto 2. Cada uno sube el precio
en 2902. Si la cola no pasa, simplemente no la contamos.

Por encima de 57197 ningún control crea un aviso o bloquea un paso,
pues \(7863+17\cdot2902=57197\). Al superar 68000 se limpia la
marca como sigue. Si se exige 0, leer 0 en resto 1 o 00 en resto 2.
En los otros casos leer 1 en resto 1 o 01 en resto 2. Se pierden
como máximo 9922 y se acaba sin aviso. Desde ahí la repetición
\(110\) conserva el margen y gana 843 por bloque.

[ReservaSigno](lean/ReservaSigno.lean) formaliza la comparación,
la limpieza, los bloques y la realización de cualquier palabra
finita después de una fecha \(j\) sobre una progresión de paso
\(2^j a\) con \(a\) impar. En 389 sirve \(a=9\) o \(9\cdot3^{14}\)
según el módulo. El punto de partida se elige en la misma casilla
por el teorema chino del resto. Así, a cualquier fecha finita hay
**un miembro positivo** que pasa las pruebas.

El miembro puede cambiar al prolongar la consulta. De hecho,
desde un sitio \(u\) con bits 110 se tiene
\(8(T^3 u+5)=9(u+5)\). Seguir \(n\) bloques exige
\(8^n\mid u+5\). Ningún \(u>0\) puede seguirlos indefinidamente.
La barrera trata de los límites de esas pruebas finitas.

## F4-244. Restar incluso los posibles solapes

El [segundo recuento](control/palabrasSigno.cpp) enumera por
congruencias, concede los cinco impares sólo a los finales de palabra
que han gastado el módulo y vuelve a interpretar los diez estados
anteriores. Se comparan **dos enteros completos** de cada programa.

* \(A\) cuenta los prefijos binarios que admite la criba interna de
  diez cifras con aviso inicial, frontera de tres bits y sin parejas.
* \(C\) cuenta los que pasan F4-242 y la cola de F4-243, también sin
  parejas. Estos prefijos pertenecen a \(A\) porque sobreviven en
  particular a las diez cifras hasta 392.

Sea \(B\) la cifra neta de F4-229 para la misma cabecera, con todas
sus parejas. Se descartan a lo sumo \(A-B\) de los contados en \(C\).
En el padre 327679 no hay visita adicional restringida de F4-229 y
quedan \(3^{14}-281852\) columnas de [F4-154](evidencia/derecha.csv).
La cota se aplica en cada una de ellas. Los [enteros completos](evidencia/ramas/reserva.csv)
y su [cálculo](control/cotaSigno.py) dan
\[
 \frac{C-(A-B)}{2^{373}}>121{,}048569\cdot10^{-9},\qquad
 \frac{(C-(A-B))(3^{14}-281852)}{2^{373}3^{14}}
       >113{,}915389\cdot10^{-9}.
\]
El núcleo de Lean comprueba estas desigualdades aritméticas con
\(A,B,C\) como datos externos. [Axiomas](evidencia/ramas/axiomas.txt).
Para repetir los recuentos usar `bash control/comprobarRamas.sh reserva 4`
y para las pruebas `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 bash control/comprobarRamas.sh formal 1`.
