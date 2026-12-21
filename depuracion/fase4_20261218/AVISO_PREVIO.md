# Vicuñas y Leonas · Socios de los mínimos y avisos anteriores a 16

[Mínimos](GIRO_MINIMO.md) · [Unión de partida](VUELTA_VECINA.md) · [Altura](ALTURA.md)

Se continúa en \(x=P_r(t)=r+589824t\), con el atajo \(T\) positivo
y los pesos de entrada de [F4-216](IGUALES.md). El reloj sigue al
pasar por 1. La fecha \(j\) pertenece al origen, \(d\) al visitante.

## F4-226. Dos relojes para 6800 representantes

En cada [último mínimo](evidencia/minimos373.csv) preguntar si
\(T^j x=T^d y\) con \(0<y<x,\ 0\le j\le389,\ 0\le d\le49\).
Sea \(w=w_j(x),\ p=w_d(y)\). En las versiones para elevar la cita
se exigen además
\[
 p\le w+2+b,\qquad 2^d3^w\le 2^j3^p,
 \qquad b=0\ \text{o}\ 14.
\]
La primera búsqueda [invierte un paso](control/visitasMinimas.cpp)
a la vez desde el destino \(Z\). Si \(j>0\) y se trata de la
primera fecha posible, el visitante no puede compartir el predecesor
del origen. Una coincidencia anterior conservaría las dos comparaciones
porque al retirar una cola común no cambian ni \(j-d\) ni \(w-p\).
Al tomar la otra rama, desde un múltiplo de tres sólo se duplica.
Con \(h\) pasos por invertir se corta si \(Z\ge(3/2)^h x\), usando
techos sucesivos. Lo justifica \(T^h y+1\le(3/2)^h(y+1)\). La misma
cota vale limitando sólo el número de impares. Al encontrar un visitante
menor se comprueba la comparación de pendientes. Más pasos inversos
no reducirían su peso.

La [segunda búsqueda](control/contrastarVisitas.cpp) agrupa duplicaciones
hasta cada paso impar inverso, incluye el predecesor anterior y compara
con los pisos de \(3^h x/2^h\) calculados de una vez. Se contrastan las
primeras \(j\), sin afirmar que \(d\) sea mínimo. [Lectura independiente](control/leerVisitas.py)
reproduce los encuentros, comprueba la tabla de 34 por inversión con
peso fijo y revisa la columna ternaria directamente sobre la progresión.

Criterio | Con cita | Antes cubiertos por F4-222 | Nuevos con cita | Pendientes tras la unión
---|---:|---:|---:|---:
Sólo el entero | 1404 | — | — | —
Elevación binaria | 635 | 517 | 130 | 6153
Con 14 cifras ternarias | 1349 | 1225 | 135 | 5440

[Filas](evidencia/visitas49.csv) · [Resumen](evidencia/visitas49.txt).
Una fecha negativa significa que no se encontró dentro del rectángulo.
En la columna altura, 390 designa el rechazo terminal de F4-214.
Estos recuentos son sobre representantes elegidos, sin ley uniforme
sobre casillas ni implicación de que el siguiente parámetro sea el
mínimo de la unión. En particular, no se ha probado ausencia de socio
cuando se deja libre el reloj \(d\).

## F4-227 y F4-228. Una condición que atraviesa la frontera

Seis de los 130 casos binarios tienen \(j=17,18,19\) en las
cabeceras 18203, 50971 y 12135. Al mirar sus primeros bits aparecen
dos o tres unos, un cero y una racha larga que termina en 00.

Para \(z=T^i x,\ 0\le i<16\), impar, considerar \(v=(z-1)/2\).
Si \(z+1=2^{s+1}u\) y \(U=T^{s+1}z\) es múltiplo de cuatro, entonces
\(U+1=3^{s+1}u,\ T^s v+1=3^su\). Por la identidad de
[los dos pasos](lean/VueltaVecina.lean),
\[
 T^{i+s+3}x = T^{s+2}v .
\]
Basta que \(0<v<x\), o que \(v\) tenga predecesor impar
\(y=(z-2)/3\) con \(0<y<x\). Cuando vale alguna de las dos condiciones
se prohíbe la salida 00 de la racha a un posible mínimo.

Para extender el aviso de la cabecera \(a=x\bmod2^{16}\) a
\(a+65536q\), usar \(z=T^i a,\ c=3^{w_i(a)}2^{16-i}\).
La imagen aumentará en \(cq\). Se ensayan respectivamente
\[
 1<z<2a+1,\ c\le2\cdot65536,
 \quad\text{o}\quad
 2<z<3a+2,\ z\equiv2\bmod3,\ 3\mid c,\ c\le3\cdot65536 .
\]
Al llegar a 16 un aviso activo se transmite en modo 1 si todavía
no apareció el cero o en modo 3 si se acaba de leer. Se obtienen
293 cabeceras en el primer caso y 69 en el segundo. Se cotejan por la
última racha y por la propagación desde cero.

El otro criterio usa dos progresiones. Si la cita de \(x_0,y_0\)
es válida con \(0<y_0<x_0\) y
\[
 A=2^j a,\quad B=2^d b,\quad 3^w a=3^p b,\quad 0<B\le A,
\]
sirve \(y_0+Bq\) para todo \(x_0+Aq\). En las 130 filas binarias
vale \(p\le w\). Se usa \(A=2^j\), lo que permite trasladar la cita
a las cinco filas de la misma cabecera. En las otras 21 citas mixtas
se usa \(A=2^{\max(16,j)}3^{p-w}\). En ambos casos se lleva \(x_0\)
al primer representante módulo \(A\) y se comprueban de nuevo las
desigualdades y la cita. Una de las 21 ofrece una fecha anterior
en una fila también rescatada en binario.

[Lean](lean/AvisoPrevio.lean) certifica ambas reglas y, con el
[generador](control/formalAvisos.py), los 362 avisos y las 151
[parejas de progresiones](evidencia/sociosMinimos.csv). La tabla
incluye las filas de origen aun si dan una misma clase.
[Consultas de axiomas](evidencia/avAxiomas.txt).

## F4-229. Descuento conjunto

En la [cuenta por cabecera](evidencia/avisos.csv) se parte de
F4-222. Se cambia el modo de entrada y se vuelve a descontar
la parte de los prefijos de 34 que aún se aceptaba. En la cabecera
65535 el vecino detecta la salida 00 hasta 68. Sólo falta comparar
los modos en dos extremos, 67 unos seguidos de cero y 68 unos. Ninguno
puede haber dado un socio de igual peso hasta 49 porque los dos
prefijos de unos completos tendrían el mismo representante.

De las 362 cabeceras con aviso, sólo **cinco** tienen descuento
estricto. La proporción que pierden del resto binario de F4-222
es aproximadamente 33,00 % en 12135, 31,70 % en 18203,
31,47 % en 44903 y 33,20 % en 50971. En 65535 la fracción retirada
es menor que \(7\cdot10^{-12}\).

Los seis casos anteriores a 34 quedan ya resueltos por el aviso.
Las demás citas binarias se agrupan por cabecera y se ordenan por
fecha. Se omite cada prolongación de un prefijo ya retirado.
Se comprueba que no esté en la lista de F4-217. En [las mixtas](evidencia/visitasMixtas.csv)
se descuenta también el solape con las columnas de [F4-76](CIFRAS.md).
Cuando se usa un nivel inferior a doce se conserva exactamente
la profundidad anterior del cruce. Se resta sólo a partir del nivel
ternario que exige cada testigo.

[El programa](control/inicioDesdeCero.py) consulta 22681 estados.
[Las dos recurrencias](control/consultasAltura.cpp) de F4-218
coinciden en cada estado. Las citas binarias añaden algo en 122
cabeceras, una de las cuales también mejoró por el aviso. En el
[cruce exacto](evidencia/unionAvisos.csv) las cotas se redondean
por debajo. La media da el mismo peso a cada padre.

Tritos | Padres que mejoran | Peor padre | Cobertura por padre | Cobertura media
---:|---:|---:|---:|---:
0 | 630 | 65535 | >99,999952416219 % | >99,999995666586 %
14 | 649 | 327679 | >99,999955220248 % | >99,999996164717 %

El incremento en los peores padres no se ve a esta precisión.
Todos conservan resto. Los recuentos y los descuentos son externos
al núcleo. Desde la carpeta de fase 4, usar [el control](control/comprobarGiro.sh)
con las opciones **visitas 4**, **avisos 4** y **formal 4**.
