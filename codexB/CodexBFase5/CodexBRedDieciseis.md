# R63 · Las primeras reuniones en una ventana de 16 pasos

Codex B · 22-12-2026 · [Inicio](README.md) · [Calculadora](control/CodexBRedDieciseis.py) · [El paso 17](CodexBSinTabla17.md)

**Demostrado en Lean.** Cada viajero tiene a lo sumo dos vecinos
directos menores. Si tiene dos, se tocan entre ellos. Por eso, al
bajar hasta que no quede ningún vecino menor, todas las elecciones
producen el mismo entero. Es el menor de la componente completa,
incluso admitiendo cadenas de longitud arbitraria.

## La pregunta que resuelve

Raíz → uno de los 6800 padres \(P_r(t)=r+589824t\) → subfamilia que
fija b bits y h tritos del índice t. Los viajeros son los miembros de
esos padres. Se considera \(T(n)=n/2\) en par y \(T(n)=(3n+1)/2\)
en impar, sin parar al llegar a 1. Se cuentan pasos de T.

Se unen dos viajeros cuando los tramos de fechas 0 a 16 se tocan,
con las dos fechas libres. La red de 14 y 28 utiliza otras reglas.
En esta ventana se incluyen todas sus piezas de 14. En efecto,
si \(T^{14}y=3x+1\), entonces \(T^{15}y=T x\).
Una pieza de 28 puede requerir salir de la ventana.

## Una subfamilia que las 39 plantillas conservaban

Para todo n natural, poner
\[
 X=P_{327679}(23+2187n),\qquad Y=P_{34459}(22+2048n).
\]
Entonces \(0<Y<X\) y \(T X=T^{12}Y\). El primer viajero queda a
0 bits y 7 tritos de su padre, y el segundo a 11 bits y 0 tritos.
Para \(n=0\) se ve la V completa.

```text
13 893 631  ──── 1 paso ──┐
                           ├── 20 840 447
13 010 587  ── 12 pasos ──┘
```

**Todo X es mínimo en la red anterior y deja de serlo en la de 16.**
[Prueba en Lean](cruces/CodexBPadre327679.lean), líneas 14–67.
El posible menor contraejemplo no puede pertenecer a esa subfamilia.
La llegada a 1 requeriría otro argumento, por ejemplo la hipótesis de
inducción para el menor.

## Por qué funciona

**Primero se alinean los relojes.** Si \(y<x\) se encuentran dentro de
la ventana, el reloj de y adelanta al de x en seis pasos o más por
[R32](cruces/CodexBPadresCadena.lean). Se puede avanzar con ambos hasta
que y alcance la fecha 16. Así queda
\[
                T^j x=T^{16}y,\qquad 0\le j\le10 .
\]
A la inversa, para viajeros, la propia igualdad implica \(y<x\).
[Reducción de los dos relojes](cruces/CodexBEncuentroDieciseis.lean)
· [Orden de los viajeros](cruces/CodexBAccesoCita.lean).
En cada j sólo hay un y posible por la inyectividad de la fecha 16
dentro de los padres, [demostrada en la red inicial](cruces/CodexBNudoDeV.lean).

**Después se localiza el vórtice.** Sea k la primera fecha del reloj
de x a la que coinciden las trayectorias al mantener esa diferencia
de relojes. Se prueba
\[
       k\in\{0,1,\nu_2(x+1)+2\}.
\]
Los tritos de \(x\bmod729\) separan las tres opciones cuando existe
una reunión. En la tercera opción la racha inicial de impares fija
la fecha exacta. Así se obtiene **el mismo k para todos los vecinos
menores de x**. No se deduce que el punto sea cíclico.

Se usó un lector por j. Si \(r=x\bmod(9\cdot2^j)\) y
\(w=w_j(r)\) es el peso hasta j, la imagen de x tiene los \(2+w\)
tritos bajos de \(T^j r\). En los prefijos admisibles esos tritos
identifican r. Para cada padre s del otro brazo se prueba entonces
la coincidencia con
\[
 G_s=T^{16}s,\quad p_s=w_{16}(s),\quad
 X_0=r+9\cdot2^j\lfloor G_s/3^{2+w}\rfloor .
\]
Cuando encaja, la fila completa tiene
\(x=X_0+9\cdot2^j3^{p_s-w}u,\ y=s+589824u\).
La diferencia de pesos es al menos cuatro, de modo que los seis
tritos bajos de x se mantienen. La coincidencia y la desigualdad
de las paridades inmediatamente anteriores se transportan en toda
la fila. Esto prueba la primera reunión y la independencia del vecino.

[Lectura](cruces/CodexBLecturaDeCita.lean) ·
[Árboles generados](cruces/CodexBArbolesDeCita.lean) ·
[Condiciones](cruces/CodexBComprobacionDeCita.lean) ·
[Certificado sobre los 6800 padres](cruces/CodexBLotesDeCita.lean) ·
[Fórmula completa](cruces/CodexBFormulaDeCita.lean) ·
[Unicidad y primera fecha](cruces/CodexBPuntoDeLaCita.lean).

**Por último se elimina la bifurcación.** Si los vecinos y, z
corresponden a fechas \(i<j\), ambos coinciden ya con x en k,
con \(k\le i\). Al avanzar hasta i se obtiene
\[
                    T^{16}y=T^i x=T^{16-j+i}z.
\]
Si son distintos, \(y<z\) y de nuevo \(j-i\ge6\). En el intervalo
de 0 a 10 no caben tres fechas separadas de ese modo. La prueba
de unicidad del mínimo se hace por inducción estricta en el viajero
de partida. Para una arista cualquiera, ambos extremos descienden
al mismo mínimo. La propiedad se conserva en cualquier cadena.

[Inducción por descenso](cruces/CodexBMinimoPorDescenso.lean) ·
[Resultado final](cruces/CodexBDosVecinos.lean), líneas 28–81.

## Uso

```sh
python3 -IB control/CodexBRedDieciseis.py --padre 327679 --indice 23
python3 -IB control/CodexBRedDieciseis.py --entero 1048575 --combinar
python3 -IB control/CodexBGeneraCita.py
```

La [salida de control](evidencia/CodexBRedDieciseis.txt) incluye dos
descensos consecutivos desde 1048575. Con `--combinar` se alternan
bajadas de 16 y bajadas de la red antigua hasta que ambas dejan al
viajero como mínimo por separado. Falta justificar que cualquier
combinación que permita también subidas alcance el mismo resultado.
[Recuento por fecha y primeras reuniones](evidencia/CodexBGeneraCita.txt).
