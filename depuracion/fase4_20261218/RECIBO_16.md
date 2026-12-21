# Leonas y Vicuñas · Saldos de dieciséis y plazos en los 446

[Estado](ESTADO.md) · [Desde 49](RECIBO_49.md) ·
[Cuenta de Codex B](../../codexB/CodexBDieciseis/CodexBDieciseis.md) ·
[Primeros parámetros](FECHA_DOBLE.md) · [Signo](GIRO_MINIMO.md)

Se mantiene el atajo \(T(x)=x/2\) en pares y \((3x+1)/2\) en
impares, continuando después de 1. Los inicios son \(x=r+589824t\)
con \(t\ge0\). La fecha \(H(x)\) es el primer \(j\ge0\) con visita
a \(T^j x\) desde algún \(0<y<x\) en cualquier \(d\ge0\), o infinito
si no la hay. Una casilla cubierta garantiza \(H<\infty\) para
**cada** miembro mayor que 1.

## F4-362. Comparar los mismos denominadores

Codex B subió los tritos internos a dieciséis. Se incorporan su
[saldo](../../codexB/CodexBDieciseis/CodexBSaldo16.csv), los
[cruces](../../codexB/CodexBDieciseis/CodexBCruces16.csv), los
[pendientes](../../codexB/CodexBDieciseis/CodexBPendientes16.csv)
y la [unión](../../codexB/CodexBDieciseis/CodexBUnion16.csv).
Siguen siendo \(N_b=2^{373}3^b\) casillas de \(t\) por padre.
Los pisos siguientes en porcentaje están truncados y la media
equipondera los 6800 padres.

| b | Primer peor | Piso del peor | Piso medio de B | Pasan en F4-218 | Pasan ahora |
|--:|--:|--:|--:|--:|--:|
| 0 | 65535 | 99,999952893626 | 99,999995720547 | 6340 | 6340 |
| 9 | 262143 | 99,999955083107 | 99,999996161284 | 6340 | 6342 |
| 10 y 11 | 262143 | 99,999955460513 | 99,999996199599 | 6341 | 6349 |
| 12 y 13 | 262143 | 99,999955643514 | 99,999996217821 | 6342 | 6354 |
| 14 | 262143 | 99,999955747328 | 99,999996228052 | 6342 | 6354 |

[Los quince niveles](evidencia/recibo16/balance.csv) y los
[doce cambios a 14 respecto a 34](evidencia/recibo16/cruces.csv).
Se recuperan los 102000 enteros de [F4-218](IGUALES.md) con
sus descuentos de pares y sus columnas. Todos mejoran, incluso
con la comparación parcial de F4-332. En cada entrada recibida
se contrasta la disminución y se conserva el mínimo, también
con tres veces la cota del nivel anterior. No se suman dos
descuentos sobre las mismas casillas. Las cifras de los cinco,
los cinco cruces de nivel y los 446 totales, con cinco repeticiones,
dan 521 entradas distintas. Basta actualizar éstas y propagar
para recuperar el máximo y la cantidad sobre la meta en los
quince niveles. Se retiene la suma completa de B para la media.
La inclusión de conjuntos de casillas concretas no se infiere de
la comparación de tamaños.

Para los [446 pendientes](evidencia/recibo16/pendientes.csv) a
catorce tritos, en 92 cabeceras distintas, se registra el número
mínimo de casillas que habría que quitar de la cota \(a\) de B,
\(a-\lfloor(N_{14}-1)/10^7\rfloor\). Hace falta la desigualdad
estricta. El más próximo es 476955, a 14,398548144 por mil
millones del umbral. En 262143 faltan 342,526719258. Sigue
vigente la [obstrucción de F4-295](LIMITE_RELOJ.md).
Los recuentos de B son externos. El control aquí usa sus huellas
y saldos publicados, sin repetir su cálculo de prefijos.

## F4-363. Cuándo sube el primer parámetro de cada pendiente

Se fija el conjunto de esos 446 en **todos** los niveles. Para
cada mínimo preguntar el primer \(K\ge373\) en que todos han
subido estrictamente respecto de 373, manteniendo el nivel \(b\).
Es una medida de avance del primer parámetro. La cobertura anterior
se sigue midiendo en 373.

| Mínimo | b | Primer K | Último padre | t en 373 |
|---|---:|---:|---:|---:|
| Criba con signo \(m_r\) | sin tritos | 528 | 143359 | 3012166 |
| \(m^*,m^H,m^\rho\) | 0 a 4 | 526 | 98047 | 9336961 |
| \(m^*,m^H,m^\rho\) | 5 a 14 | 520 | 3943 | 1495343 |

Los tres son respectivamente el primero sin cierre por árbol
binario finito de los tres pases, el primero con \(H\) sin cota
y el primero con densidad relativa de \(H>n\) de orden
\(2^{-(1-\beta)n}/(1+n)^{3/2}\), donde \(\beta=H_2(\log_3 2)\).
Se cotejan [F4-275](MINIMOS_ABIERTOS.md) y [F4-302](FECHA_DOBLE.md).
Los tres mínimos coinciden en las \(446\cdot15\) entradas en
373 y recorren 495 pares distintos de padre y parámetro.
Son no decrecientes al fijar más bits. La primera línea se obtiene
del máximo de las fechas de primer rechazo con signo menos 16.
En los 6800 el plazo común sigue siendo 672.

## F4-364. Dos visitas en los extremos

En 143359, \(x=1776647942143\) se rechaza a fecha 544. Antes hay
un encuentro
\[
  T^{526}x=T^9(1440862894823)=6154623341759
\]
con pesos 333 y 7. Al sumar \(2^{526}q\) al primero se puede
sumar \(2^9 3^{326}q\) al segundo. Sigue siendo positivo y menor.
Hay pase directo en 526 en toda precisión. En los demás basta
el rechazo con signo por F4-273 y F4-301. Todos los representantes
son mayores que 999 veces la fecha de rechazo. Se obtienen así
los [topes por nivel](evidencia/recibo16/plazos.csv), con fechas
del origen \(j=16+K\).

El ejemplo de 98047 muestra por qué las columnas importan. Con
\(x=5507163782911\) se reutiliza la llegada de [F4-251](INTERVALO_VISITA.md)
\[
 T^{11}(5157142856607+2^{11}q)=x+3^7q .
\]
El socio es menor incluso en \(q=0\), de modo que \(H(x)=0\).
Desde cinco tritos de \(t\), el factor ternario del paso en el
origen contiene \(3^7\), por lo que toda esa progresión tiene
\(H=0\). Con cuatro tritos, a fecha 541, en la progresión del
mismo entero hay esperas arbitrariamente largas.

[Lean](lean/PlazosPendientes.lean) comprueba ambas elevaciones, el
cierre anticipado y la implicación de las dos ausencias de bandas
de la sección siguiente. [Axiomas](evidencia/recibo16/axiomas.txt).

## F4-365. Probar que no basta la fecha anterior

Se contrastan las dos ventanas de [F4-271](SALIDA_BANDAS.md)
en el origen de cada fila, a fecha \(j\) y precisión \(u=b+2\).
Con \(Z=T^jx\) y \(W=w_j(x)\) se tiene \(2^j<3^W\) y todas
las bandas están libres a precisión \(u\). Por F4-273 no hay
cierre por árbol binario finito en esa fecha. Para los otros
dos mínimos se prolonga la prueba a todas las precisiones.

| Padre | j | u | Z | W | Fracción ternaria libre, mayor que |
|---:|---:|---:|---:|---:|---:|
| 98047 | 541 | 6 | 11459599834948 | 342 | 0,354052200 |
| 3943 | 535 | 16 | 1450105764808 | 338 | 0,923993321 |

[Recuento y fracciones exactas](evidencia/recibo16/reservas.csv).
En el [corte de F4-299](FECHA_DOBLE.md) se incluyen aquí **todos**
los centros de todas las bandas, incluso los de \(M=1\).
Para \(d=j+\lfloor u\log_2 3\rfloor+1+i,\ \lambda=2^{d-j}/3^u\)
se cuentan los impares \(y\) que llegan en \(d\) con \(W+u+h\)
impares a \(3^h(Z+1)-M,\ 1\le M\le2^h,\ h\ge0\). Sólo interesan
los de \(2^l/3^{w_l(y)}\le\lambda\) en todo el tramo, pues en
otro caso un sufijo daría pase a la precisión inicial. Por
la desigualdad (3) de F4-299 se examina la ventana de ancho
\((d+7)\lambda/5\) bajo el piso de \(2^d(Z+1)/3^{W+u}\).

En \(0\le i<10\) coinciden las ternas \((y,h,M)\) por pasos y
por rachas en órdenes opuestos. Se descuenta la recurrencia de
16 pasos por centro, también contrastada por multiplicidades. En
\(i=10\) se aplica la cola completa
\(4/(3\lambda^2)+(d+8)/(5\lambda)\). Queda una proporción positiva
en ambos casos. Por [F4-288](RELOJ_NATURAL.md) en esas dos
progresiones se tiene el orden máximo de la cola y por tanto
esperas sin cota. Ambas propiedades pasan a las columnas con menos
tritos que contienen la columna examinada. Así, justo una fecha
antes del tope de cada grupo, permanecen los tres mínimos en su
valor de 373. Esto prueba la minimalidad declarada. Tanto las
ventanas como los recuentos de centros son externos.

### Controles locales

Usar como primer argumento el destino creado por F4-332.
[Recepción](control/recibirDieciseis.py) · [Plazos y centros](control/plazosPendientes.py).

```bash
bash control/comprobarRecibo16.sh "$w/mixta49"
bash control/comprobarPlazosPendientes.sh datos
bash control/comprobarPlazosPendientes.sh formal
```
