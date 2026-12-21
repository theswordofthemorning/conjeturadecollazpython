# Leonas y Ratón · La primera puerta nueva tras el paso 36

[Tramo de los otros padres](INICIO_INTERIOR.md) ·
[Entrada de los cinco](CATORCE_INTERNA.md) ·
[Proyección de los descuentos](control/saldoHorizonte.py)

\(T\) divide los pares por dos y toma \((3x+1)/2\) en impar, aun
después de 1. En \(x=r+589824t\), \(t\ge0\), cada retirada asegura
para cada x un positivo menor que visita algún sitio suyo, con
ambos relojes libres. Se mantienen \(t\bmod 2^{373}3^b\), los 6800
padres y \(0\le b\le14\). Se parte de F4-325. En los cinco de
cabecera 65535 se sube de 10 a 16 la precisión interna para
\(36\le j<U\), con \(U=37,44,47\). Ya van al menos 23 impares
en cada prefijo activo en 36.

## F4-326. Una visita duplicada y una que sí gana

En \(x=447938559+2^{37}q\), \(q\ge0\), el sitio en 36 es impar.
Con 15 impares se acredita la llegada desde un positivo menor
a la izquierda de la imagen en 37. Se activa un veto de 0.
Pero para 262143 las columnas de 36 ya vetaban ese signo.
En la [fila siguiente que se estudia](evidencia/horizonte/piloto.csv)
sí hay saldo efectivo. Para
\[
 x=1853030399+2^{37}q,\qquad y=1252207855+92876046336q
\]
se obtiene
\[
 T^{37}x=34270885610+3^{26}q,\qquad
 T^{19}y=11423628536+3^{25}q=\lfloor T^{37}x/3\rfloor .
\]
El visitante consumió 14 impares. En 36 el sitio de x tenía resto
2, era impar y se le habían leído 25 impares. El paso impar lleva
a resto 2 y el signo sigue pendiente. Para \(q=2+9v\) se trata de
\(r=262143,\ t=469175+2^{21}v\). En \(b=14\) hay 4483341 columnas
que admitían ambos signos y las demás ya estaban cerradas. La
ganancia de esa fila es dicho factor por las continuaciones que
pierden la última opción. Se dan los enteros completos a las quince
precisiones y se comprueba la ausencia de una resta pendiente en
estos dos ejemplos con [el control físico](control/pilotoHorizonte.py).

## F4-327. La identidad para los descuentos

Fijar una palabra binaria completa, una de las tres marcas de 36 y
un plazo U. Sea \(f(i)\) su indicador de supervivencia después de
aplicar los primeros \(i\) incrementos de precisión y el futuro
anterior, incluido el vecino de [F4-278](PESO_VECINO.md), sin las
retiradas separadas de [F4-222](VUELTA_VECINA.md). El signo puede
consumirse y reiniciarse. Al fijar la misma paridad la marca más
restrictiva o bien rechaza o bien se conserva más restrictiva hasta
el consumo. Si ambas sobreviven al consumo, éste borra la marca
anterior. Aumentar el conjunto de inversiones permitidas sólo añade
rechazos o vetos. En consecuencia \(f\) es decreciente en sentido
amplio. También vale tras tomar la unión de las ocho extensiones
terminales.

Poner \(s=U-36\) y \(r=j-36\) para una retirada independiente en la
fecha j posterior a 36, o \(r=0\) si no la hay. Las retiradas son
disjuntas. Sin retirada, sumar \(f(i-1)-f(i)\) hasta s da
\(f(0)-f(s)\). Con retirada sólo se emite hasta \(i=\min(s,r)\)
inclusive y se devuelve en la fecha de la retirada exactamente
\(f(0)-f(\min(s,r))\). No queda contribución. Alternativamente
omitir toda retirada hasta U, aplicar la pérdida total en U y
devolverla para las retiradas posteriores. Es la misma identidad.

[EscalonInterior](lean/EscalonInterior.lean) verifica la suma para toda
sucesión no creciente, las dos compensaciones y el segundo testigo
incluida la visita condicionada por el signo. La monotonía del
autómata se argumenta arriba. [Axiomas](evidencia/interior/axiomas.txt).
Las consultas, los desgloses y las cardinalidades son externos.

## F4-328. Cuentas de toda la población

* [La primera vía](control/avisosHorizonte.cpp) añade una puerta en
  cada fecha, recorre las paridades y emite sólo diferencias.
* [La segunda](control/terminalHorizonte.cpp) recorre las extensiones
  de los prefijos por su parámetro, aplica en paralelo el criterio
  anterior y el nuevo y compara las marcas terminales.
* [El futuro](control/valorHorizonte.cpp) se valora por supervivencia
  y por pérdida con el vecino. Se usa el motor de Codex B y la
  frontera de peso 69 sin cambiar su tabla. Para cada signo de 36
  se descuenta el caso cuyo vecino ya volvía. Se guardan las tres
  diferencias incluso si sólo cambia la opción con veto.

Las listas brutas difieren. Los saldos por prefijo de 36, con los
tres componentes, coinciden. Se vuelven a cruzar con las 100590
ternas conservadas. A la izquierda se suman supervivientes y a la
derecha diferencias, como en F4-324. El resultado tiene que sumar
exactamente el saldo de F4-325 antes de las puertas nuevas.

| U | Prefijos con cambio | Agotados | Pierden la opción doble | Abiertas en 262143 por mil millones, b=14 |
|---:|---:|---:|---:|---:|
| 36 | 0 | 0 | 0 | 443,645687039 |
| [37](evidencia/horizonte/saldo37.csv) | 196 | 56 | 157 | 443,645436029 |
| [44](evidencia/horizonte/saldo44.csv) | 23909 | 66 | 157 | 443,622897942 |
| [47](evidencia/horizonte/saldo47.csv) | 71019 | 66 | 157 | 443,609941423 |

La última columna se redondea a nueve decimales. Los tres plazos
son acumulativos. En la [unión en 47](evidencia/horizonte/union47.csv)
la garantía mínima supera 99,999952778294 % en binario y
99,999955639005 % con 14 tritos. Las medias superan
99,999995699594 % y 99,999996209592 %. Siguen sobre el umbral
6340 y 6354 padres respectivamente. El control tiene plazo finito
para sus lecturas de inversas. Un signo pendiente puede exigir un
reloj sin tope. Sigue vigente [F4-295](LIMITE_RELOJ.md).

### Control

Las entradas son el intercambio en 36, las tablas de F4-322 y las
de F4-325. `datos` crea una salida nueva. `saldo` verifica las listas
previas, sus [huellas](evidencia/horizonte/huellas.sha256) y los
cruces. Los lemas se compilan junto con los de F4-324.

```bash
bash control/comprobarInterior.sh formal
bash control/comprobarHorizonte.sh datos 4 "$directorio" "$catorce" "$interior" "$plazos"
bash control/comprobarHorizonte.sh saldo 4 "$directorio" "$catorce" "$interior" "$plazos"
```
