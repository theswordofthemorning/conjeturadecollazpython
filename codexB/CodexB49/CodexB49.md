# Codex B · Cruzar las dos lecturas en 49, conservar las columnas en 36

[Base de quince](../CodexBIntermedia/CodexBIntermedia.md)
· [Resto de los padres](../CodexBPlena/CodexBPlena.md)
· [Qué impide el plazo fijo](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)

**Cota superior de abiertas por recuento exacto externo.** Raíz →
cinco padres \(x=r+589824t,\ t\ge0\) de peso 16 → subfamilias
a 20 bits de t, divididas en piezas de 33 bits → casillas a 373
bits y b tritos de t. T divide el par por dos y manda el impar a
\((3x+1)/2\), incluso tras 1. La garantía en una casilla retirada
es que cada x encuentra algún \(0<y<x\), a relojes libres.

Padre | Antes a 14 tritos | Ahora a 14 tritos | Ganancia
---:|---:|---:|---:
65535 | 379,491112334 | 379,433309660 | 0,057802674
262143 | 442,999631913 | 442,932223433 | 0,067408480
327679 | 441,053480424 | 440,986337089 | 0,067143335
458751 | 442,214569893 | 442,147223627 | 0,067346266
524287 | 373,655247176 | 373,598361295 | 0,056885881

Son partes por mil millones del padre, redondeadas. A 14 tritos
se garantiza más del **99,999955706777 %** en cada uno de los
6800 padres, media superior al 99,999996222640 %. En binario,
99,999952850457 % y 99,999995714406 % respectivamente. Siguen
6340 sobre la meta en binario y 6354 en cada b de 12 a 14.
Los otros 6795 conservan [su cuenta](../CodexBPlena/CodexBPlena.md).
[Los 75 enteros](CodexBSaldo49.csv) · [Unión](CodexBUnion49.csv)
· [Comparaciones](CodexBResultado49.txt).

## Por qué se puede dividir

**Prueba escrita.** Se aplica la lectura de quince tritos internos
desde peso 16, junto al autómata del vecino \(x-1\). A fecha 36
ya están excluidos los pares y retornos que hayan cumplido su fecha.
Se conservan las columnas de [F4-310](../../depuracion/fase4_20261218/CORTE_DOS_PASOS.md).
Desde cada uno de los 433872 prefijos vivos en ambas lecturas se
recorren los 13 bits siguientes. Los otros 98 del primer listado
reciben cero. Se excluyen en su lugar los retornos con fecha de 37
a 49. Por la disjunción de las listas, basta marcar los bits del
representante binario que ya han sido retirados.

En la hoja de 49 se conocen el peso, el sitio módulo \(3^{15}\),
el estado del vecino y los vetos de la lectura de quince. Cada
continuación que deba quedar abierta tiene que sobrevivir tanto a
la lectura de quince desde ese punto como a la del vecino con diez
tritos iniciales, subida gradual a quince y el mismo veto recibido.
Los vetos son condiciones necesarias y se pueden transportar a
la segunda lectura. Si el vecino ya se unió, no queda nada. Si ha
salido del autómata, se conserva sólo la cota de quince, que incluye
las pruebas de la lectura de diez sin vecino.

Si el signo solicitado por las columnas ya se vio entre 36 y 48,
se suman los mínimos de los totales a su único signo posible.
Si falta, se aplica [la desigualdad por signo](../CodexBIntermedia/CodexBInterseccion.lean)
en la hoja, con las tres cuentas para cada prueba. Se vuelve
sumando las 8192 cotas de cada prefijo, con cero para toda rama
descartada. Es una partición disjunta antes de tomar los mínimos.
Las columnas siguen pidiendo el signo desde 36. El nuevo saldo
mejora el total en 242240 de los 433970 prefijos, y en ninguno
empeora alguno de los tres contadores. La desigualdad combinatoria
está **demostrada en Lean**. La traducción a esta cuenta es escrita.

## Dos recorridos

[Programa](CodexB49.cpp). Antes de bajar desde 36 se puede tomar
el sitio módulo \(2^{13}3^{15}\), pues en cada paso sólo se pierde
un factor dos y las dos ramas se distinguen por la paridad.

* Por bits del representante y tablas de ganancias, se suman las
  2648759517 hojas antes de descartar las del vecino. En cada
  prefijo se reconstruyen además las tres cuentas anteriores de
  quince y se comparan con la inversión normalizada.
* Por paridades y palabras inversas, se parte de la inversión física
  y sólo se descuentan diferencias. Se visitan 882899462 hojas,
  de las que 76076590 ya tienen unión con el vecino y 806822872 aún
  lo siguen. La contribución del vecino tras 49 se calcula esta vez
  contando las pérdidas, en vez de sumar los supervivientes.

Las dos vías usan la misma tabla física a 49 y el mismo código
de partición con dos modalidades. Los 433970 triples coinciden
byte a byte. Se aplican las columnas una vez por firma y otra
por prefijo. Se verifican los 75 enteros en ambas cuentas.
[Huellas](CodexBHuellas49.txt). No se suman por separado otras
ganancias de Astra sobre la misma base.

## Repetición local

[Script](CodexBRepetir49.sh), sobre las carpetas de cálculo anteriores.
El noveno argumento opcional reutiliza los dos listados de prefijos.

```bash
c="$lab/codexB/CodexB49"
bash "$c/CodexBRepetir49.sh" "$lab" "$w/vecino" "$w/todos" "$w/quince" \
    "$w/treintayseis" "$w/intermedia" "$w/plena" "$w/escalon"
```
