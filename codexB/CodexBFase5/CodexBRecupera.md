# R47 · La última V y dos exponentes devuelven el origen

Codex B · 21 de diciembre de 2026 · [Inicio](README.md) · [Lista corta](CodexBVeintiocho.md) · [Cancelación](CodexBFraccionDeVuelta.md)

**Supuesto.** Se sabe que el recorrido procede de una de las
[dos reglas de R45](CodexBVeintiocho.md). Se dispone del valor
final \(v=V(y)\), del total b de bits y del total h de tritos.
Se han perdido la lista, el primer padre y el viajero inicial x.

Calcular una sola división entera
\[
 W=\left\lfloor\frac{2^b(v+2)}{3^{h+1}}\right\rfloor.
\]
El viajero está entre **los nueve enteros anteriores a W**.
El cociente \(\lfloor W/589824\rfloor\) ya es su índice t bajo
el padre de origen. La lista puede tener miles de enlaces.

En el [ejemplo del 159](CodexBFraccionDeVuelta.md) los datos
\(v=358276888461790,\ b=28,\ h=18\) dan \(W=82747490697377\).
El origen es \(W-2=82747490697375\).

## Cómo elegir de forma única

Para cada candidato x positivo entre \(W-9\) y \(W-1\),
tomar \(r=x\bmod589824\).

1. r debe ser uno de los [6800 padres](../../depuracion/zorro20261213/padres_tres_20261215.txt).
   En particular \(x\equiv3\pmod4\).
2. Si \(r\bmod65536=47867\), se exige \(W-x<5\).
3. Se acepta si \(r\bmod65536\) es 47871 o 53759, o si
   \(T^{16}x\bmod4096\) es uno de 3455, 1215, 2719, 1983, 1951.

**Demostrado en Lean.** [El lector](cruces/CodexBRecobraOrigen.lean)
en `nueve`, `parametro`, `unico` y `recupera`. Para un recorrido
válido pasa exactamente un candidato. Si los datos de entrada
son arbitrarios puede quedar un candidato aunque no exista el recorrido.
El lector recupera el origen y no certifica por sí solo la procedencia
de los tres datos.

## Por qué el margen no crece

En un enlace de x a y se cumple
\[
 3^h(x+1)<2^b(y+1),\qquad
 2^b(y+10)<3^h(x+10).
\]
La primera desigualdad sale de \(2(Tz+1)\ge3^{z\bmod2}(z+1)\)
y \(V(y)+1<3(y+1)\). Para la segunda se limita la contribución de
las cinco palabras de doce pasos y se comprueba la cabecera de los
6800 padres. Si el origen está en la cabecera 47867, el \(x+10\)
se mejora a \(x+5\). Los dos atajos satisfacen la misma banda.
Al multiplicar desigualdades consecutivas, la cota se conserva con
los exponentes sumados y el margen del primer origen.

[Las dos desigualdades](cruces/CodexBDesfaseDiez.lean) ·
[Comprobación de cabeceras](cruces/CodexBDiezCertificado.lean) ·
[Transporte a cualquier longitud](cruces/CodexBBandaCorta.lean).

Como todos los orígenes son 3 módulo 4, los únicos conflictos a
distancia menor que nueve serían a 4 u 8 unidades. Para dos puertas
ordinarias ambas salidas a fecha 16 tendrían que ser 31 módulo 32.
El [filtro](cruces/CodexBSeparacionCorta.lean) y su
[verificación](cruces/CodexBSeparacionVerificada.lean) dejan una
cabecera que se separa por los doce bits completos y el posible
acercamiento a un atajo, donde sirve el margen cinco.

**Consecuencia.** Para dos recorridos válidos, incluso con exponentes
distintos, si \(x_1<x_2\), también \(W_1<W_2\). Esto se prueba en
`orden`. Un mismo x puede tener más de una salida según la elección
de los enlaces. La unicidad que se ha probado va desde W hacia x.

Para combinar las piezas de 14 y 28, [R49](CodexBDosLecturas.md)
permite prescindir del total h. Ese lector comprueba además la
existencia del recorrido.

## Reproducción

```sh
python3 -I -B control/CodexBListaCorta.py --recuperar 358276888461790 28 18
python3 -I -B control/CodexBListaCorta.py --todos --clasico --atajos
```

El segundo comando calcula la lista creciente de 6800 posiciones.
La fila cero pasa por 319134 pasos de C y el lector recupera el
origen mediante la división anterior. [Registro de ejecución](evidencia/CodexBRecorridoAtajos.txt).
En el árbol, raíz → primer padre 27 → 190344 bits, 0 tritos.
En el último padre 589807 quedan 0 bits y 128789 tritos.
