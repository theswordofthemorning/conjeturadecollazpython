# Codex B · Cruzar el vecino con la lectura completa desde peso 16

[Base a fecha 36](../CodexB36/CodexB36.md)
· [Signo de F4-236](../../depuracion/fase4_20261218/UN_SIGNO.md)
· [Reglas de precio de Codex B](../CodexBPrecision/CodexBPrecision.lean)

**Cota superior de abiertas por recuento exacto externo**. Raíz →
los cinco padres \(x=r+589824t\) de peso 16 → subfamilias a 20 bits
de t → casillas de 373 bits y \(b=0,\ldots,14\) tritos. El atajo T
divide el par por dos y lleva el impar a \((3x+1)/2\), también tras 1.
Se exige para cada x un socio positivo menor con dos relojes libres.

Padre | A fecha 36 con el vecino | Tras el cruce | Rebaja
---:|---:|---:|---:
65535 | 379,676716602 | 379,491112334 | 0,185604268
262143 | 443,216207972 | 442,999631913 | 0,216576059
327679 | 441,268881190 | 441,053480424 | 0,215400766
458751 | 442,430786928 | 442,214569893 | 0,216217035
524287 | 373,837953743 | 373,655247176 | 0,182706567

Unidades por mil millones a 14 tritos, redondeo al más próximo.
Se mantienen los valores de los otros 6795 padres. Los pisos de
cobertura en binario y en el cruce son **99,999952843272 %** y
**99,999955700036 %**. Siguen 6340 y 6354 sobre la meta.
[Quince niveles](CodexBUnionIntermedia.csv) · [saldos](CodexBSaldoIntermedia.csv)
· [comparaciones](CodexBMezcla.txt).

## 1. Se requieren las mismas opciones de signo

**Prueba escrita**. Considerar un prefijo binario a fecha 36. A cada
palabra posterior de 353 bits se le asocian los signos que todavía
admite una prueba, entre 0 y 1. El signo real es la paridad en la
primera entrada de resto 1 módulo 3 desde la fecha 36. Siempre
existe para los naturales de partida. Si el resto es 2, los pasos
impares lo conservan y el siguiente par lo lleva a 1. No hay una
racha infinita de impares desde un entero positivo, pues cada uno
consume un factor dos del sitio más uno.

Sea L el conjunto de palabras que aún admiten el signo 1, o sea
las que sobreviven al añadir el veto de 0. R es el que admite 0.
Los tres contadores de la prueba son
\(u=|L\cup R|,\ l=|L|,\ r=|R|\). Se permite que una palabra tenga
los dos signos si el prefijo mirado no los distingue. Usar primas
para la segunda prueba. Una palabra que deba seguir abierta tiene
que admitir **el mismo signo real en las dos**. En consecuencia
\[
  l_*=\min(l,l'),\quad r_*=\min(r,r'),\qquad
  u_*=\min(u,u',l_*+r_*)
\]
acotan las intersecciones por signo y su unión. Si C y D cuentan
las columnas que dejan posibles los signos 0 y 1, respectivamente,
y E las que dejan los dos, la cota del prefijo es
\[
                 (C-E)r_*+(D-E)l_*+E u_* .
\]
Se usan las columnas de [F4-310](../../depuracion/fase4_20261218/CORTE_DOS_PASOS.md).
Es una cota de cardinalidad. No se identifican las intersecciones
de las palabras sólo con los tamaños de cada conjunto.

**Demostrado en Lean**. [CodexBInterseccion](CodexBInterseccion.lean),
`mixto` y `dosPiezas`, comprueba la cota para conjuntos
finitos y la desigualdad que permite afinarla
al dividir en piezas. [Axiomas](CodexBLean.txt). La conexión con
los programas, la cuenta y la regla de signos se justifican aparte.

## 2. Dos pruebas binarias diferentes

* La [primera](../CodexB36/CodexB36.md) lleva el vecino \(x-1\)
  hasta el impar 69. Empieza con diez tritos internos y alcanza
  quince en el impar 73.
* La segunda lee quince desde el peso 16 y omite el autómata
  del vecino. En cada paso ya se conocen esos tritos del sitio
  por la pendiente \(3^w\) tras fijar el prefijo. En ambas se
  conservan los pares de 34 y los retornos disjuntos hasta 49,
  la saturación a peso 256 y la prueba de tres bits tras 389.

Para x pequeño se conserva F4-156, como en F4-240.
Se calcularon los 439937 prefijos activos de la segunda por
[coordenada normalizada](CodexBIntermedia.cpp) y por
[coordenada física](CodexBIntermediaB.cpp). Los tres contadores
coinciden en cada uno. La primera deja 433970. Son comunes 433872.
En 297473 de los de la primera mejora la cota sin condicionar el
signo. De ellos, en 32230 se baja incluso del menor de los dos
totales. Los 6065 prefijos exclusivos de la segunda ya están
cerrados por la primera.

El [cálculo por firmas](CodexBMezcla.py) usa las 100590 firmas
de la primera y asigna peso cero cuando corresponde. El
[contraste directo](CodexBColumnas.cpp) vuelve a leer los dos
datos por prefijo, verifica las tres cotas y aplica las columnas
a cada uno por separado. Coinciden los 75 enteros finales.

## 3. Verificación

El [script](CodexBRepetirIntermedia.sh) prepara localmente las
[dos bibliotecas](CodexBMotores15.py) a partir de
[la inversión de 15](../CodexBQuince/CodexBQuince.md).
Usa sólo las entradas de la [repetición de 36](../CodexB36/CodexB36.md#repetición).
Conviene ejecutar las dos inversiones por separado como hace el script.
En el HP se utilizaron cinco hilos y 22 GiB de memoria disponible.
El quinto argumento opcional reutiliza las tablas de una corrida
completa. La salida `capa49` guarda para el cálculo siguiente
las respuestas en los pesos 31 a 49. La [huella de esa capa](CodexBHuella49.txt)
usa un [orden fijo](CodexBOrden49.cpp) independiente de la asignación
de memoria entre hilos. [Huellas](CodexBHuellas.txt).
[Reproducción formal](CodexBFormal.sh).

```bash
b="$lab/codexB/CodexBIntermedia"
bash "$b/CodexBFormal.sh" ~/trabajoB/mathlib
bash "$b/CodexBRepetirIntermedia.sh" "$lab" "$w/vecino" "$w/treintayseis" "$w/intermedia"
```
