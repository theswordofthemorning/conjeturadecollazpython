# El 90 y el 91 se sincronizan con dos relojes y fallan con un tercero

Codex B · 21 de diciembre de 2026 · [Mapa](CodexBRelaciones.md) · [Reparto](CodexBRepartoReloj.md)

El reloj c cuenta una unidad al dividir por dos y c unidades al
hacer \(3x+1\) en el mapa clásico C. Se permiten valores enteros
\(c\ge0\). Dos viajeros empatan cuando alcanzan un punto común con
el mismo total en el reloj c. Pueden seguir después del 1.

| Reloj | Qué exige |
|---|---|
| \(c=0\) | Mismo número de divisiones. Equivale a coincidir al mismo paso de T. |
| \(c=1\) | Mismo número de pasos de C. |
| \(c=2\) | El paso impar dura el doble que la división. |

Para cada c se puede escoger otro punto de encuentro. La equivalencia
con T incluye el caso en que el último paso de C haya sido impar.
[Demostración en Lean](cruces/CodexBEncuentroReloj.lean).

## Dos vecinos concretos

| Origen | Paso d de T en que está en el 1 | Impares w | \(d-2w\) |
|---|---:|---:|---:|
| 90 | 13 | 4 | 5 |
| 91 | 59 | 33 | −7 |
| 90, después de 23 vueltas adicionales | 59 | 27 | 5 |

En el paso 59 comparten sitio y la diferencia de pesos es 6.
Para un empate en el reloj c es necesario y suficiente que \(c+2\)
divida 12. Empatan exactamente para **0, 1, 2, 4 y 10**. Nunca se
sincronizan con los dos conteos iguales. El 90 ya pasó por 1.
Esta pareja queda fuera de la coalescencia de Gao.
[Recorridos y clasificación en Lean](cruces/CodexBNoventa.lean).

## Cuando se fija un viajero z

Si el camino de z no repite ningún punto, los x que empatan con él
en cualquier reloj c fijado tienen densidad cero, incluso en cada
progresión de paso positivo. La [clase a fechas libres](CodexBRepartoReloj.md)
tiene densidad positiva.

Si su camino termina en un ciclo de longitud mínima \(H+W\) en C,
con H divisiones y W pasos impares, la fracción que empata con z
**dentro de esa misma clase** es
\[
                             \frac1{H+cW}.
\]
La fracción es un límite natural, igual en cada progresión fija.
La fórmula se mantiene si z necesita una entrada larga antes del
ciclo. Se puede prolongar cualquier encuentro hasta un punto del
ciclo y dar vueltas completas allí. El empate es posible exactamente
cuando la diferencia previa de cuentas es múltiplo del coste de
una vuelta. El [reparto de los restos](CodexBRepartoReloj.md)
da la fracción indicada. [Prueba del caso cíclico](cruces/CodexBRelojCiclico.lean)
· [Prueba de la fuga](cruces/CodexBEncuentroReloj.lean).

## Qué revela el segundo reloj

Sean \(x,z>0\) con \(T^d x=T^d z\). Fijamos la diferencia
\(D=|w_d(x)-w_d(z)|\). Todos los pasos posteriores añaden los
mismos impares a los dos viajeros. Por ello D ya no cambia.

**Si \(D=0\)**, empatan en todos los relojes.

**Si \(D>0\)** y empatan también en algún reloj \(c>0\), las dos
trayectorias terminan en un ciclo. En efecto, de no repetirse z, la
diferencia de cuentas en cualquier punto común sería única como
entero. Ya sabemos que es \(cD\) en valor absoluto. Con un ciclo,
la regla exacta es
\[
                H+cW\ \mid\ cD.
\]
En particular, si se sincronizan también en C, la longitud clásica
mínima del ciclo **divide D**. Esto es más fuerte que una cota de
espera. Indica qué longitudes serían posibles sin conocer el ciclo.

**El límite del segundo reloj.** Siempre se tiene
\[
                        c+2\le 2D.
\]
Para verlo, \(H+cW\) divide también \(HD=(H+cW)D-cDW\).
Así \(H+cW\le HD\). Cada paso impar desde un positivo \(y\) aumenta
su valor por un factor \(3+1/y\le4\). En una vuelta esto obliga a
\(H\le2W\). De ambas desigualdades sale \(cW\le2W(D-1)\). La
igualdad exige \(H=2W\), posible sólo si se pasa por el 1.

Recíprocamente, en el ciclo del 1 se tiene \(H=2,W=1\). El criterio
se convierte en \(c+2\mid 2D\). Por eso, para **\(D\ge2\)**,
\[
 \boxed{\quad x\text{ y }z\text{ empatan con }c=2D-2
       \quad\Longleftrightarrow\quad z\text{ llega al }1.\quad}
\]

Con \(D=1\) ningún segundo reloj positivo sirve. El caso extremo
da una equivalencia, y no proporciona una construcción del encuentro
sin saber si se llegará al 1. Las pruebas de estas implicaciones
usan aritmética de las órbitas.

[Cotas del ciclo](cruces/CodexBCotaCiclo.lean) ·
[Divisibilidad y existencia del ciclo](cruces/CodexBSegundoReloj.lean) ·
[Extremo exacto](cruces/CodexBExtremoReloj.lean).

## Todos los relojes frente a una colección finita

Para cualquier z positivo, empatar para **todo** c equivale a tener
un encuentro en T con fecha y peso iguales. Basta mirar primero el
reloj 0. Si D fuese positivo, un c mayor que \(2D\) lo impediría.
El conjunto tiene [densidad cero](cruces/CodexBDesfasesAcotados.lean).

Para z que llega al 1, elegir primero una colección finita no vacía
S de relojes. Sea \(M=\operatorname{mcm}_{c\in S}(c+2)\). Exigirlos
todos equivale a exigir el reloj \(M-2\). Dentro de la clase del 1
la proporción que los cumple es \(1/M>0\). En particular T y C
juntos dejan \(1/6\). Esto explica por qué agregar relojes finitos
puede ir separando más viajeros sin alcanzar la condición de fecha y
peso idénticos. [Prueba en Lean](cruces/CodexBRelojesFinitos.lean).

**Qué se conserva de la igualdad identitaria.** La reunión a fechas
libres de dos viajeros sigue siendo una relación más amplia. El 11 y
el 10 se reúnen a fechas libres y nunca con el mismo paso de T.
[Ejemplo y obstrucción para toda franja fija](CodexBDesfaseFranja.md).

