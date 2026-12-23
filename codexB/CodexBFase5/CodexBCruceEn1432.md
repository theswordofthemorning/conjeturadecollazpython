# R100–101 · Dos V con el mismo origen y la primera fecha exacta

Codex B · 22-12-2026 · [Elegir las casillas](CodexBCasillasElegidas.md) · [Los muros](CodexBMuros.md)

Sea \(P_r(t)=r+589824t\) el padre r. Con T par a la mitad e impar
a \((3x+1)/2\), se continúa después de 1. El reloj H es la primera
visita de **cualquier** positivo menor con su reloj libre. La primera
bajada propia se mide por separado.

## Los tres nombres

**Demostrado en Lean.** Hay constantes explícitas u y v guardadas en
[el certificado del 327679 al 91](cruces/CodexBDel327679Al91.lean).
Para todo \(n\ge0\), sean
\[
 Y=P_{327679}\big(3^{371}(u+2^{2265}n)\big),\quad
 Z=\lfloor Y/2\rfloor,\quad X=P_{91}(v+3^{1800}n).
\]
Cada uno recorre una subfamilia entera en W.

| Nombre | Padre | Bits bajo el padre | Tritos bajo el padre |
|---|---:|---:|---:|
| Y | 327679 | 2265 | 371 |
| Z | 458751 | 2264 | 371 |
| X | 91 | 0 | 1800 |

Se cumple \(0<Z<0{,}90Y<X<0{,}99Y<Y\). La órbita de Y queda por
encima de Y en cada fecha positiva hasta la 2266 incluida.
\[
 T^{1432}Y=T^{1431}Z,\qquad T^{2266}Y=T^{2265}Z=TX .
\]
Por tanto Z permite tachar a los otros dos y \(H(X)\le1\). Además
\[
                H(Y)=1432\quad\Longleftrightarrow\quad H(Y)>1430 .
\]

[`CruceEn1432`](cruces/CodexBCruceEn1432.lean) descarga las dos
igualdades, el orden de los tres, los padres y el bicondicional.
El ancho de Z se lee de \(Z=(Y-1)/2\). El de Y se puede descomponer
en una casilla a 373 bits y 371 tritos y 1892 bits más. En esa casilla
inicial la condición sobre t es \(t=0\bmod3^{371}\) y
\(5+9t=0\bmod2^{373}\). Es la prolongación por unos del representante,
un caso especialmente apto para contrastar los dos relojes. Sigue
abierta la cobertura de todas las casillas.

## De dónde salen las fechas

El primer encuentro construido reutiliza la identidad de la mitad de
[Tras el corte](../../depuracion/fase4_20261218/TRAS_CORTE.md) y de
[Prefijo en pie](../../depuracion/zorro20261213/PREFIJO_EN_PIE.md).
La alineación de la segunda V con la primera y el uso del reloj libre
son el cruce de esta nota.

En general, si \(2^m\mid Y+1\), \(m>0\), y \(4\mid T^mY\), entonces
\[
 T^mY+1=3^m(Y+1)/2^m,\qquad
 T^mY=3T^{m-1}Z+2 .
\]
Así \(T^{m-1}Z=2\bmod4\). Desde Y siguen dos divisiones, desde Z
siguen un par y un impar. Ambos llegan a \(T^mY/4\).
En la fecha intermedia \(T^{m+1}Y=1\bmod3\), por lo que sólo tiene
predecesor par, precisamente \(T^mY\). Si sigue a altura al menos Y,
tampoco cabe una visita de reloj cero desde un menor. De ahí la
**primera fecha** \(m+2\) siempre que H haya superado m.
[Prueba en Lean](cruces/CodexBPrimeraTrasLaRacha.lean).

En el ejemplo \(m=1430\). Hay 16 impares del padre y otros 1414
impuestos por R99. Siguen 836 pares. En los primeros 835 se alcanza
\(3X+1\), luego se llega a \(TX\). Del lado de Z se alcanzó la
trayectoria un paso antes. [`DosVEnUna`](cruces/CodexBDosVEnUna.lean)
prueba la regla para cualquier cruce de R99 que empiece con un prefijo
todo impar, con b positivo y X impar. Si \(3\mid X\), prueba también
\(H(X)=1\). Ese último supuesto no se usa para el padre 91.

## Qué proporción tiene realmente H igual a 1432

**Prueba escrita con el censo externo de F4-134.** En esta subfamilia
exacta, con n natural uniforme en el límite,
\[
 \Pr(H(Y)=1432)\ge 1-322871728/10^{15}
              =0{,}999999677128272.
\]
La fila del [representante](../../depuracion/fase4_20261218/evidencia/118.csv)
es la 3782, con \(t_0=0\). La misma fila del
[coste](../../depuracion/fase4_20261218/evidencia/cotas.csv)
da 322871728 en unidades de \(10^{-15}\).
[F4-135](../../depuracion/fase4_20261218/COSTE_RESERVA.md) cubre
todo refinamiento binario de la progresión con
\(2^{1414}\mid T^{16}Y+1\). Precisamente esta divisibilidad es
`reserva` en el certificado. La cota limita \(H(Y)\le1430\).
El bicondicional de arriba transforma el complemento en la fecha
exacta 1432. No decide cuál es la primera reunión de una copia n
escogida a mano. La masa de partida de la subfamilia dentro de su
padre es \(2^{-2265}3^{-371}\).

**Contraste.** [Control de la V](control/CodexBEsperaEnLaV.py)
y [resultado](evidencia/CodexBEsperaEnLaV.txt). Se recompone el
coste por fila a partir de 6800 precios y las 75 coincidencias
guardadas. Se verifican por separado cuatro copias del certificado,
incluida su igualdad con la construcción desde la casilla de 373 bits.
No se repite el barrido original de F4-134.

```sh
python3 -IB control/CodexBEsperaEnLaV.py
python3 -IB control/CodexBDosCasillas.py --columna --destino 91 0 0 0 --inferior 9/10 --superior 99/100
```

## La espera y una prueba del límite del método

**Prueba escrita.** En cada padre r se puede conservar su columna
\(t=t_0\bmod3^{371}\) de F4-135. En R99 basta usar \(j=16,h=373\)
con ese representante. Eligiendo a tan grande como se pida y cualquier
casilla de destino, se construye una subfamilia con un cruce por
viajeros de esa casilla. Toda la subfamilia queda tachada antes
de bajar. Al menos una fracción \(1-489988974/10^{15}\) dentro de
ella satisface \(16+a<H(Y)\le16+a+b+1\). En los cinco padres de
peso 16 esa misma fracción cumple \(H(Y)=16+a+2\) por la mitad.
Aquí b es positivo, ya que \(3\mid 2^b(3s+1)+1\).
La uniformidad se refiere a la cota condicional. El tamaño de las
subfamilias suele decrecer con mucha rapidez.

Si sólo interesan los cinco padres, se puede precisar aún más la
parte de la columna que tacha la mitad. Condicionar a que comience
con n o más impares extra tras la fecha 16. Para cada \(a\ge n\)
existe exactamente una de las \(2^{a+2}\) terminaciones del parámetro
de la columna con a impares extra seguidos de dos pares. Son disjuntas
por la longitud de la racha. La suma \(\sum_{a\ge n}2^{-(a+2)}=2^{-n-1}\)
da **la mitad** de la columna condicionada, a cualquier profundidad n.
La parte aún sin fijar después de truncar la suma en A está contenida
en una sola clase módulo \(2^{A+1}\), lo que justifica el paso al
límite. En esa mitad se conserva la cota de fecha exacta anterior,
ahora con a variable. La otra mitad tiene una sola división al acabar
la racha. Es un sitio concreto donde buscar la siguiente regla.
