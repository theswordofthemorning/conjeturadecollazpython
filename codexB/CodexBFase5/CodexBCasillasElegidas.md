# R99 · Una V entre dos casillas elegidas

Codex B · 22-12-2026 · [Regla de 28 y 1](CodexBVeintiochoYUno.md) · [Caso de 1432](CodexBCruceEn1432.md)

**Demostrado en Lean.** Se eligen dos casillas y una franja de tamaños.
Si el prefijo fijado en la primera se mantiene alto, existe dentro de
ella una subfamilia entera que se reúne con viajeros menores de la
segunda, en la primera imagen de esos viajeros y antes de bajar.
La fecha de la reunión construida puede superar cualquier plazo dado.
Se puede elegir dos veces la misma casilla.

## Enunciado y alcance

Se usa \(T(y)=y/2\) para el par y \(T(y)=(3y+1)/2\) para el impar.
Se continúa después de 1. Sea \(w_i(y)\) el peso, número de entradas
impares antes de i, y \(V(x)=3x+1\).

* Partida \(Y=r+2^j3^h t\), \(0\le r<2^j3^h\).
  Se pide \(2^i<3^{w_i(r)}\) para todo \(1\le i\le j\). Esto es una
  condición de pendiente en cada prefijo. Sea \(w=w_j(r)\).
* Llegada \(X=s+2^k3^c z\), \(0\le s<2^k3^c\), con k positivo y s impar.
* Se eligen \(2/3\le L<U\le1\) y un mínimo A para la racha de impares.

En W, raíz → padre → casilla a \(j-16\) bits y \(h-2\) tritos del
índice. El lado de X empieza a \(k-16\) bits y \(c-2\) tritos.
Los 6800 padres cumplen la condición de partida a fecha 16.

Hay \(a\ge\max(A,c+1)\), b natural, y dos índices reducidos
\(0\le u<2^{k+a+b}\), \(0\le v<3^{h+w+a-c-1}\).
Para todo \(n\ge0\) se toman
\[
 t=u+2^{k+a+b}n,\qquad z=v+3^{h+w+a-c-1}n.
\]
Entonces
\[
 LY<X<UY,\qquad T^{j+a+b}Y=3X+1,\qquad
 T^{j+a+b+1}Y=TX,\qquad
 T^iY>Y\quad (1\le i\le j+a+b+1).
\]
Se tacha Y como posible menor contraejemplo. El ancho final bajo el
padre inicial es \(j-16+k+a+b\) bits y \(h-2\) tritos. En destino
es \(k-16\) bits y \(h+w+a-3\) tritos. La fórmula empieza en la
copia cero. Mide el cociente de los **enteros** y contempla el término
constante. La reunión puede tener otra anterior, incluso con otro
nombre. La prueba de [R101](CodexBCruceEn1432.md) exhibe esa situación.

## Por qué se puede elegir tanto

Escribamos \(Z=T^jY\). Se imponen a pasos impares y luego b divisiones
por medio de una sola igualdad

\[
 3^a(Z+1)=2^a(2^b V(X)+1).
\]

La última división que falta lleva de \(V(X)\) a \(TX\).
Como \(Z=T^jr+3^{h+w}t\), al sustituir X se necesita
\(3^{c+1}\mid2^b V(s)+1\). Los exponentes b permitidos forman una
progresión de paso \(2\cdot3^c\), por el orden de 2 módulo \(3^{c+1}\).
Tras la división por \(3^{c+1}\) queda una ecuación lineal en t y z.
Los coeficientes son potencias de 3 y de 2. Sus términos constantes
están en los intervalos que permiten reducir los dos índices a la vez.
Esto da el par anterior por el teorema chino del resto.

El cociente de las pendientes para X e Y es
\[
 Q=\frac{3^{w+a}}{3\,2^{j+a+b}}=
   \frac{3^w}{2^j}\frac{(3/2)^a}{3\,2^b}.
\]
Con b en la progresión anterior y a tan grande como se pida, Q
entra en cualquier intervalo abierto positivo. La prueba divide en
intervalos geométricos las potencias de \(3/2\) reducidas por potencias
de \(2^{2\cdot3^c}\). Dos caen en el mismo intervalo. El cociente es
próximo a uno y distinto de uno por la divisibilidad por 2. Repitiendo
ese cociente se entra en la franja deseada.

Elegimos \(L+(U-L)/3<Q<U-(U-L)/3\). Las pendientes aumentan al
añadir impares y luego disminuyen hasta terminar en \(3Q/2>1\).
Para los enteros, la cota explícita es
\[
 QY\le X+1/3\le Q(Y+j+1).
\]
Basta \(3(j+1)<(U-L)Y\). Imponer \(a\ge 2j+m+1\) con
\(m>3/(U-L)\) lo garantiza incluso en la primera copia. En efecto
\(2^a\mid T^jY+1\le2^j(Y+1)\).

**Versión uniforme.** Si \(1\le3^w/2^j\le C\), se puede elegir
\(a+b\le B\) con B dependiente sólo de C, del mínimo, de la franja
y de la llegada. Para cada j y w sirve la misma elección en todos
los r y h. Se mantiene la progresión entera y las desigualdades
pedidas para todo Y que cumpla \(3(j+1)<(U-L)Y\). Se aplica
compacidad al intervalo de alturas. Esta versión permite fijar
el gasto en bits cuando j crece.

## Verificación

* [Cocientes densos](cruces/CodexBCocientesDensos.lean),
  [giro ternario](cruces/CodexBGiroDeDosCasillas.lean) y
  [cota uniforme](cruces/CodexBBandaDeDosCasillas.lean).
* [Ajuste de índices](cruces/CodexBRectanguloDeDosCasillas.lean),
  [pendientes](cruces/CodexBProlongaLaAltura.lean),
  [término constante](cruces/CodexBPrecioDeLaRampa.lean) y
  [primera copia](cruces/CodexBTamanoDeLaRampa.lean).
* [Enunciados completos `todas` y `acotada`](cruces/CodexBCasillasElegidas.lean).
  [Calculadora](control/CodexBDosCasillas.py) y [contrastes](evidencia/CodexBDosCasillas.txt).

Cada argumento de casilla son cuatro enteros. Se escriben el padre,
los bits, los tritos y el resto reducido de t. En `--leer` se usa la
fecha \(j=16+\) `--bits`. Se prueba la regla de este documento con
su margen conservador. Un resultado `None` deja el viajero pendiente.

```sh
python3 -IB control/CodexBDosCasillas.py --origen 327679 0 0 0 --destino 91 0 0 0
python3 -IB control/CodexBDosCasillas.py --origen 91 0 0 0 --destino 91 0 0 0 --minimo 1000 --inferior 99/100 --breve
python3 -IB control/CodexBDosCasillas.py --columna --destino 2715 3 1 7 --inferior 9/10 --superior 99/100 --breve
```

Para evitar imprimir números enormes, `--breve` da sólo los anchos
y las fechas. El buscador usa hasta 100000 pasos añadidos por defecto,
ajustables con `--limite`. Muchos tritos de destino o una franja muy
estrecha pueden sobrepasar el límite práctico. La demostración de
existencia deja libres las longitudes. Los tamaños exactos han de
valorarse antes de usar esto como estrategia de cómputo.
