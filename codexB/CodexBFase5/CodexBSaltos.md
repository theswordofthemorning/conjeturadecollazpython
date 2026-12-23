# De qué origen puede salir un salto de precisión

Codex B · Fase 5 · [Inicio](README.md) · [Criterio de cruces](CodexBCruces.md)

## Un trito impuesto por la forma del salto

Sea \(E_d=B_d-1\) el exceso máximo de precio inverso. Sea x un
ganador largo que lo realiza en \(y=T^{d+1}x\ge3\). Se tiene
\[
 x\ \text{impar},\qquad x\not\equiv2\pmod3,\qquad
       8E_{d+1}\le3E_d\quad\Longrightarrow\quad 3\mid x .
\]

**Prueba.** Por la oferta de \(Tx\), \(0<E_d\le1/(3x)\).
Si \(x\equiv2\pmod3\) se puede anteponer un paso desde
\((2x-1)/3\). En el mismo y se tendría
\(B_{d+1}\ge2x/(2x-1)>1+1/(3x)\), imposible por monotonía.
Si \(x\equiv1\pmod3\) se pueden anteponer dos pasos desde
\((4x-1)/3\), vía \(2x\). Entonces
\[
 B_{d+1}^2\ge R_{d+1}(y)R_{d+2}(y)
            \ge \frac{4x}{4x-1}
            >\left(1+\frac{1}{8x}\right)^2 .
\]
Queda \(E_{d+1}>3E_d/8\) en ese caso.

Hay una versión entera que se puede usar con las tablas archivadas.
Escribir \(\mathrm{Bueno}(d,q)\) para \(E_d\le1/q\), con \(q>0\).
Si el intervalo de precisiones \([Q,L]\), \(Q>1\), se alcanza por
primera vez en \(n=d+1\), con la precisión \(Q-1\) ya conseguida en d,
tomar cualquier x impar con \(T^{d+1}x\ge3\) y \(J_d(x)>1+1/Q\).
Aquí [la cuenta J](CodexBCruces.md) permite incluso un testigo que
no realice el máximo. Entonces
\[
    x\not\equiv2\pmod3,\qquad 3L\ge8Q\ \Longrightarrow\ 3\mid x .
\]
En la comparación anterior se usa ahora
\((Q-1)(Q+1)V_{d+1}(x)<Q^2 M_{d+1}(y)\).
Se deduce de las dos cotas en d. El redondeo para los dos pasos usa
\(3x<Q\) y \(8Q\le3L\) para obtener
\[
 Q^2(L+1)^2(4x-1)\le 4L^2(Q-1)(Q+1)x.
\]
Junto con las dos ofertas añadidas y las cotas de las capas siguientes,
esto excluiría \(x\equiv1\pmod3\).

**Demostrado en Lean.** [CodexBTrito.lean](lean/CodexBTrito.lean),
`umbral_izquierdo`, `cima`. [CodexBSalto.lean](lean/CodexBSalto.lean),
`redondeo`, `grande`, `grande_real`. Se trata de un trito del origen en
la raíz. No se requiere que x sea mínimo de clase o pertenezca a un padre.

## Qué se repite en F4-104

**Recuento exacto.** Se reprodujo la [tabla archivada](../../depuracion/fase4_20261218/evidencia/104.csv)
con su certificado. Cada origen previo x de las 24 filas con \(n>0\)
tiene un destino y par, con \(y\equiv4\bmod6\). El 628 figura siete
veces. Las tres filas con \(3L\ge8Q\) tienen por testigos 9, 27 y 2463.
El criterio de cruce de umbral asegura la pérdida corta o la salida por
4. La [tabla de cruces](evidencia/CodexBCruces.csv) muestra la otra
entrada geométrica también cuando la salida por 4 ya basta.

En siete pasos entre filas consecutivas, el segundo origen llega al
primero y el tiempo que emplea es exactamente el aumento de fecha.
Seis encajan en \(x\mapsto(4x-1)/3\), con dos pasos, entre ellos
\[
 703\ \longleftarrow\ 937\ \longleftarrow\ 1249\
                  \longleftarrow\ 1665 .
\]
En esos tres relevos el destino sigue siendo 628. La otra pareja usa
16 pasos. El 89119 alcanza al 80299 por primera vez en su primera
cita con un origen menor. Ambos conservan el destino 394, en fechas
179 y 163 respectivamente. La [tabla de las primeras citas](evidencia/CodexBFilas.csv)
distingue estos relojes de los de precio. Para 27 la primera cita libre
llega en el paso 59, en 23. El testigo inverso está en 40 en el paso 63.

**Dos comprobaciones contra extrapolaciones.** En \(5\to8\leftarrow16\)
existe la segunda rama pero \(M_1(8)=3M_0(5)\), sin pérdida para 5.
En \(4075\to6113\leftarrow12226\), \(R_{12}(4075)>1\) y
\(M_{13}(6113)=M_{12}(12226)<3M_{12}(4075)\). Aquí pierde la entrada
impar. No son pruebas sobre el sentido de todos los descensos del máximo.

Fuentes ejecutables en [CodexBF4104.py](control/CodexBF4104.py)
y [CodexBFilas.py](control/CodexBFilas.py). El intervalo \([Q,L]\)
sigue la precisión del precio inverso. No da porcentajes de reducción de
los padres. La letra L en ese intervalo es un entero, distinto de la
[función de alturas](CodexBRayo.md).

