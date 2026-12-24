# Dos maneras de ver una V antes de tiempo

Omar Said · Cartografía de las V · Codex B · R319–328 · 22 de diciembre de 2026  
[La regla que sí certifica](CodexBTechoDeLectura.md) · [Control entero](control/CodexBDosFalsasUves.py) · [Resultados](evidencia/CodexBDosFalsasUves.txt)

## Dos preguntas distintas sobre un dibujo

Un sitio es un entero con resto 2 u 8 módulo 9. U lo lleva al
siguiente sitio por el atajo T de Collatz. El dibujo \(W_k(x)\)
graba k cifras a partir del sitio x. A vale 0, C vale 1, D vale 2
y B o E valen 3. Los sitios se numeran desde cero.

* ¿Dos posiciones que tienen el mismo dibujo son el mismo sitio?
* Aunque las posiciones difieran, ¿hay **algún** sitio compartido
  dentro del mapa que estamos viendo?

**Demostrado en Lean.** Fije cualquier entero \(c\ge0\) y use
\(k=w+c\) cifras para sitios iniciales de hasta w bits. Hay pares
de tamaño arbitrariamente grande con dibujo inicial idéntico para
los que falla la primera pregunta y se confirma la segunda.
Hay otros para los que **fallan las dos**. En ellos se comparan
todas las posiciones de 0 a k de ambas ramas. Todavía podrían
encontrarse después. Una V falsa en una ventana es compatible con
que Collatz sea verdadera.

## 1. Una reunión que sí llega

Las dos primeras ramas pequeñas permiten ver el efecto a mano.

| Posición de U | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Primera | 17 | 26 | 20 | 8 | 2 |
| Segunda | 35 | 53 | 80 | 20 | 8 |

Ambas emiten 2233. El primer sitio que comparten es 20, en las
posiciones 2 y 3. Este ejemplo corto ilustra la construcción.
Para superar el presupuesto de w bits se usan otros exponentes.

Sea \(x=9\cdot2^p-1,\ y=9\cdot2^{p+1}-1,\ w=p+5\).
Los ascensos iniciales están separados. Al salir de los p primeros
enlaces de U, \(X+1=9\cdot3^p,\ Y=2X+1\).
Para \(r=c+4\) se elige p tan grande como se quiera con

\[
 261\cdot3^p\equiv15\pmod {2^{3+\lceil5r/2\rceil}}.
\]

Ahora \(v=UY=4UX=4u,\ Uv=u\). El sitio u es de tipo 2 y v es de
tipo 8. Se tiene \(12D(u)=261\cdot3^p-15\), donde
\(D(z)=(29z-2(z\bmod9))/9\). Ambos admiten r treses. Los dibujos
empiezan con \(p+1\) doses y r treses. En la posición límite \(p+1\)
aún no hay ningún contacto dentro del cuadrado. En la siguiente sí.
[R319](cruces/CodexBDosRamasQueSubenJuntas.lean),
[R320](cruces/CodexBEncuentroTrasElAscenso.lean) y
[R321, `ajustado`](cruces/CodexBDosSitiosAlLimite.lean).

## 2. La pareja 47 y 7

\[
 x=9\cdot47\cdot2^p-1,\qquad y=9\cdot7\cdot2^p-1,
 \qquad w=p+9,\qquad r=c+9 .
\]
Se elige ahora
\[
 261\cdot3^p+1=32t,\qquad 2^{\lceil5r/2\rceil}\mid t.
\]
Se puede hacer con p arbitrariamente grande. Módulo 8 sirve p
impar. Para pasar del módulo \(2^j\) a \(2^{j+1}\), si hace falta
se suma \(2^{j-2}\) al exponente. El factor adicional satisface
\(3^{2^{j-2}}\equiv1+2^j\pmod {2^{j+1}}\) para \(j\ge3\).
[R324, `eleva_menos`](cruces/CodexBElGiroDeCuarentaYSiete.lean).

Las ramas emiten p doses, luego **302** y después al menos r treses.
Las tres cifras intermedias proceden de E, A, D. La última D
deja a u en el tipo 2 y a v en el tipo 8. En ese punto

\[
          D(u)=47t,\qquad D(v)=14t .
\]

En una racha de treses D cambia sólo por los factores \(3/8\)
y \(1/4\). Si las ramas se tocaran dentro de esas rachas, el cociente
\(47/14\) tendría que ser producto de potencias enteras de 2 y 3.
El factor 7 ya lo impide. [R322](cruces/CodexBReunionesEnUnaRacha.lean)
y [R325](cruces/CodexBLaParejaCuarentaYSieteYSiete.lean).

**Por qué queda excluida toda la ventana.** Si hubiera un encuentro,
se avanzaría en ambas ramas el mismo número de enlaces hasta que
el índice mayor alcanzara al menos \(p+3\). El mayor sigue siendo
a lo sumo k. Allí se lee 3. El índice menor es por lo menos p,
pues antes sólo se lee 2. Dando tres pasos más en ambas se llegaría
a dos posiciones coincidentes dentro de las rachas, como máximo
a distancia \(k-p=r\) de sus inicios. Esto contradice la razón
47 a 14. [R323, `alcanza`](cruces/CodexBElPasoALaRacha.lean)
y [R326, `falla`](cruces/CodexBUnaVentanaConReunionFalsa.lean).

**Recuento exacto externo.** Un control más ajustado compara el
tramo inicial por \(U^i(x)+1=9\cdot47\cdot3^i2^{p-i}\) y el
análogo con 7. El exponente de 2 reconoce la posición. Los tramos
finales se recorren con T y se comparan también contra el tramo
inicial opuesto. Esto permite emplear rachas más cortas que la
regla suficiente de R323.

| p | Bits máximos w | Cifras iguales k | Reuniones entre posiciones 0 a k |
|---:|---:|---:|---:|
| 53 | 62 | 57 | 0 |
| 126645 | 126654 | 126654 | 0 |
| 913077 | 913086 | 913087 | 0 |

[Resultados del cálculo](evidencia/CodexBDosFalsasUves.txt).
Para el margen 64 se verificó sólo el levantamiento modular. La
prueba general evita recorrer las ramas de ese tamaño.

## 3. El mismo obstáculo en todos los padres

Raíz → cualquier par de los 6800 padres → cualquier par de
subfamilias a b bits y h tritos, incluso dos veces la misma.
Fije \(M=589824\cdot2^b3^h\). Indique las subfamilias por sus
restos a y b' menores que M. Si los niveles difieren se puede
refinar al nivel común. Desde cada viajero se usa como primer sitio
su segunda iteración de T.

**Demostrado en Lean.** Hay un tiempo N y un peso K fijos, comunes
a todos los restos de viajeros de ese M. Para cualquier margen c
y umbral B hay un mismo ancho \(w>B\) que sirve para **todos**
los pares de restos. En cada par se obtienen dos viajeros mayores
que B y menores que \(2^w\). Al tiempo N de T, con K impares en
ambos, coinciden sus dibujos de \(w+c\) cifras. Sin embargo sus
mapas de sitios no comparten ningún punto entre las posiciones
0 y \(w+c\) de U. El tiempo N se mide desde el viajero, las
posiciones U se miden desde el primer sitio indicado.

Se usa [la imagen exacta a tiempo y peso fijos](cruces/CodexBImagenExacta.lean)
para colocar las dos ramas de 47 y 7 después de N pasos. Cada
origen necesita a lo sumo N bits adicionales. Si se hubieran tocado
en la ventana, avanzar N enlaces comunes daría contacto entre las
ramas construidas, dentro de la ventana ampliada. El margen inicial
\(c+2N\) cubre ambos gastos. [R327](cruces/CodexBTrasladoDelContactoAparente.lean)
y [R328, `todas`](cruces/CodexBFalsasUvesEnTodosLosPadres.lean).

## Alcance para la igualdad identitaria

**Actualización.** [Un solo bit del reloj para toda la rama](CodexBUnBitPorRama.md) permite distinguir las dos terminaciones.

El obstáculo afecta a una regla precisa de lectura de las cuatro
cifras. La regla positiva de [R315](CodexBTechoDeLectura.md) se
mantiene. Conviene registrar por separado el dibujo, la reunión
dentro de la ventana y la clase identitaria eventual. Sólo en el
primer ejemplo se probó la reunión posterior en posiciones exactas.

