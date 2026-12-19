# Una fila que detectaría una clase ajena

[Ley del mínimo](LEY.md) · [Bloques](BLOQUES.md) · [Uves libres](LIBRES.md)

La fila de [Victus 2](../victus2_20261218/lean/Criterio.lean) usa
\(q=24t+19,\ t\ge0\), y los dos orígenes \(x=4q-2,\ y=4q-1\).
Para la marca F del padre \(a+wt,\ a>1\) se sabe que

\[
 \text{retiro del padre}\quad\Longleftrightarrow\quad
 \sum_{\substack{q\equiv19\pmod{24}\\F(x)\ne F(y)}} 1/q<\infty.
\]

La marca identifica las clases cuyo mínimo pertenece al padre. Si hay
algún mínimo allí, las discrepancias tienen peso infinito, aunque su
frecuencia pueda tender a cero. Para el enunciado universal se considera
el desacuerdo de **componentes** de x e y, con los dos relojes libres.

## Qué se puede exigir a la vez en esta fila

La razón común de las restricciones siguientes es la aditividad de las
sumas de términos positivos. Excluir un conjunto con suma de \(1/q\)
finita conserva ambas direcciones de la equivalencia. Los parámetros
de cada prueba se fijan antes de sumar.

| Prueba | Restricción adicional |
|---|---|
| [FilaRapida](lean/FilaRapida.lean) | Ambos orígenes alcanzan el umbral móvil propio en el tiempo fijado abajo. |
| [FilaBanda](lean/FilaBanda.lean) | A los \(\ell x=\lfloor\log_2 x\rfloor\) pasos de T el desnivel supera B y la razón de alturas supera \(3^B\). |
| [FilaTerna](lean/FilaTerna.lean) | A \(\lfloor\ell x/m\rfloor,\ m>0\), se exigen las dos desigualdades y la clasificación por [familias](TERNAS.md) en cualquier lista afín fija ampliada con los dos vecinos. |
| [FilaLibre](lean/FilaLibre.lean) | Se conserva el desacuerdo con cualquier par de fechas tempranas en T o en C, con los límites de [dos relojes](LIBRES.md). |
| [CierreSalon](lean/CierreSalon.lean) | En las pruebas de divergencia de las parejas rápidas y de la visita al piloto se añade el control de [imitaciones y ventanas](SALON_LARGO.md). |

Los controles de ventana tienen excepciones sumables en x. Su traslado
a \(q\) usa la inyectividad y \(4q-2\le4q\). En una lista finita se
cobra la unión de las excepciones. El resultado de la última fila para
el retiro está escrito en Lean con la [costura del bloque](BLOQUES.md).

## El primer umbral móvil

T divide por dos en pares e incorpora la división después de \(3z+1\)
en impares. Una entrada \(z>0\) es rápida si
\(T^j z<(\ell z)^{42}\) para algún \(0\le j\le512\ell z\).
La suma de \(1/z\) sobre las lentas es finita.

- En un conjunto de orígenes con fecha y peso fijos, el receptor s
  satisface \(gz\le s\le gz+47,\ 0<g\le1\). Para \(s\ge2350\)
  la suma de \(1/z\) se acota por \(49/s\), usando el intervalo
  completo de posibles orígenes.
- En \(z<2^H,\ H>0\), si se permanece sobre \(2^b\) durante los
  \(256H\) primeros pasos, \(b\ge312\), el corte `Power.chosen_cut`
  de Banthia permite elegir un receptor \(\ge2^b\). Hay como máximo
  \((256H)^2\) opciones de fecha y peso. La barrera de paridades
  con pendiente \(27/43\) cobra sobre los receptores
  \(\rho^b/(1-\rho)\) con \(\rho=387/400\).
- Elegir \(H=2^{n+1}, b=42n\) para \(2^n\le\ell z<2^{n+1}\)
  con \(n\ge8\). La razón \(4\rho^{42}<1\) permite sumar.

[Fibras](lean/Fibras.lean), [CorteMovil](lean/CorteMovil.lean) y
[Rapidos](lean/Rapidos.lean). El control posterior de
[Ritmo](RITMO.md) añade el perfil y llega bajo \((\ell z)^{30}\).

## El límite del diagnóstico

[SeparaFila](lean/SeparaFila.lean) da peso infinito a las parejas
rápidas y distantes aun sin pedir desacuerdo de marca. El ejemplo
de `Pasa a` de [FilaLibre](lean/FilaLibre.lean) exige un desacuerdo
real de visita, pero esa marca puede cambiar al dejar a.
En cambio la clase de reunión sigue siendo la misma después de cada
paso. Para cerrar un padre hay que controlar la serie que incluye
esta última condición.
