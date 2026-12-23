# Todos vuelven y cada vez faltan más

[Inicio](README.md) · [El origen fijo](CodexBPerdidasV.md) · [Dos listas](CodexBDoble.md)

Escribimos \(T(P)\) aquí como el sucesor del entero P. Sus dos árboles
se denotan \(\mathcal T(P)\) y \(\mathcal R(P)\). El primero contiene
a quienes alcanzan P antes de haberlo igualado o superado y a P mismo.
El segundo conserva a quienes logran en P un récord estricto del precio
\(3^{w_i}/2^i\), junto a P. Las dos listas usan **nombres originales**.
En una copia esos nombres se transforman en otros enteros.

## Inclusiones exactas

**Demostrado en Lean.** Si P es récord físico de x y \(Q>P\) es
récord de precio posterior del mismo x, entonces
\[
 \mathcal T(P)\subseteq\mathcal T(Q),\qquad
 \mathcal R(P)\subseteq\mathcal R(Q).
\]
La segunda inclusión se debe a que el nuevo récord desde x sigue
siendo récord al empezar en P. Al concatenar dos llegadas récord de
precio, la llegada final también tiene ese carácter.

Si además \(Q>2^{620}P\), entonces
\[
                  \mathcal T(P)\subseteq\mathcal R(Q).
\]
Para cada sitio previo hasta P, el factor que mide todos sus +1 en la
primera llegada a Q está [acotado por \(2^{620}\)](lean/CodexBAlturaPrecio.lean).
Por tanto el precio de ese sufijo supera uno. Para los sufijos posteriores
a P lo garantiza el récord desde x.
[Concatenación y recuperación en bloque](lean/CodexBRecuperaV.lean).

## La identidad sí se puede seguir

**Demostrado en Lean bajo el supuesto de fuga de x** en
[CapasV](lean/CodexBCapasV.lean). Hay récords de precio de x a
alturas arbitrarias. Al recorrerlos, los árboles podados crecen por
inclusión y su unión es **toda la clase de reunión de x**. Para cada
\(y>0\) vale
\[
 y\sim x\quad\Longleftrightarrow\quad
 \exists B_y\ \forall P\ge B_y\ \text{récord de precio de }x,\quad
 y\in\mathcal R(P).
\]
Si los dos se reúnen, se elige una altura que supere los dos caminos
hasta la cita. A partir de ahí basta una recuperación en bloque. Para
la vuelta, una sola llegada común basta y la fuga asegura que la
condición en P no quede vacía.

A la vez, \(\#(\mathcal T(P)\setminus\mathcal R(P))\) tiende a infinito
por [la cota de pérdidas](CodexBPerdidasV.md). Entre P y cualquier
récord de precio Q que supere el factor anterior, **todos los ausentes
en Q son nuevos respecto de \(\mathcal T(P)\)**. Un ejemplo finito del
cambio es 257. Se pierde al copiar 395 y se conserva al copiar 593.
[Recuento por dos métodos](evidencia/CodexBOrdenV.csv).

Esto contesta una versión de la pregunta de los nueves. Un número
creciente de excepciones admite que cada excepción individual caduque.
Aquí se ha demostrado para la poda en los récords de una fuga hipotética.
La cobertura de fase 4 mide una propiedad distinta.

