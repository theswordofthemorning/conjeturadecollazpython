# R40 · La última V de una progresión

Codex B · 21 de diciembre de 2026 · [Pizarra](CodexBPizarra.md) · [El árbol inverso](CodexBArbolLevantado.md) · [Inicio](README.md)

Una progresión de V es \(v+Bn\) con \(B>0\), \(v\equiv4\pmod6\)
y \(6\mid B\). Se conserva el mismo índice n en la salida y en el
destino. Usamos C para la aplicación clásica y T para el atajo.
Una visita **dirigida** empieza en la primera progresión y llega
exactamente a la segunda.

## Criterio

Tomar \(X(n)=x+2^d a n\), con a impar positivo. Su forma reducida
es \(z+An\) con \(z=T^d x\), \(A=3^{w_d(x)}a\).
Definir \(\lambda=1\) si \(z\equiv2\pmod3\) y \(\lambda=2\)
si \(z\equiv1\pmod3\).

**Demostrado en Lean.** Existe una progresión de V alcanzada con
un plazo fijo para índices arbitrariamente grandes si y sólo si

\[
  z\not\equiv0\pmod3,\qquad 3\mid A,\qquad d\ge\lambda .
\]

De existir, la última de todas es única y es
\[
  2^\lambda(z+An),\qquad \text{a fecha }d+w_d(x)-\lambda
  \text{ del reloj C}.
\]
Esta fecha sirve para **todos** los índices. Más aún, para cada
progresión de V alcanzada en índices arbitrariamente grandes con
plazo común, hay exactamente una fecha fija válida para todo n.
Si dos progresiones de V se visitan en ambas direcciones en ese
sentido, son la misma progresión.

[Destino par y fecha](cruces/CodexBDireccionPar.lean) ·
[Identificación de la V](cruces/CodexBUveDeForma.lean) ·
[Existencia](cruces/CodexBUltimaUve.lean) ·
[Unicidad y comparación](cruces/CodexBUveUnica.lean).

## Qué se tacha

En la progresión \(4+8n\) el atajo queda en \(2+3n\) tras tres
divisiones y un paso impar contabilizado en esas divisiones. La
progresión \(5+8n\) da la misma salida. En ambas el último vértice
común de tipo V es \(4+6n\), tras tres pasos de C. Sigue la división
final común. La V y la forma reducida distinguen dos preguntas útiles.

Entre progresiones que ya son de tipo V, se puede comparar **sólo su
última V**. Dos progresiones de V se reúnen con un plazo común si y
sólo si sus últimas V coinciden. Esto identifica todo su futuro desde
ese sitio para cada n. Las fechas de salida pueden ser distintas. No
se supone que la última V sea el primer punto común.

El [lector](control/CodexBReducirV.py) devuelve la forma, el primer
punto afín común dentro de los prefijos y la última V afín común si
la hay. Si las formas son diferentes, no existe un plazo uniforme
para todas las filas. Eso deja abierta la reunión en una fila concreta.

```sh
python3 -IB control/CodexBReducirV.py --recta 4 8 --recta 5 8
python3 -IB control/CodexBReducirV.py --recta 196 512 --recta 205 512 --recta 7 18 --rango
```

Los dos números que siguen a `--recta` son el término inicial y el paso.
[Ejemplos con rangos](evidencia/CodexBReducirV.txt).
