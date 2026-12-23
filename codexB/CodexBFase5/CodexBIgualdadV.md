# Una igualdad entre dos formas de mirar las V

[Inicio](README.md) · [Reglas](CodexBCancelarV.md) · [Paso al límite](CodexBMedidaV.md) · [9, 69 y 75](CodexBTresHojas.md)

**Resultado.** La primera lista ve un destino por reloj. La segunda
vigila todas las intersecciones. Igualar sus pesos en el límite
equivale a Collatz. El punto abierto es probar la igualdad.

## Misma entrada y mismo plazo

En el nivel n se toman todos los impares \(q\equiv3\bmod6\) con
\(q<32^n\). Les llamamos hojas. Se elimina a los que ya llegaron al
ciclo de 1, lo que se comprueba con \(T^{5n}q\le2\). Cada hoja pesa
\(w(q)=3/(3q+1)\). El reloj cuenta pasos de T.

* \(A_n\) es la mayor suma con destinos distintos en el paso \(5n\).
  Basta conservar el menor q para cada destino.
* \(B_n\) es la mayor suma con caminos simples y disjuntos, incluidas
  las fechas 0 y \(5n\). Por [cancelación](CodexBCancelarV.md) esto
  equivale a evitar las dos entradas de una V.

Ambos límites A, B existen por [la reserva](CodexBMedidaV.md).
Escribimos \(\Delta_n=A_n-B_n\). En Lean se llaman `corta` al
límite A, `larga` al límite B y `diferencia` a \(\Delta_n\).
Corta y larga describen la comprobación, con el mismo plazo en ambas.

## Qué exige una carretera ajena

**Demostrado en Lean.** Una hoja nunca puede volver a ser múltiplo de
tres después de su primer paso. Toda clase de reunión libre contiene
una hoja. Basta llegar a un impar a y sustituirlo cero, una o dos
veces por \(4a+1\). Conserva la clase, porque
\(T(4a+1)=4T(a)\).

| Supuesto sobre una clase ajena a 1 | Qué deja fijo en A | Qué deja fijo en B |
|---|---|---|
| Ciclo ajeno | Alguna hoja, ya que sus iterados nunca tocan 1 ni 2 | Ninguna, toda hoja repite un sitio |
| Fuga | Infinitas hojas de fases distintas | Admite una hoja y a lo sumo una por clase |

Así \(A=0\) equivale a Collatz y \(B=0\) equivale a que toda
trayectoria repite. Una clase de fuga contribuye a B con el peso de
su **menor hoja**, que puede diferir del mínimo de la clase. Esta
última descripción sale por tomar una sola hoja de cada clase entre
finitas clases y luego el supremo. Véanse [HojaV](lean/CodexBHojaV.lean),
[ReglasHojas](lean/CodexBReglasHojas.lean) e [IgualdadV](lean/CodexBIgualdadV.lean).

## La separación es cuantitativa

A partir de cada hoja q se construyen
\[
 q_0=q,\qquad q_{j+1}=64q_j+21,\qquad
 T^{6j+1}q_j=Tq,\qquad w(q_j)=64^{-j}w(q).
\]
Son hojas de la misma clase. En una fuga sus destinos a igual
fecha no pueden coincidir. Al avanzar suficientemente, una igualdad
daría una repetición del camino de q. En varias clases de fuga se
aplica la construcción a la vez a un origen de cada clase.

Para toda lista fija admisible en B se obtienen así listas admisibles
en A con peso multiplicado por las sumas geométricas parciales.
Al pasar al límite y tomar supremos,
\[
 A\ge\frac{64}{63} B,\qquad A-B\ge A/64 .
\]
En consecuencia
\[
 \boxed{\ \text{Collatz}\iff A=B\iff\lim_n\Delta_n=0\ } .
\]
Esto no da que \(A_n/B_n\) tienda a uno. Compara la **diferencia**
entre sumas. Tampoco obliga a que la diferencia disminuya en cada
nivel.

Pruebas [ComparaHojas](lean/CodexBComparaHojas.lean) e
[IgualdadV](lean/CodexBIgualdadV.lean).

## Lo que se puede decir sin esperar al límite

**Demostrado en Lean.** En una lista S que pasa la regla de B a
plazo \(d=5n\), todos los sitios \((q,i)\) con \(0\le i\le d\)
son distintos al leer los valores \(T^i q\). Cada copia que cabe
en el corte y satisface \(6j<d\) tiene por destino
\(T^{d-6j}q\). Así
\[
 A_n\ge
 \sum_{q\in S}\ \sum_{\substack{6j<5n\\q_j<32^n}}64^{-j}w(q).
\]
Para un óptimo de \(B_{n+2}\) caben todos los originales y la
primera copia de cada origen menor que \(32^n\).
Los demás pesan a lo sumo \(R_n-R_{n+2}\). Por tanto
\[
 B_{n+2}+R_{n+2}\le64\Delta_{n+2}+R_n,\qquad
 A\le65\Delta_{n+2}+R_n.
\]

Si existiera un contraejemplo \(x\le M\), se llega por divisiones a
un impar \(a\le M\). La hoja de su clase obtenida al principio
satisface \(q\le16M+5\). Su peso fuerza
\[
 \frac{3}{48M+16}\le A,\qquad
 \frac{3}{64(48M+16)}\le\lim_n\Delta_n.
\]
Por ello basta **un** nivel con
\(65\Delta_{n+2}+R_n<3/(48M+16)\)
para descartar contraejemplos hasta M. La reserva
\(R_n=(1856/3)(29/32)^n\) es demasiado grande para inferir
ese descarte a partir de los ejemplos pequeños.

Pruebas [CopiasReloj](lean/CodexBCopiasReloj.lean),
[BrechaFinita](lean/CodexBBrechaFinita.lean) y
[DetectaHoja](lean/CodexBDetectaHoja.lean).

## Un control contra la extrapolación

**Recuento exacto.** Con orígenes menores que 1024 hay 166 hojas
activas a diez pasos. La selección del reloj tiene 131 y una
selección óptima disjunta tiene 58. La diferencia cae en
\([0.349381396805,0.349381396806)\). Sin cambiar los orígenes,
en el paso 98 se vacían ambas listas. Al abrir además la capa
siguiente, el valor a 15 pasos con orígenes menores que 32768
pertenece a \([0.522684895970,0.522684895971)\).
Ninguno de estos datos establece el comportamiento asintótico.

[Tabla por niveles y por plazos](evidencia/CodexBIgualdadV.csv) ·
[Certificado para 1024 y 10](evidencia/CodexBRepartoV.csv) ·
[Programa racional](control/CodexBIgualdadV.py).
Las columnas que comienzan con `piso_1e12` son la parte entera
de \(10^{12}\) veces el racional exacto, calculadas por separado.
