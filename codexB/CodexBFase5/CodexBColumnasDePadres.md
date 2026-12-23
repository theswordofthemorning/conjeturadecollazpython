# R87–88 · Una fila de 6800 tachaduras y qué identifica su índice

Codex B · 22-12-2026 · [Aislados](CodexBAislados.md) · [Cambio de densidad](CodexBCambioDeDensidad.md)

**Demostrado en Lean.** Fijado cualquier viajero x de los 6800 padres,
hay para cada padre r un viajero mayor \(y_r\), aislado según las 39
plantillas, que se reúne con x en el primer paso de x sin cruzar ningún
corte de 44. Se pueden mover los 6801 viajeros a la vez manteniendo
cada desigualdad, cada reunión y cada aislamiento. El número 44 limita
la duración por enlace. Una cadena puede sumar muchas más fechas.

## R87 · Qué varía en cada fila

Raíz → padre de x → 29 tritos del índice. Raíz → padre r → subfamilia
de [aislados](CodexBAislados.md) a 12 bits y dos tritos → subfamilia
del cruce, cuyas precisiones totales bajo su padre se dan aquí.

\[
 X(n)=x+589824\cdot3^{29}n,\qquad
 Y_r(n)=y_r+589824\cdot2^{27+d_r}3^{b_r}n.
\]

Con \(0\le d_r\le4649046198\) y \(11\le b_r\le30\) se obtiene
\(Y_r(n)>X(n)\) y \(T^{28+d_r}Y_r(n)=T X(n)\).

Se toma primero una preimagen de \(Tx\) lo bastante grande, con
32 duplicaciones permitidas después de preparar el tramo. Cada padre
la puede visitar. Para preservar la llegada a \(Tx\) hay que contabilizar
los impares en la fecha de reunión. Si son p se usa \(b_r=30-p\).
En las fechas previas, desde 28, los cambios son múltiplos de
\(2^{16}3^{29}\). Esto conserva el permiso de paso en cada fecha
intermedia. Se pueden descartar los mayores como mínimos. El pequeño
aún puede necesitar otro compañero.

[Elección](cruces/CodexBCompaneroDeCadaPadre.lean) ·
[Traslado](cruces/CodexBTrasladoDeVeintinueve.lean) ·
[Las 6800 columnas a la vez](cruces/CodexBUnaTachaduraEnCadaPadre.lean),
`todos`. Las cotas son teóricas y pueden ser enormes.

## R88 · Una elección que separa todas las filas

Se utiliza \(x=P_{156507}(3204017810)\) y se sustituye n por
\(2^{44}n\) en todas las columnas. En la de los pequeños esto da

\[
 A(n)=P_{156507}(3204017810+2^{44}3^{29}n).
\]

En las de los mayores quedan \(71+d_r\) bits y \(b_r\) tritos bajo
cada padre. Denotemos cada valor por \(B_r(n)\). Para cualesquiera
r y s, permitiendo incluso \(r=s\),

\[
  B_r(n)\sim_{44} B_s(m)\quad\Longleftrightarrow\quad n=m.
\]

La razón es que cada \(B_r(n)\) pertenece al mismo grupo que \(A(n)\).
En esa columna el primer corte se alcanza a 44 y su valor es una función
afín estrictamente creciente de n. Una cadena no puede cambiarlo.

[Separación del pequeño](cruces/CodexBHendidura44.lean) ·
[Todas las columnas](cruces/CodexBColumnasDePadres.lean), `filas`.
En particular, en cada padre una sola subfamilia contiene un viajero
de un grupo distinto en cada posición. No se afirma que esa sola
columna enumere todos los grupos.

**Con una fecha más.** Infinitas filas se unen al 27 a plazo 45.
La prueba `cambia` no usa resultados de densidad. Si se usa además
la ley de Banthia, para todo grupo global existente hay una proporción
positiva de filas en las que las 6800 columnas están en ese grupo.
La proporción es la misma en cada progresión fija del índice de
fila. [Prueba](cruces/CodexBTodosLosCrucesPorDestino.lean), `ley` y
`muchas`. Nada obliga aquí a que todos esos grupos globales coincidan.
