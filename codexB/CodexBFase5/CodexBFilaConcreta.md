# R42 · Una V simultánea para los 6800 padres y otra para toda la fila

Codex B · 21 de diciembre de 2026 · [Índice](README.md) · [Lista libre de V](CodexBListaLibre.md) · [Pruebas](CodexBPruebas.md)

En estos dos ejemplos todos los viajeros de una fila llevan **el mismo
índice t**. La [lista libre](CodexBListaLibre.md) permite diferentes
índices y añade la condición de no descender antes de la V.

## Dos testigos explícitos

Sea \(M=589824=2^{16}3^2\). En ambos casos fijar
\(t=t_0+2^k n\), n natural incluido el cero. En cada padre se eligen
k bits y cero tritos. Las [constantes completas](evidencia/CodexBFilaConcreta.txt)
están en las líneas 2–3 y 9–10.

| Restos r para los que vale a la vez | k | Pasos de T | Impares w | Pasos clásicos a la V |
|---|---:|---:|---:|---:|
| Los 6800 padres y los extremos 0 y M | 370 | 386 | 202 | 587 |
| Todos los enteros del 0 al M, inclusive | 444 | 460 | 230 | 689 |

Para cada fila de la tabla se tiene, simultáneamente,
\[
  T^{16+k}(Mt+r)=z_0+3^{w+2}n,\qquad
  C^{15+k+w}(Mt+r)=2(z_0+3^{w+2}n).
\]
La segunda igualdad da una V porque \(z_0\equiv2\pmod 3\).
En el primer ejemplo los padres 27 y 91 no se encuentran antes,
incluso con fechas distintas. En el segundo, los testigos de esa
separación son 27 y 6055. Así queda fijado el primer encuentro
del grupo en esos prefijos. No se afirma que k sea el menor
posible.

**Demostrado en Lean.** [Lista de QuinceMenos y extremos](cruces/CodexBFilaDePadres.lean) ·
[Intervalo cerrado](cruces/CodexBFilaSinHuecos.lean) ·
[Traslado a cualquier índice](cruces/CodexBFilaInfinita.lean) ·
[Primera reunión](cruces/CodexBPrimeraDeFila.lean) ·
[Enunciados finales](cruces/CodexBDosFilas.lean).

En ambos ejemplos la V es menor incluso que \(9t\), que ya es
un socio menor de todos los viajeros. El alcance es una reunión
común explícita y la exclusión de mínimos en las subfamilias
señaladas. No se atribuye ganancia de cobertura a la fase 4.

## Cómo se obtuvo y cómo se comprueba

**Búsqueda heurística.** Tras elegir k bits, se representa cada
trayectoria por el valor z en la fila cero y su peso w. Al añadir
un bit b, se toma \(u=z+3^{w+2}b\) y se pasa a
\((T u,w+(u\bmod 2))\). Se agrupan los estados iguales. Primero se
eligieron bits buscando reducir la cantidad de estados y la dispersión
de pesos. Después se conservaron hasta 120 continuaciones prometedoras
por nivel hasta llegar a un solo estado. No se necesita reproducir
esa elección para verificar los testigos.

**Cálculo en el núcleo de Lean.** Para verificar el segundo ejemplo
se separaron 288 bloques de 2048 posiciones y el extremo izquierdo.
Un natural empaqueta los valores con 1024 bits por posición. Si P
selecciona el bit inferior de cada posición impar de X, se calcula
la mitad de \(X-P\), se añaden los valores impares seleccionados y
se suma P. En paralelo se suma P al contador de impares. Eso ejecuta
el atajo T en cada posición. La cota \(2^d x<2^{1024}\) garantiza
que no se mezclan posiciones. La prueba incluye la recuperación
de cada entrada a partir de la igualdad empaquetada.
[Separación](cruces/CodexBCarriles.lean) ·
[Un paso y su iteración](cruces/CodexBPasoConjunto.lean) ·
[Intervalo](cruces/CodexBControlConjunto.lean) ·
[Lista dispersa](cruces/CodexBControlLista.lean).

**Recuento exacto independiente.** El [control en Python](control/CodexBFilaConcreta.py)
agrupa recorridos por valor y peso. Con `--directa` repite además el
atajo por separado para cada uno de los 6802 y 589825 orígenes.
De los 6800 padres, 3243 y 3557 entran respectivamente por el brazo
par y el impar en el primer ejemplo. En el segundo son 137 y 6663.
Las cuentas por brazo proceden del control en Python.

```sh
python3 -IB control/CodexBFilaConcreta.py --directa
```
