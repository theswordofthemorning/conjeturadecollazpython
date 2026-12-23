# El 27 conserva su vuelta aunque pierda entradas

[Inicio](README.md) · [Poda general](CodexBPoda.md) · [Relojes](CodexBCentro.md) · [Reglas L y L*](CodexBLimite.md)

## Una comparación que separa tres observaciones

El padre 27 está formado por los enteros \(27+589824s\).
Bajamos 43 bits y 15 tritos en él y tomamos
\[
 X_t=27+2^{59}3^{17}t,\qquad P_t=4616+2^{14}3^{50}t
 \quad(t\ge0).
\]
Aquí \(P_t=T^{45}X_t\). El atajo T divide por dos al par y lleva al
impar a \((3x+1)/2\). Se sigue iterando incluso después del 1.

| Observable | Centro 27 | Toda copia con \(t>0\) | Subfamilia más fina para cada \(C\ge171\) |
|---|---:|---:|---:|
| Entradas a la cima, incluida ella | 1171 | 1130 | 1130 |
| Periodo desde el nombre inicial bajo L y bajo \(L_*\) | 10 | 10 | 10 |
| Altura de retiro del nombre inicial | 4616 | \(P_t\) | \(P_t\) |
| Primera visita bajo techo \(P_t\le b\le171X_t\) | 59 | 59 | 59 |
| Primera visita bajo techo \(P_t\le b\le C X_t\) | 59 | Sin afirmación adicional | 59 |
| Primera visita libre y primera derrota por precio | 59 y 59 | Sin afirmación uniforme aquí | 1 y 1 |

**Demostrado en Lean.** El centro tiene fecha libre 59 por
[Controles, `primer27`](lean/CodexBControles.lean) y precio 59 por
[Precio27](lean/CodexBPrecio27.lean). El resto se justifica a
continuación. El periodo es el de los nombres según L y \(L_*\).
No es un ciclo del atajo T.

## La vuelta completa

Cada par de exponentes (j,k) representa un incremento \(2^j3^kt\).
La cima en cada fila es la primera par después de la racha de impares
del nombre de la izquierda. La flecha va al nombre de la fila siguiente
y la última vuelve al primero.

| Nombre | (j,k) | Cima | (j,k) |
|---:|---:|---:|---:|
|27|(59,17)|62|(57,19)|
|31|(56,19)|242|(51,24)|
|91|(48,25)|206|(46,27)|
|103|(45,27)|350|(42,30)|
|175|(41,30)|890|(37,34)|
|111|(34,34)|566|(30,38)|
|283|(29,38)|638|(27,40)|
|319|(26,40)|3644|(20,46)|
|159|(25,40)|1214|(20,45)|
|607|(19,45)|4616|(14,50)|

Las [reglas de rectas](lean/CodexBRectas.lean) comprueban la paridad
y los dos coeficientes de cada paso. Un
[certificado inverso](lean/CodexBInversasRectas.lean) cubre de una vez
todos los posibles visitantes bajo el techo indicado. Para cada flecha
interior se verifica quién llega por cada lado y qué nombre se retira
al juntar las dos ramas. La última se obtiene con el retiro en
\(P_t\). [Arista](lean/CodexBAristaRecta.lean),
[diez pasos](lean/CodexBPasos27.lean) y
[periodo mínimo en ambas reglas](lean/CodexBVuelta27.lean).

## Las 41 pérdidas

Los tamaños de los árboles son cardinales de conjuntos de entradas.
Se cuenta cada origen una sola vez, incluida la propia cima a fecha
cero. La proyección que olvida la fecha es inyectiva porque se exige
que la altura no se haya alcanzado antes.
[FechasInversas](lean/CodexBFechasInversas.lean),
[ContarRectas](lean/CodexBContarRectas.lean) y
[Cuenta27](lean/CodexBCuenta27.lean) demuestran 1171 y 1130.
El recuento uniforme para t positivo usa \(t=1+u\), con \(u\ge0\).

El árbol viejo tiene peso máximo 49, alcanzado por 2713 a fecha 77.
Con K=50 y parámetro \(2^{14}t\), el [umbral de poda](CodexBPoda.md)
se supera desde la primera copia. Solo sobreviven las entradas con
récord final de pendiente. [Demostración en Lean](lean/CodexBPoda27.lean).

**Recuento exacto independiente.** Hay 24 cortes al alejarse de la
cima por el árbol inverso. Ocho tienen (longitud,peso) = (46,29),
catorce tienen (65,41) y dos tienen (73,46). Se pierden otras 17
entradas porque su recorrido incluye uno de esos cortes.
Por ejemplo, se corta 4544 y todos los que pasan por él. Los 41
orígenes con sus palabras se pueden consultar en
[Copias.csv](evidencia/CodexBCopias.csv), y los exponentes de los diez
nombres en [Vuelta27.csv](evidencia/CodexBVuelta27.csv). El
[control](control/CodexBCopias.py) recorre el árbol hacia atrás, revisa
los 4616 posibles orígenes por avance directo y vuelve a generar las dos
tablas con y sin `--vuelta`.

## El coste de llegar antes lo paga el visitante

Para toda la subfamilia inicial,
\[
 T^{58} X_t =46+2\cdot3^{54}t,\qquad
 T^{59} X_t =23+3^{54}t<X_t .
\]
La primera ecuación es el punto útil. Cualquier visitante menor que
llegue hasta la fecha 58 puede seguir por la ruta del origen hasta
ese sitio. El [árbol inverso bajo 171 veces el origen](lean/CodexBBarrera27.lean)
excluye tal llegada desde un positivo menor. A fecha 59 el nuevo sitio
puede visitarse a sí mismo a fecha cero. De ahí el
[retiro y la fecha exacta](lean/CodexBRetiro27.lean).

Fije ahora un entero \(C\ge171\) y elija \(K\ge60C\).
[Techo27](lean/CodexBTecho27.lean) amplía la exclusión a \(CX\) para
\(X=27+2^{59}3^K u,\ u\ge1\). La inversión de una visita a 58 daría
una mejora por precio en el 27. Para excluirla se usa
\(2^{58}46<30\cdot3^{37}\), que deja menos de 30 orígenes y permite
descartar todas sus fechas de llegada.

Por otro lado, [PrimeraDensa](lean/CodexBPrimeraDensa.lean)
encuentra en toda progresión mixta admisible una subfamilia con
los dos primeros relojes libres en la fecha mínima posible. Para el
27 hay \(v>0\) e \(i\le12(K+1)+4\) comunes a todos los enteros
\[
 X=27+2^{59}3^K\bigl(v+3^{8K+12}j\bigr),\qquad j\ge0.
\]
Estamos a 43 bits y \(K+8K+12-2\) tritos por debajo del padre 27.
Siempre hay un entero positivo menor que X que llega en i pasos al
primer sitio después de X. **Todo** visitante menor que llegue a una
fecha de X anterior a 59 debe pasar por encima de \(CX\). La ruta
de X hasta 59 se mantiene bajo \(P_t\le171X\). En la subfamilia hay
infinitos miembros de cada clase de reunión de T.
[Separacion27, `ejemplo`, `altura` y `cualquier_clase`](lean/CodexBSeparacion27.lean).

Se escoge la subfamilia después de C. No se afirma que un mismo
visitante supere todas las cotas. Este ejemplo separa el reloj libre
del reloj bajo techo aun cuando coinciden el reloj libre y el de
precio. No decide si estos últimos coinciden para todo entero mayor
que uno.

