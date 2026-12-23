# Dos centros con la misma información y respuestas opuestas

Codex B · 21 de diciembre de 2026 · [Mapa](CodexBRelaciones.md) · [Inicio](README.md)

**¿Qué datos de una parte de la copa bastarían para decidir el destino
de su V?** Se permite conocer la clase de reunión completa de todos
los enteros alrededor de n. Además se pueden leer tantos bits y tritos
bajos de n como se fijen de antemano. Si con esa información se
acertara siempre el destino de \(V_n\), se seguiría Collatz.

Lo mismo vale admitiendo errores de suma armónica finita. La prueba
da dos centros concretos en el sentido de existencia matemática bajo
la hipótesis de que haya al menos dos clases. No se ha encontrado un
contraejemplo.

## Qué se le concede a la regla

Fijamos \(m>0\), un radio \(R\ge0\) y un módulo \(M>0\). La regla
recibe el resto de n módulo M y la lista ordenada de las clases de
\(n-R,\ldots,n+R\), para \(n>R\). Puede conocer el mínimo real de
cada clase. Debe responder si \(V_n=6n+4\) se reúne con m.

La única restricción es que, si el resto coincide y las clases
correspondientes coinciden posición por posición, dé la misma respuesta.
Esto deja fuera las reglas que usan el valor íntegro de n, una precisión
que crece con n o datos adicionales del recorrido. No se concluye nada
sobre la eficacia de esas reglas.

## Dos registros indistinguibles

**Demostrado en Lean.** Si hay alguien ajeno a la clase de m,
para cada umbral B y cada lista de exclusión Q con
\(\sum_{x\in Q}1/(x+1)<\infty\) existen \(B\le n<z\), ambos fuera
de Q, con estas propiedades.

| Información | Centro n | Centro z |
|---|---|---|
| Resto módulo M | r | el mismo r |
| Identidad de los \(2R+1\) viajeros de la franja | todos en la clase de m | todos en la clase de m |
| ¿Se reúne con m la V del centro? | **No** | **Sí** |

Primero se toma [un centro que falla](CodexBInterior.md). Ahora ya
está fijado su resto r. En **ese mismo resto** se encuentran tantos
centros compatibles como para escapar de Q. La construcción de los
compatibles usa filas de módulo \(2M\). Alrededor de \(z=Mt+r\)
se pide que las filas cubran \(2(z+i)\) para \(-R\le i\le R\) y
también \(2z+1\). Por el paso par quedan cubiertos los vecinos.
Por el paso impar queda cubierta \(V_z\).

[Compatibles en cada resto, `mismo`](cruces/CodexBMismoResto.lean)
· [Dos centros, `choque`](cruces/CodexBLecturaLocal.lean)
· [Equivalencia, `criterio`](cruces/CodexBLecturaLocal.lean).

Para \(M=2^k3^h\) se fijan los bits y tritos indicados. Se obtiene
incluso el mismo prefijo de k paridades del atajo en las dos V,
por la identidad de levantamiento. No se ha dicho que el centro que
falla pueda escogerse en cualquier resto. Lo que se elige libremente
es la precisión. Los centros dependen de ella.

## Qué aporta a los nueves

Una regla finita de este tipo capaz de acertar en todos los centros
salvo un conjunto armónicamente pequeño sería un argumento decisivo.
La regla constante afirmativa sirve si Collatz es verdadera. El trabajo
matemático pendiente es justificar aciertos con ese control del error.
La cobertura porcentual de descensos en una resolución fija no mide
esos errores de clase. Esta distinción es la razón para llevar los
dos seguimientos por separado.
