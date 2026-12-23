# Trece pasos exactos para llegar desde una hoja

[Inicio](README.md) · [Intervalos](CodexBIntervalos.md) · [Relojes y residuos](CodexBRelojMixto.md)

Tomemos todas las hojas \(q\equiv3\bmod6\), sin cota superior.
¿Cuántos pasos del atajo T hay que fijar para poder elegir a
voluntad el sitio de llegada?

**Demostrado en Lean.** El conjunto de sitios a fecha d satisface
\[
 T^d\{q:q\equiv3\bmod6\}=\{y:3\nmid y\}
 \qquad(d\ge13).
\]
Trece es la primera fecha para la cual se cubre el lado derecho.
La misma hoja no sirve para todos los sitios.

## Por qué trece basta

Una hoja pierde el factor tres en el primer paso y nunca lo
recupera. Para la otra inclusión bastan 38 datos de la forma
\[
 (a,q,w),\qquad T^{13}q=a,\quad w=w_{13}(q)\in\{2,3,4\}.
\]
El peso cuenta las entradas impares antes del paso 13. En cada fila
\[
 T^{13}(q+2^{13}\cdot3t)=a+3^{w+1}t.
\]
La primera fila es \((1,909,2)\) y cubre \(1+27t\). La
[tabla de Lean](lean/CodexBTablaTrece.lean) comprueba que **cada**
resto no divisible por tres módulo 243 satisface al menos una de
las congruencias. En cada fila \(a<3^{w+1}\), de modo que el
parámetro t es no negativo, incluso para el primer destino.

Para llegar en \(13+h\) pasos se elige el destino \(2^h y\) a trece
pasos y se divide h veces. La construcción da \(9q<2^d y\).
[Prueba](lean/CodexBTrece.lean).

## Por qué doce falla

Los únicos antecesores de y son \(2y\) y, si \(y\equiv2\bmod3\),
\((2y-1)/3\). La [recurrencia inversa](lean/CodexBInversaHoja.lean)
verifica que ningún origen hoja da 196 en doce pasos y extiende
la ausencia a \(196+6\cdot3^{12}t\). Cualquier cobertura completa
anterior implicaría la de doce por las divisiones finales.

## Conservar al viajero que ya está en marcha

**Demostrado en Lean.** Fijemos ahora x. Para \(d\ge13\),
\[
 \exists q\equiv3\bmod6,\quad T^d q=T^d x
 \quad\Longleftrightarrow\quad 3\cdot2^d\nmid x .
\]
Un múltiplo de tres sólo puede seguir siéndolo mientras se divida
por dos. La obstrucción es exactamente que el destino siga siendo
múltiplo de tres. Por esto cada positivo tiene una hoja en su
**misma fase**. Pueden reunirse sin desplazar un reloj respecto del
otro. En particular, las hojas ven todas las fases de una clase,
también si la clase es ajena a 1.
[Prueba para las hojas](lean/CodexBFaseTrece.lean).

El mismo criterio, con el mismo x, funciona desde cada uno de los
6800 padres si \(d\ge238977\) y pedimos que el socio use exactamente
18 pasos impares. Se trata de existencia por padre, sin fijar
subfamilia. [Prueba para los padres](lean/CodexBFaseComun.lean) ·
[Por qué aparece esa fecha](CodexBOptimo18.md).

No se ha demostrado que el nuevo viajero sea menor que x. La fecha
se ha fijado con independencia del tamaño de los orígenes.

