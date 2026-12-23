# Cuándo coinciden las tres vueltas enteras

[Inicio](README.md) · [El camino J](CodexBComponentes.md) · [El intercepto L*](CodexBLimite.md) · [La ley de clase](CodexBLeyClase.md)

Cada impar x de resto 1 o 3 módulo 6 tiene una primera cima par p(x)
y se llama admisible. Bajo un techo b se comparan orígenes positivos
que no exceden b. Las tres reglas toman nombres en las mismas cimas.

| Regla | Qué se retira al llegar a p(x) |
|---|---|
| J | Un mínimo de componente al reunirse con un menor. Si no hay baja se devuelve 0. |
| L | Un mínimo de salida. También se cuenta el cierre de una componente que ya no saldrá. |
| L* | El nombre obtenido al prolongar hasta el centro la función afín de L en copias de precisión suficiente. Se puede calcular en el centro por [dos cimas](CodexBDosCimas.md). |

## Dos afirmaciones con cuantificadores distintos

**Demostrado en Lean.** Para cada centro admisible x y cada longitud
fija h, existe n tal que, para todo \(d>0\) múltiplo de \(6^n\), los
primeros h pasos de las tres reglas desde \(x+d\) coinciden en los
enteros mismos. Se exige \(d>0\). En particular, para cada i el
intercepto de la ley local de \(J^i\) es \(L_*^i(x)\).

Cuando x es periódico para L*, se puede elegir n de una vez para
todas las longitudes. Las copias tienen la misma vuelta bajo las tres
reglas. Se usa la transferencia del periodo de L* y la coincidencia
de los primeros pasos hasta llegar a la longitud del periodo.
Véase [TresReglas](lean/CodexBTresReglas.lean).

El dato propio de J está en [AislamientoJ](lean/CodexBAislamientoJ.lean).
Si \(J(x)\ne L(x)\), todos los sitios de T desde x cumplen
\[
                L(x)\le T^i x\le p(x).
\]
En copias profundas tanto L como la cima tienen expresiones afines de
pendiente positiva. Para un centro que repite se puede fijar una fecha
cuya pendiente de T sea tan pequeña que rompa el borde inferior en
las copias. Si el centro escapa, se puede superar el superior. En
ambos casos la diferencia entre J y L acaba siendo imposible en todas
las copias suficientemente precisas.

## Cuántos centros pueden quedar fuera

Sea \(D_N\) el número de admisibles \(x<N\) para los cuales L no vuelve
o las tres secuencias infinitas de nombres no son idénticas.
Para cada \(k\ge1\) y \(N\ge2^{16225 k}\),
\[
                         2^kD_N\le29770\,N.
\]
Es una **cota para los centros mismos**, simultánea para todos los pasos.
Todo [modelo de copia](CodexBCopias.md) proporciona la coincidencia
completa. La caída final del modelo rompe la posible retención de J.
La afinidad de las vueltas identifica L con L* en el propio modelo.
Entonces se aplica el recuento global de centros sin modelo.
[Demostración en Lean](lean/CodexBDensidadTriple.lean).

Si una pregunta se formula sobre tres formas de vuelta, se obtiene la
misma frecuencia límite al plantearla sobre tres copias de la forma de L.
Una forma conserva el orden, los empates y los restos módulo seis entre
todos los nombres y primeras cimas, a todas las fechas. Se pueden
medir periodos exactos o pertenencia del periodo a cualquier conjunto
fijo. La ley vale en cada progresión de paso positivo. El límite puede
depender de la progresión. Se cuenta el evento «admisible y cumple la
condición» entre todos los términos, incluidos los no admisibles en
el denominador.

La ley continúa valiendo al seleccionar un conjunto de densidad positiva
común en todas las progresiones, tomando ahora como denominador los
términos seleccionados. [LeyTriple](lean/CodexBLeyTriple.lean) prueba
también la generalización a toda pregunta que, en la diagonal, se
conserve al copiar una vuelta.

La cota permite que haya excepciones concretas. Por ejemplo, al pasar
por la cima 2, J termina el camino de 1 y L retira el 1. En el problema
de Omar hace falta controlar una posible excepción fija durante todas
las alturas. [La salida común](CodexBSalidaComun.md) mantiene al mismo
viajero y mueve el techo.

