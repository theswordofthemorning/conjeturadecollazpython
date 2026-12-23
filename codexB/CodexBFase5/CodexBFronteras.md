# En qué parejas consecutivas tendría que aparecer otra clase

Codex B · 21 de diciembre · [Inicio](README.md) · [Relaciones](CodexBRelaciones.md)

Imaginemos que m es el menor contraejemplo. Pintamos los números que
comparten camino con m. Dejamos los demás sin pintar. Siempre seguimos
**a ese mismo m**, tanto si acaba en un ciclo como si escapa.

**Demostrado en Lean.** En cada fila de la tabla por separado tendría
que haber infinitas parejas con uno pintado y el otro sin pintar.

| Primer número | Segundo número | Lista que se acorta en la prueba |
|---|---|---|
| \(3n\) | \(3n+1\) | La de todos los enteros |
| \(3n+1\) | \(3n+2\) | La de los restos 1 módulo 3 |
| \(3n+2\) | \(3n+3\) | La de los múltiplos de 3 |

En la fila del medio se pueden multiplicar **ambos** números por
un mismo entero positivo elegido de antemano. La conclusión se mantiene.
Los dos viajeros de una pareja con colores distintos jamás se encuentran.

Esto localiza las fronteras que exigiría una segunda clase. Sigue
abierto si existe. Para un ensayo de la misma lógica se puede escoger
una clase fija cualquiera m y suponer que existe un y de otra clase.

## Enunciado y alcance

En positivos C divide al par y manda al impar x a \(3x+1\).
T incorpora la división que sigue al paso impar. Las clases de
encuentro con dos fechas libres son las mismas. Si \(f(x)\) indica
que x se reúne con m, entonces \(f(2n)=f(n)\) y
\(f(3n+2)=f(2n+1)\). Prolongamos hasta cero con \(f(0)=0\).

Para cada \(r=0,1,2\) vale bajo esa hipótesis
\[
 \sum_{n\ge0}\frac{|f(3n+r)-f(3n+r+1)|}{n+1}=\infty .
\]
En la fila central se admite \(f(u(3n+1)),f(u(3n+2))\) para todo
\(u>0\) fijo. El índice 0 puede omitirse. Cada serie exige más que
infinitos cambios. No se deduce que haya densidad positiva de cambios
ni que el otro color sea una clase determinada.

[Teoremas `tres` y `distancia`](cruces/CodexBFronteraClase.lean).
El ingrediente de densidad es [`positiva`](puente/CodexBClaseComun.lean),
que usa la ley de reunión de Banthia fijada en el laboratorio.
La clase de m y la de y son disjuntas y ambas tienen densidad
positiva, común a todas las progresiones fijas. Así la densidad de
la primera está estrictamente entre 0 y 1.

## Por qué funciona

Escribimos \(a\simeq b\) si \(\sum |a(n)-b(n)|/(n+1)<\infty\).
Se puede sustituir n por cualquier progresión de paso positivo,
encadenar comparaciones y reunir todos los restos de un módulo.
Son las [reglas de Victus 2](../../depuracion/zorro20261213/victus2_20261218/lean/Series.lean).
Su [variación binaria](../../depuracion/zorro20261213/victus2_20261218/lean/Frontera.lean)
impide \(a(n)\simeq a(\lfloor n/2\rfloor)\) para una lista binaria
con densidad estrictamente intermedia.

**Fila central.** Escribir \(h(n)=f(u(3n+1))\). Si la serie fuese
finita, \(h(2n+1)=f(u(3n+2))\simeq h(n)\). Además
\(h(2n)\simeq f(u(6n+2))=h(n)\), usando la misma hipótesis en 2n.
La variación binaria lo impide. En esta fila sólo se usó el paso par.

**Cómo acortar una lista.** Si \(a(n)\simeq a(q(n))\), donde q crece
por saltos de cero o uno y \(8(q(n)+1)\le7(n+1)\) desde cierto punto,
los cambios entre vecinos de a tienen suma armónica finita.
En efecto, el cambio se paga con los errores de copia de sus dos
extremos y, cuando q avanza, con el cambio en q(n). Estos últimos
índices nunca se repiten y el peso a pagar es a lo sumo 7/8 del suyo.
Hasta cualquier corte la suma S cumple \(S\le C+7S/8\), donde C absorbe
también un prefijo fijo. Si \(a(2n)=a(n)\), esos cambios finitos
darían variación binaria finita.
[Contracción](cruces/CodexBContraccion.lean) · [Aplicación](cruces/CodexBPliegue.lean).

**Primera fila.** Poner \(g(n)=f(3n)\). Si la serie fuese finita,
\(g(2n+1)\simeq f(6n+4)=f(2n+1)\). Las dos listas se conservan al
duplicar. Luego \(g\simeq f\) al sumar la serie geométrica de las
copias pares. Los tres términos de f desde 3n coinciden, salvo esos
errores, con \(f(2n),f(2n),f(2n+1)\). Sirve \(q(n)=\lfloor2n/3\rfloor\).

**Última fila.** Con el mismo g, la hipótesis sería
\(g(n+1)\simeq f(2n+1)\). De aquí
\(g(3n+3)\simeq f(6n+5)\simeq g(2n+2)=g(n+1)\).
Para comprobar los cuatro términos basta seguir estas igualdades.

| Origen | Comparación |
|---|---|
| \(g(4n)\) | \(g(n)\simeq g(3n)\) |
| \(g(4n+1)\) | \(\simeq f(8n+1)=f(6n+1)\simeq g(3n+1)\) |
| \(g(4n+2)\) | \(=g(2n+1)=f(6n+3)\simeq g(3n+2)\) |
| \(g(4n+3)\) | \(\simeq f(8n+5)=f(3n+2)\simeq g(n+1)\simeq g(3n+3)\) |

Así g admite \(q(n)=\lceil3n/4\rceil\). La contradicción en las dos
filas exteriores es la misma. [Tres reducciones](cruces/CodexBTresRestos.lean).

## Qué conecta con la fase 5

[F4-352](../../depuracion/fase4_20261218/PUENTE_ESCALA.md#f4-352-cambios-entre-vecinos-dentro-de-cada-progresión)
compara z con z más el paso de una progresión. En la tabla elegimos
el resto del primer número módulo 3 y comparamos con su sucesor inmediato.
En la fila central ambos son primos con 3. Así podemos usar los dos
como destinos del [mismo reloj](lean/CodexBTodoBloque.lean).

En el [catálogo Complex](../../depuracion/coherencia20260913/mapa_investigacion.json)
los antecedentes se localizan por `zorro_victus_serie`,
`zorro_cruce_ley` y `fase4_puente_escala`. El último sirve para comparar
el alcance. La prueba anterior usa la variación binaria y la densidad
común directamente.
