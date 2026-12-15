# Tritonas · El último intercambio de una pareja en desacuerdo

14 de diciembre de 2026 · [Treinta filas](TRES_MARCAS.md) · [Descenso desde el origen](DESCENSO_MARCAS.md) · [Empates](EMPATES.md) · [Recorrido](RECORRIDO.md)

Se pueden retirar **las treinta filas enteras** de las preguntas de convergencia, incluidas las subclases en que falla el descenso del rango ponderado. La razón es que, si exactamente uno de los dos caminos llega a 1, sólo quedan finitos pasos en ese camino antes de su primera llegada.

En enteros positivos, T divide al par por dos y lleva el impar a (3n+1)/2. El reloj cuenta pasos de T y continúa después de 1. Sea S la clase 8 módulo 12. Se escribe L(n) si n llega a 1. Para la pareja (x,3x+2) consideramos

    Derecha(x)   si L(x) implica L(3x+2),
    Acuerdo(x)   si L(x) equivale a L(3x+2).

La reunión P(x) de los dos caminos con relojes libres implica Acuerdo(x). El acuerdo admite en principio que ninguno llegue a 1.

## De una sola implicación a Collatz

Para cada D≥0 basta pedir Derecha en los x de S que persisten hasta D. Con k=v₃(x+1), a=(x+1)/3ᵏ, n=2^(k+1)a−1, esto significa

    Tⁱ(3x+2) ≥ n para cada 0≤i≤D.

En efecto, se procede por inducción fuerte sobre n. El 1 está resuelto y [Ratón](../raton20261212/Contraofensiva.lean) proporciona una reunión con un menor fuera de los restos 3,7 módulo 12. En esos dos restos z=(n−1)/2 es positivo y menor, y z+1=2ᵏa con a impar, 3∤a y k≥1. Sea x=3ᵏa−1. Entonces Tᵏz=x y T^(k+1)n=3x+2. Por inducción L(x). Si x es 2 módulo 4 hay fusión en dos pasos. En el caso restante x∈S. Un descenso desde el lado derecho por debajo de n resuelve L(n) por inducción. Si falta, se aplica Derecha(x).

[TresMarcas.Ultimo.suficienteDerecha](UltimoIntercambio.lean) usa el predicado de llegada del mapa clásico. El lema `uno` traduce cualquier llegada clásica a una fecha de T agrupando el paso impar y la división forzosa siguiente.

## Qué enlaces se pueden quitar

Se dice que u adelanta a v si hay i>j≥0 con Tⁱu=Tʲv>2. Si Tᵗu=1, necesariamente i<t, pues a partir de la fecha t sólo aparecen 1 y 2. Por tanto T^(t−i+j)v=1 y la nueva fecha es menor. Los destinos L son equivalentes en ambas direcciones.

Sea Pasa(x,w) la existencia de estos adelantos entre los miembros de (x,3x+2) y los de (w,3w+2), en orden directo o cruzado. Cada lado puede usar sus propias fechas. El acuerdo se transporta desde w hasta x. La fecha de llegada de cualquiera de los lados disminuye.

**Reducción general.** Sean A e I dos subconjuntos de los positivos. Supóngase que para todo x∈A∩S se tiene Acuerdo(x) o existe w∈I∩S con Pasa(x,w). Para cada D≥0, Collatz equivale a exigir Acuerdo(x) sólo en

    x∈S fuera de A, con x∈I o persistencia hasta D.

Si hubiera un desacuerdo en I o en los persistentes dentro de S, se toma el de menor fecha de llegada del lado convergente. La hipótesis obliga a que esté en A. El enlace da un desacuerdo de fecha menor en I∩S, contradicción. El primer apartado concluye. La necesidad bajo Collatz es inmediata. Con I universal y A igual al dominio de Pasa hacia S basta examinar las parejas sin ningún enlace de esta clase. Véanse `reduccion` y `terminal` en [Lean](UltimoIntercambio.lean).

## Retirar las treinta filas

En cada [fila](Treinta.lean) se tiene en l>0 pasos el par intercambiado (3y+2,y), con y positivo y 3∣y+1. Al escribir y+1=2ˢb con b impar y tomar w=3ˢb−1, tras otros s pasos aparece (3w+2,w). Si w es 2 módulo cuatro hay fusión. En otro caso w∈S, sus dos miembros son mayores que 2 y hay adelantos con fechas l+s y 0. Esta normalización funciona también si sólo se conoce que y es impar o 2 módulo cuatro.

Tómese A igual a la unión de las treinta filas e I igual a su [imagen por pasos impares comunes](DESCENSO_MARCAS.md#cuáles-son-las-entradas-que-reciben-una-salida). Se cumplen las hipótesis anteriores. El teorema `sinTreinta` conserva únicamente el exterior que está en I o persiste a plazo D.

La densidad natural relativa a S, para D≥12, es

    (845/1024)(19/54) + exceso(D) = 16055/55296 + exceso(D).

Se usa el mismo [exceso exterior](DESCENSO_MARCAS.md#conteo-exacto-para-plazos-finitos). La reducción elimina exactamente 4802881517/128536820158464 de S respecto de la selección ponderada con el mismo descenso exterior. El límite es 16055/55296. El [control](control_empates.py) compara las fracciones exactas. La [inducción simultánea](DOS_DESCENSOS.md) trata además descensos dentro de I y tiene otra selección.

## Alcance y reproducción

La inducción por tiempo sólo necesita terminación de los enlaces en presencia de desacuerdo. No prueba la terminación de toda cadena ni la verdad de las preguntas que restan. La [extensión con relojes iguales](EMPATES.md) añade un orden entre las parejas que empatan y da un conjunto fijo de densidad cero.

Tras [compilar DescensoMarcas](DESCENSO_MARCAS.md#verificación) con el mismo `LEAN_PATH`,

```bash
lean -R .. -o "$LEAN_PATH/UltimoIntercambio.olean" UltimoIntercambio.lean
```

Lean 4.32.2, con consultas de axiomas que sólo usan propext, Classical.choice y Quot.sound. La densidad y su comparación son escritas y aritméticas. [Evidencia y comandos](EMPATES.md#comprobaciones).
