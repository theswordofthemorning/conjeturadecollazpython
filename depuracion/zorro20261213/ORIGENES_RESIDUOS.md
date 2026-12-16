# Ratón, Leonas, Cigarras y Vicuñas · El coste de llegar por T

16 de diciembre de 2026 · C61, B52 y A51 · [Dos ventanas](RETORNO_VENTANAS.md) · [Llegada por huellas](ORIGENES_HUELLA.md) · [Evidencia](evidencia_origenes.txt)

## Resultado y uso

En enteros positivos, T divide por dos al par y envía el impar a (3a+1)/2. Se continúa después de 1. Para m positivo coprimo con 3 y un plazo entero J≥0, sea D(J,m) el menor **coste xₗ=9l+2** entre los índices l≥0 con Tʲ(a)=m para algún 0≤j≤J y a igual a xₗ o a yₗ=81l+20=9xₗ+2. Si falta el origen damos coste infinito. Escribimos C(J) para el supremo de D(J,m)/m en ese dominio.

| Pasos disponibles J | 0 a 4 | 5 | 6 | 7 | 8 | 9 o más |
|---|---:|---:|---:|---:|---:|---:|
| C(J) exacto | ∞ | 32 | 64/3 | 128/9 | 256/27 | 8 |

Para la [consulta de apoyo](RETORNO_VENTANAS.md#qué-se-decide), supongamos que desde m ya se verificaron i pasos de T seguidos por las bajadas y la salida que llevan al objetivo. Si quedan J pasos del visitante para llegar a m, **C(J)m < xₖ** da un origen de índice l<k. En la fase 3 con h=⌊log₂ k⌋≥20 se toma J=⌊6h/5⌋−i si i cabe en el reloj. También se puede usar el coste construido para el residuo de m.

El punto de empalme puede haber sido elegido como mínimo en la búsqueda inicial. El nuevo camino hasta m admite valores menores que m. [NueveOrigenes.reservas](NueveOrigenes.lean) certifica el uso del sufijo en ese caso. La optimalidad del cuadro se refiere a llegar al m prescrito. Un apoyo puede usar otro punto de encuentro.

## Los seis residuos

Definimos L(n)=16·(2/3)ⁿ para n entero no negativo. En cada fila se toma el supremo restringido al residuo indicado. Antes del primer plazo hay objetivos sin origen.

| m módulo 9 | Primer plazo universal | Factor hasta estabilizarse | Factor estable y primer plazo |
|---|---:|---|---|
| 1 | 1 | | 2 desde 1 |
| 2 | 0 | | 1 desde 0 |
| 4 | 5 | 2L(J−5) hasta 9 | 16/3 desde 10 |
| 5 | 2 | | 4 desde 2 |
| 7 | 3 | | 8 desde 3 |
| 8 | 4 | L(J−4) hasta 8 | 8/3 desde 9 |

**Construcción.** Al invertir T se dispone de E(z)=2z y, si z≡2 módulo 3, de O(z)=(2z−1)/3. Un paso O desde 5 módulo 9 produciría un múltiplo de 3, imposible en una órbita ordinaria de ambos lados. En 1, 2, 5 y 7 bastan 1, 0, 2 y 3 duplicaciones, respectivamente. Antes de esos plazos la cadena inversa está forzada por lo anterior y no alcanza el residuo 2 módulo 9, necesario para ambos lados.

Para z≡8 módulo 9, O(z) cae en 2, 5 u 8 módulo 9. En las dos primeras ramas se llega a un extremo izquierdo b con cero o dos duplicaciones más y 3b+4≤8z. En la tercera se puede seguir. Tras n inversiones impares consecutivas la identidad Oⁿ(z)+1=2ⁿ(z+1)/3ⁿ permite terminar con cuatro duplicaciones si se sigue en 8. Así, en un máximo de 4+n pasos se obtiene

    3b+4 ≤ 8z    o    3ⁿ(b+16) ≤ 16·2ⁿ(z+1).

Para z=m en la clase 8 esto da el cuadro. Para m en la clase 4 se empieza con E y se usa z=2m. Con n=5 la segunda desigualdad implica la primera. [NueveOrigenes](NueveOrigenes.lean) formaliza ambas desigualdades y la estabilización. Los redondeos son enteros.

## Una familia para los plazos cortos

Para t≥0 entero ponemos M=265720+531441t, de modo que 2M+1=3¹²(2t+1). En M y 2M el coste mínimo exacto vale

    Pₙ(M) = 16·(2ⁿ(2M+1)/3ⁿ − 1),     0≤n≤4,

con plazos respectivos de 5+n y 4+n. No hay origen antes de 5 y 4. El origen de coste Pₙ es izquierdo. La ruta inversa desde M es E, n veces O y cuatro veces E. Para 2M se omite la primera E. Si hubiera otro origen más barato para 2M, añadir un paso par hacia M daría la contradicción.

Para la exclusión desde M se invierten los pasos sobre familias r+st, empezando con (265720,531441). Las ramas son (2r,2s) y, sólo con r≡2 módulo 3, ((2r−1)/3,2s/3). En cada nodo se verifica 81∣s. Si r≡2 módulo 9 se comparan por separado el término constante y la pendiente con los de Pₙ. Para r≡20 módulo 81 se comparan con 9Pₙ+2. La prueba inductiva y las decisiones finitas están en [CincoOrigenes](CincoOrigenes.lean), incluido el caso sin origen. Al hacer crecer t, los cocientes tienden a las dos columnas variables del cuadro.

## Dos órbitas de referencia

En los siguientes levantamientos J es un presupuesto de **pasos impares**, por lo que los límites también valen para un reloj ordinario J. Sean u≥0 entero y v=3ᴶu.

| Destino | Primera x posible | Índice | Órbita en u=0 |
|---|---:|---:|---|
| Q=25+81v | 8Q | 22+72v | 200 → 100 → 50 → 25 |
| R=85+81v | (16R−4)/3 | 50+48v | 452 → 226 → 113 → 170 → 85 |

La tabla da cotas inferiores. Para alcanzar R con la ruta exhibida se requiere al menos un impar. En reloj ordinario se requieren tres y cuatro pasos respectivamente.

Sea p≤J el peso de un prefijo de j pasos. [RachaDerecha.quitar](RachaDerecha.lean) proyecta cualquier llegada a la base q=25 u 85. Si el origen es a, existe b>0 con

    Tʲ(b)=q,   peso(j,b)=p,   a=b+2ʲ·81·3^(J−p)u,   3ᵖ b≤2ʲ q.

El múltiplo de 81 conserva el lado. [VeinticincoOrigenes](VeinticincoOrigenes.lean) comprueba que los 44 extremos de índice inferior a 22 evitan 25 hasta entrar en 1 o 2. Entonces b≥200 en la izquierda o b≥1802 en la derecha. La razón 2ʲ/3ᵖ es al menos 8 o 72 respectivamente. Sustituir en a da xₗ≥8Q. Cada uno de 8Q, 4Q, 2Q y Q prolonga su llegada hasta Q con sólo pasos pares. Quedan justificados los cuatro factores constantes de las clases 2, 1, 5 y 7.

[OrigenesEstables](OrigenesEstables.lean) comprueba análogamente que para llegar a 85 el índice de la base supera 50, salvo b=452, j=4, p=1. En este borde 2ʲ/3ᵖ=16/3. Fuera del borde, b≥461 o b≥4151, luego la razón es al menos 16/3 o 48, según el lado. Se obtiene 3xₗ+4≥16R. Se puede partir del mismo coste para llegar a 2R en tres pasos. Los destinos R y 2R dan los límites 16/3 y 8/3 cuando u crece.

La restricción al peso del sufijo es esencial. Para J=0 y u=23 tenemos R=1948. El origen 10388 alcanza R en cuatro pasos con un impar. Tomar ese **origen** como destino permite el coste 1154 porque 10388=y₁₂₈. La exclusión con presupuesto cero no se prolonga hacia atrás a través del paso impar. El [control independiente](control_origenes.py) conserva este borde.

## Alcance

Los límites para J fijo se obtienen de las familias y las desigualdades anteriores. Lean verifica las construcciones, las exclusiones y las identidades enteras. El paso al supremo y la agrupación por residuos son argumentos escritos. Las familias crecen con J y no demuestran que un pendiente al plazo propio tenga que pagar ese coste. La [segunda ficha](ORIGENES_HUELLA.md#contraste-y-reproducción) reúne controles de ambas reglas.
