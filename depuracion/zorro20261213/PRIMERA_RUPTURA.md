# Ratón y Leonas · Cuándo se abre la primera visita

15 de diciembre de 2026 · [Separación dos](PARES_SEPARADOS.md) · [Árbol finito](ARBOL_FINITO.md) · [Tandas](TANDAS.md) · [Conteos](evidencia_ruptura_pares.txt)

**La primera ruptura por PIP no aporta F ni terna. En PP, F equivale a visitar el vecino izquierdo del corte anterior.** Si los dos pares vienen inmediatamente después de una racha inicial de s≥2 impares, la decisión se puede tomar en el corte 17 para cualquier s. Hay 1915 padres donde funciona y 4885 donde falla. En ese corte final ninguna terna mejora el resultado.

Con s=1 la copa sí cambia el alcance. Cinco progresiones se reducen a menores mediante la terna en 19 y carecen de cualquier plazo uniforme para la fórmula directa. La primera fecha de F para cada miembro queda determinada por la altura en 19.

## La primera ruptura

Se usa T en positivos, con x/2 en pares y (3x+1)/2 en impares, continuando después de 1. El peso w cuenta entradas impares desde cero. La letra en la posición h describe Tʰ(n). La población son los [6800 padres](QUINCE_MENOS.md) módulo 589824. F en H pide una visita al centro Tᴴ(n) de exponente w_H+2. Para el centro X=3l+c, c=1,2, la terna C_c pide dos [visitas admisibles](MESETA_UNIVERSAL.md#qué-visita-se-admite) a l y 3X+c con exponentes w_H+1 y w_H+3. El menor y su reloj pueden diferir entre los dos lados.

Desde la entrada 16 empezar por I, evitando PP y PIP hasta que una nueva P produzca una de esas dos terminaciones. Sea h el índice de esa última P. Antes de aplicarla, la [exclusión de los tres sitios](PARES_SEPARADOS.md) vale en h. Además

    2·2ʰ < 3^wₕ.

La [inducción reforzada](PrimeraRuptura.lean) usa 8·2ʰ<3·3^wₕ si el prefijo es vacío o termina en una I suelta antes de incorporar IP. En el corte 16 basta 8·2¹⁶<3·3¹¹. Tras añadir P queda excluido el reloj cero al centro.

- **PIP.** El sitio antes del último par vale 2 módulo 3. Después vale 1. Sólo puede entrar un visitante con último paso par. Duplicar el centro o el derecho 1 daría el centro o el derecho 2 del corte previo. Ambos están excluidos. Una posible visita al derecho 2 del nuevo corte no es la que exige C₁.
- **PP.** El sitio anterior al último par vale X=3l+1. Como X es par, l es impar y T(l)=X/2. Invertir desde X/2 por un paso par llevaría a X, ya excluido. Por un paso impar sólo se puede llegar desde l. Al quitar el paso disminuyen en uno el reloj y el peso del visitante. Queda exactamente la condición de visita al izquierdo l en h. A la inversa se prolonga esa visita un paso.

## Cuando todos los impares vienen seguidos

Escribir T¹⁶(n)+1=2ˢq, W=3ˢq, H=16+s. Se pide s≥2 y W≡1 módulo 4, es decir, las dos entradas siguientes son PP. El centro en H es W−1. El izquierdo en H+1 es (W/3−1)/2, que vale 1 módulo 3. El reloj cero allí exigiría 3^w_H≤6·2ᴴ. Se tiene la desigualdad estricta opuesta desde 3¹³>6·2¹⁸. Sólo cabe llegar por un par. [Al invertirlo](IzquierdoDosPares.lean) queda el izquierdo de H, el sitio W/3−1.

**El izquierdo ya se decide en 17.** Después de g≥1 impares, escribir X_g=T^(16+g)(n). El izquierdo en ese corte es (X_g−2)/3. En el siguiente paso impar del centro, el nuevo izquierdo es (X_g−1)/2. Su predecesor impar es el izquierdo anterior. Su posible predecesor par sería **X_g−1**, con el mismo presupuesto que el centro en 16+g. El reloj cero queda excluido porque 9·2^(17+L)<3^(w₁₆+2+L) para todo L≥0.

Para excluir X_g−1 se usa la misma cifra del origen. En g=1,2,3, si r=n mod 589824 y w=w₁₆, un visitante en Y=X_g−1 tendría

    2ᵍ·(Y+2) ≡ 3ᵍ·(T¹⁶(r)+1)   (mod 3^(w+g)),
    j−wⱼ(m) ≤ 17−w,    2ʲ·3^(w+g) ≤ 3^wⱼ(m)·2^(16+g).

El [certificado corto](UnMenosLotes.lean) recorre los tres casos en cada padre y verifica que faltan inversas. Desde g=4, Y≡79 módulo 81. Bastan seis pares y la desigualdad debilitada 2ʲ·3¹⁵≤3^wⱼ(m)·2²⁰ como límites para [excluir ese residuo](ExcluyeVecino.lean). [La inducción](IzquierdoRacha.lean) llega a 17. En ese corte sólo se pregunta por el sitio ⌊T¹⁶(n)/2⌋, con exponente w+2.

**El derecho de la terna queda fuera.** El centro final (W−1)/4 vale 2 módulo 3. Su derecho Y satisface 4Y=3^(s+1)q+5. Un visitante tendría a lo sumo siete pares y 2ʲ·3^(12+s)≤3^wⱼ(m)·2^(18+s). Para 2≤s≤6 el [árbol ternario](TablaDosPares.lean) abre las cifras de q hasta once, descartando con cada cifra el origen imposible o el visitante imposible. Desde s=7 basta 4Y≡5 módulo 3⁸. [Lean](SinTernaPP.lean) verifica la reducción. [RachaDosPares](RachaDosPares.lean) reúne las dos decisiones.

## Conteo exacto en los padres

Cada padre y palabra fija una progresión por la [elección binaria](PalabraDos.lean). Se conservan las mismas progresiones al pasar del primer par al segundo. En el primero fallan las tres reglas.

| Racha antes de PP | Ninguna | Sólo F | Sólo C₂ | Ambas | Unión |
|---|---:|---:|---:|---:|---:|
| s=1 | 3825 | 2895 | 5 | 75 | 2975 |
| cada s≥2 | 4885 | 1915 | 0 | 0 | 1915 |

El [control por inversas](control_ruptura_pares.py) y la [verificación por último impar](verificar_ruptura_pares.py) coinciden. En 17 se revisaron los 6800 representantes mínimos con I. Para 1915 hay visita al izquierdo. En los otros 4885 ninguna inversa puede convertirse en menor al levantar el índice. Se comprueba el criterio de [pendiente estricta](ARBOL_FINITO.md#cómo-se-recupera-al-visitante). Se revisa también el orden en los dos cortes de PP para s=1,2,3,7. En s=1, de 85 derechos admisibles sólo 80 coinciden con un izquierdo. De ellos 75 coinciden con F. La extensión a todo s≥2 combina la prueba y el conteo en 17.

La masa relativa entre los 6800 padres con igual peso es (2975+1915)/(8·6800)=489/5440, pues IPP pesa 1/8 y la suma de 2^(−s−2) desde s=2 también. Se trata del aporte de estas palabras. Hay solapamiento con la [cobertura anterior](SALIDA_OCHO.md#qué-gana-la-copa).

## Las cinco progresiones donde sólo sirve la copa

Una sola parametrización da las dos visitas en toda la familia

    n=48127+524288d,    T¹⁹(n)=146354+1594323d,   d≥0.
    b=43363+472392d,    T³(b)=48784+531441d.
    c=36095+393216d,    T¹⁷(c)=439064+4782969d.

Los dos visitantes son menores que n. Para hablar de F se conserva el paso 9·2¹⁹ y se escribe d=i+9t. En i=0,2,5,8 ya hay F en 19. En i=1,3,4,6,7 los padres son 572415, 441343, 375807, 244735, 179199, respectivamente. Son las cinco clases de la columna «Sólo C₂». Si T¹⁹(n)+1=2ᵃ·3z con z impar, el primer corte directo es **21+a**. La terna de 19 certifica un enlace con un menor en cada caso, sin cota común para esa primera fecha de F.

[CincoTernas](CincoTernas.lean) aplica la [decisión del árbol](ARBOL_FINITO.md#decisión) con K=16. Los cinco índices auxiliares son 29678, 22396, 51523, 44241 y 7832. En el corte 35 sólo cabe la identidad. La excepción de reloj cero en el primer par queda fuera por 3¹³>2²⁰. Como el coeficiente de t en T¹⁹(n) es impar, a toma valores arbitrariamente grandes.

Para elegir el visitante, si 3ᵃz≡3 módulo 4 se toma b y su reloj 3+a+2. En otro caso se toma c con reloj 17+a+2. Se aplica [la reunión de dos pasos](SalidaFamilias.lean) a 3ᵃz o a 3^(a+1)z. En d=1, n=572415 alcanza 652754 en 22 pasos y b=515755 lo alcanza en seis. [El control independiente](evidencia_cinco_ternas.txt) contrasta la fecha y la reunión en 1024 miembros de cada una de las cinco clases.

## Reproducción

Lean 4.32.2 comprobó los módulos con revisión de axiomas y a lo sumo propext, Classical.choice y Quot.sound. Los conteos son verificaciones enteras independientes de la formalización. Desde esta carpeta, con la lista de restos obtenida mediante `#eval QuinceMenos.pendientes` en pendientes.txt, se usan

    python3 -B control_ruptura_pares.py --salida . --longitudes 1 2 3 7
    python3 -B verificar_ruptura_pares.py --salida . --pendientes pendientes.txt --longitudes 1 2 3 7
    python3 -B control_cinco_ternas.py --tope 1024

Se conservan los [testigos](ruptura_20261215.jsonl) y las [clases](clases_ruptura_20261215.jsonl) en la serie abc_ruptura. La próxima pregunta es si el sitio X−1, descartado para la racha pura, vuelve a permitir reuniones cuando ha habido pares intermedios.

El sitio X−1 [se activa por primera vez en 32](VECINO_ANTERIOR.md) en las lecturas separadas desde 16. Se obtienen familias nuevas en seis padres.
