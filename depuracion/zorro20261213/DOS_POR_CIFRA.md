# Ratón y Leonas · Qué plazo basta para reunir dos sitios

15 de diciembre de 2026 · [Visita desplazada](DESPLAZADOS.md) · [Construcción de Ratón](../raton20261212/DIRIGIR_SIETE.md) · [Radios mínimos](RADIOS_MINIMOS.md) · [Tandas](TANDAS.md)

**Para toda distancia entera d con 1≤d≤2ᵏ, k≥1, hay una progresión de pares x, x+d que se reúnen con igual peso en 2k+2 pasos.** A la inversa, cualquier reunión con ese peso en L pasos exige 6d<2ᴸ. Son cotas de existencia y necesidad. Para un x fijado no se deduce la reunión.

Usamos T en los positivos, x/2 para el par y (3x+1)/2 para el impar, incluso después de 1. El peso w de L pasos cuenta las entradas impares desde la posición 0 a la L−1. Pedimos las dos igualdades Tᴸ(x)=Tᴸ(x+d) y w_L(x)=w_L(x+d). Basta un representante. Al sumar 2ᴸt a las dos entradas, la salida de cada una aumenta en 3 elevado a su peso por t. Por [traslación](VisitanteDesplazado.lean) las dos igualdades se conservan en toda la clase positiva.

## Cuánto obliga la distancia

Escribir 2ᴸ Tᴸ(x)=3ʷ x+B. Cada impar en la posición i aporta 2ⁱ/3ʲ a B/3ʷ, siendo j su ordinal entre los impares, desde 1. El máximo para w fijo se alcanza situándolos al final. Sumar la progresión geométrica da

    0 ≤ B/3ʷ ≤ 2ᴸ (2⁻ʷ − 3⁻ʷ) ≤ 2ᴸ/6.

El factor vale cero en w=0, toma 1/6 en w=1 y decrece a partir de ahí. Restar las dos fórmulas de igual peso da 6d≤2ᴸ. La igualdad es imposible por el factor 3. [CotaEncuentro.lean](CotaEncuentro.lean) prueba la desigualdad por otra vía, incorporando el último paso y separando el peso cero.

## Cómo elegir las cifras del mismo origen

Una forma corta de ver la existencia es la de [CualquierDistancia.lean](CualquierDistancia.lean). Si d es par se eligen dos entradas pares y la distancia se divide por dos. Si d es impar se usan tres pasos con un impar por sitio. Para d módulo 8 igual a 1, 3, 5 o 7 se elige el sitio inferior congruente con 4, 2, 5 o 5, respectivamente. El nuevo hueco es 3⌊d/8⌋ más 0, 1, 2 o 3. En todos los casos se reduce a lo sumo a la mitad. Para d<2ᵏ bastan 3k pasos.

Para mejorar el plazo se usa [DosPorCifra.lean](DosPorCifra.lean). Tomar i=d módulo 1024. La tabla escoge un entero e entre 1 y 5 y una entrada r. En 2e pasos r y r+i tienen peso común w, y sus salidas distan g₀≥0. El núcleo de Lean comprueba las 1024 elecciones, incluidas las condiciones

    2ᵉ g₀ ≤ i,    2ᵉ 3ʷ ≤ 2²ᵉ,    2²ᵉ divide a 1024.

Al escribir d=i+2²ᵉt se obtiene g=g₀+3ʷt y por tanto 2ᵉg≤d. Si d≤2ᵏ y k>5, queda g≤2^(k−e). Para 1≤k≤5 las entradas de inicio se verifican directamente en 2k+2 pasos.

Falta encadenar las decisiones. Si la continuación de longitud L sirve para z,z+g, se elige u para que T^(2e)(r)+3ʷu sea congruente con z módulo 2ᴸ. Se puede porque 3ʷ es impar. Así r+2²ᵉu conserva todo el bloque y produce la continuación elegida para ambos sitios. La inducción cuesta 2e+2(k−e)+2 pasos. Esta parte usa `anteponerIgual`. Unir tablas de extremos sin esta congruencia dejaría abierta la compatibilidad del origen.

## Dos consecuencias

* Para X=a+ct, Y=b+3ᵍct con c impar y |b−3ᵍa|+3ᵍ≤2ʳ, hay una clase t=w+2ˡz con reunión al paso l≤4g+2r+2. [DirigirCifras.lean](DirigirCifras.lean) reutiliza el descenso de niveles de [Ratón](../raton20261212/DirigirOnce.lean). En el nivel cero sustituye 6r+4 por 2r+2, incluido el caso r=0 donde los dos sitios coinciden de entrada. La existencia de la clase ya estaba demostrada.
* Fijar cualquier r,h naturales y k≥1 con 3 elevado a w_h(r) a lo sumo 2ᵏ. En **cada** progresión n=r+9·2ʰt se puede escoger 1≤i≤2^(2k+2) de manera que, para todo t=i+2^(2k+2)z con z≥0, el menor m=n−2ʰ es positivo y los dos llegan al mismo sitio tras h+2k+2 pasos. Durante h pasos sus pesos son iguales y sus salidas distan 3 elevado a w_h(r). La pendiente restante es impar en t. [CadaPrefijo.lean](CadaPrefijo.lean) demuestra el encuentro y la reducción afín F. Su lema `enPrefijo` permite cualquier multiplicador impar del paso 2ʰ en la pareja.

Esta última conclusión se puede aplicar de nuevo tras fijar cualquier número de cifras adicionales. El conjunto que falta por reducir no puede contener entera una de esas progresiones. Que toda clase contenga una subclase favorable deja abierta la posibilidad de que un entero quede fuera de todas las elegidas.

## Comprobación

Lean 4.32.2. Compilar [VisitanteDesplazado](VisitanteDesplazado.lean) y [SalidaProgresion](SalidaProgresion.lean) con sus dependencias. En ese mismo LEAN_PATH compilar CualquierDistancia y DosPorCifra, seguidos de CotaEncuentro y CadaPrefijo. DirigirCifras requiere además [SieteEnClase](../raton20261212/SieteEnClase.lean) y las tablas que genera [el control de Ratón](../raton20261212/comprobar_ocho.sh) hasta ese módulo. Los `#print axioms` dan a lo sumo propext y Quot.sound en la parte de igual peso. El descenso de niveles usa además Classical.choice. No se emplea sorryAx.
