# Vicuñas. Un test de visita en el último sitio antes del descenso

Usamos T(n)=n/2 o (3n+1)/2 según la paridad de n>0. Para m≥2 sea D el primer j≥1 con Tʲ(m)<m, o infinito. H es el primer sitio de la trayectoria de m que visita un entero positivo menor, a cualquier reloj. La pregunta es si H<D. El siguiente procedimiento tiene coste polinómico en la longitud binaria de m y da una respuesta afirmativa con testigo. Hasta X, la suma de los casos en que deja el plazo abierto y los casos en que omite una visita real es O(X^(δ−ε)), donde δ=H₂(log₃2)=0,9499555271… y hay un ε>0 absoluto. Las constantes de esa estimación son inefectivas aquí. El procedimiento mismo tiene parámetros explícitos.

1. Ponga B=⌊log₂m⌋ y L=B+⌊B/8⌋. Itere hasta el primer descenso, inclusive, o hasta L. Si no hubo descenso, deje el plazo abierto.
2. Si hubo descenso, tome y=T^(D−1)(m). Calcule s=⌊log₂y⌋ y la máxima ganancia G=3ʳ/2ʰ entre las llegadas a y con ≤s salidas impares, incluido el reloj cero. Entre los empates tome el menor origen bₛ(y).
3. Si bₛ(y)<m, hay visita antes del descenso. En otro caso anote «sin visita detectada». El coste y la reconstrucción de las palabras ganadoras están en el [algoritmo por grados](MAXIMO_INVERSO_POR_GRADOS.md).

Al presupuesto de un impar por bit, si el plazo cierra, todo fallo queda en un blanco distinto y el propio m es el mínimo a presupuesto fijo. Lo demuestra el [umbral dos](UMBRAL_DOS_EN_EL_PENULTIMO.md). El test usa a lo sumo un cálculo inverso por candidato. Una afirmativa certifica la existencia de la visita. El test puede omitir su primer sitio. Todo candidato que nunca descienda queda en la salida de plazo abierto. La cota de cantidad de errores no da un descarte individual de esa posibilidad.

## Cuántos candidatos pueden compartir el mismo y

Si D es finito, el último paso es par, de modo que m≤y<2m. Todos los sitios hasta y son ≥m y la llegada a y es la primera. Cualquier visita en un sitio previo también llega a y al prolongar el recorrido. En consecuencia H<D equivale exactamente a a(y)<m, donde a(y) es la menor antepasada ilimitada de y. Este uso del penúltimo sitio y el recuento de multiplicidades figuran en Weaver 177. Para un plazo fijo T, su §11 usa la cota 2ᵀ−1 para transferir el error de raíz a origen. Aquí la dependencia en el plazo es polinómica. [Weaver, §§10–11](https://rstation.ai/problems/collatz/papers/177/v1)

Fije y y L≥1. Considere todos los m con ese penúltimo sitio y D−1≤L. Hay a lo sumo

    L + 2 Σ_{r=0}^L (⌊r/2⌋+1)

candidatos, uniformemente en y. En efecto, hay a lo sumo L candidatos m≤L. Para m>L sea r≤L el número de salidas impares hasta y, G la ganancia y ρ=y/(mG). Como cada entrada impar es ≥m,

    1 ≤ ρ ≤ (1+1/(3m))ʳ ≤ 1/(1−r/(3m)) ≤ 3/2,
    0 ≤ y/G − m ≤ mr/(3m−r) ≤ r/2.

La desigualdad del producto es la [forma de Bernoulli ya certificada](VicunasGananciaAntesDelDescenso.lean). Como m≤y<2m, la ganancia está en [2/3,2). A r fijo, sólo dos relojes a lo sumo pueden dar una ganancia en ese intervalo porque tres relojes distintos separarían los extremos por un factor de al menos cuatro. Cada uno limita los m a un intervalo cerrado de longitud r/2. La suma concluye la prueba, incluidos D=1 y r=0. [Lean verifica la reducción del producto al intervalo de longitud r/2](VicunasDesfaseFusion.lean). En particular un conjunto S de sitios aporta O((L+1)²·|S|) candidatos de plazo corto.

## La multiplicidad realmente crece sin cota

Para cada N hay una progresión de blancos pares y para los que al menos N orígenes distintos m, todos múltiplos de tres, tienen su primer descenso de y a y/2. Se puede exigir que cada uno empiece por al menos T salidas impares, para cualquier T fijo. Esto impide sustituir la cota polinómica por una constante universal.

Para construirlos elija k grande y tome r mínimo con (3/2)ʳ≥2ᵏ. Entonces 1<G=(3/2)ʳ/2ᵏ≤3/2 y r se puede elegir mayor que T. En el resto

    y ≡ (3ʳ·2⁻ʳ−1)·2⁻ᵏ mod 3^(r+1)

el inverso 2⁻ʳ junto a 3ʳ sólo necesita precisión módulo tres. Para y par, u=(2ᵏy+1)/3ʳ es un entero impar y m=2ʳu−1 es múltiplo de tres. Su palabra es Oʳ Eᵏ hasta y. Como m=y/G−1+(2/3)ʳ, todo y>6 de la progresión cumple y/2<m≤y. Antes de y la rampa sube y luego las divisiones sólo bajan hasta y. El primer descenso es, pues, el paso r+k+1.

Suponga fijado un resto unidad Y módulo 3^(r+1) que conserva las rampas anteriores. Escoja k′ tan grande como haga falta con 2^k′Y≡−1 en ese módulo. Existe porque 2 tiene orden 2·3ʳ. Esto se deduce de v₃(4−1)=1, pues al elevar al cubo una unidad 1+3ʲv con 3∤v y j≥1, la valoración de la diferencia con 1 aumenta exactamente en uno. Tome el nuevo r′ por el mismo umbral de potencias, con r′>r. El resto nuevo para y se reduce a −2^(−k′) en el módulo previo y por ello conserva Y. La paridad se impone al final. Los orígenes tienen distintas longitudes iniciales de impares, luego son distintos. La densidad de blancos de la clase construida es 1/(2·3^(r_final+1)) a parámetros fijos.

El cotejo recorre directamente los tres orígenes de rampas 1, 7 y 4992 en un mismo blanco par. Los primeros descensos tienen relojes 2, 12 y 7913. Esta familia muestra acumulación de candidatos en un mismo destino. La construcción admite visitas de otros orígenes antes del descenso.

## Transferencia desde los blancos

El resultado de dos ventanas (P6) de Weaver da O(X^(δ−γ)) orígenes hasta X que tardan más de L(m) en caer bajo la mitad de sí mismos. Si no alcanzan el primer descenso hasta L(m), están en ese conjunto, incluidos los D infinitos. Esto acota la primera salida abierta del algoritmo. [Weaver, (P6)](https://rstation.ai/problems/collatz/papers/28)

Ahora y≤2X. Sea aₛ(y) la menor antepasada física a presupuesto s. La [ley del presupuesto](PRESUPUESTO_DE_LAS_ANTEPASADAS.md) para k=1 y σ=1>log₃2 da O(X^(δ−γ₁)) sitios con aₛ(y)≠a(y). Entre los restantes, si bₛ(y)≠a(y), la [separación a presupuesto fijo](ANTEPASADAS_ORDENADAS.md) obliga a que a(y)≤s[1+(2s+2)¹⁴]/3. En efecto, aₛ≤y/Mₛ y aₛ alcanzaría el máximo si 3aₛgₛ>s(1+gₛ). Esos sitios pertenecen a las órbitas de O((1+log X)¹⁵) orígenes pequeños. Cada órbita contiene O(X^(δ−γ₂)+(1+log X)²) estados distintos en [1,2X], por (P2) de Weaver. Se cuentan estados distintos aunque la órbita se repita. [Weaver, (P2)](https://rstation.ai/problems/collatz/papers/28)

Fuera de la unión de esos dos conjuntos, el testigo calculado es exactamente a(y) y el tercer paso decide H<D en ambos sentidos. Dentro de la unión, la multiplicidad demostrada arriba cuesta O((1+log X)²) por y al plazo empleado. Se absorben los logaritmos disminuyendo el ahorro de potencia, lo que prueba el enunciado. Se puede reemplazar s por ⌊σ log₂y⌋ para todo σ>log₃2 fijo, con un ahorro que puede depender de σ. Si se calcula directamente aₛ con el [algoritmo de lista](ANTEPASADAS_ORDENADAS.md), desaparece el segundo conjunto excepcional.

## Comparación con todas las órbitas menores

| Resultado en los 65 535 candidatos 2≤m≤65 536 | Cantidad |
|---|---:|
| Visita antes del descenso, certificada a plazo propio | 31 164 |
| A plazo propio, sin visita detectada y sin visita real | 31 598 |
| A plazo propio, visita real omitida | 256 |
| Plazo abierto, con visita real al seguir hasta D | 2081 |
| Plazo abierto, sin visita real antes de D | 436 |

Se completaron los primeros descensos de las 65 535 semillas en el control de referencia. Se obtuvo la menor antepasada real por recorridos directos. Hasta m=2048 se contrastó también H<D con la unión de las órbitas completas de todos los menores en **todos** los sitios anteriores a D. Un cálculo independiente con fracciones verificó el testigo por ganancia en los blancos pequeños. La mayor multiplicidad observada al plazo propio fue 7. La primera omisión con descenso ya observado fue m=10. Desciende en un paso y el menor 7 llega a 10 con cuatro impares, mientras que s(10)=3. La tabla es un conteo finito exacto. La estimación asintótica tiene prueba escrita con las dependencias indicadas y no está formalizada en Lean. [Programa](cotejar_penultimo_y_ganancia.py) y [salida](evidencia_penultimo_y_ganancia.txt).
